"""Bounded checks of the criteria of G8k. Run without -O.

  small      the 308 cuts between Mix-free proofs, each criterion against the proved verdicts
  long       late collection at the 8 of them that go beyond 32 links
  named      identity, delay, context, twice and the pairs `Gap.cut` and `Gap.lost`
  apart      the inputs of `compound_apart` for several cut formulas
  larger     random Mix-free cuts with two atoms and up to five links
  timing     Annals proofs with Mix, garbage collected first and last
  repairs    all orders of repairs of proofs with two failing roots
  outside    Hughes's procedure on inputs that fail the test of G6
  opaque     the relation that ignores the context, against G8b (from check_g8j)
  controls   Examples A to C of G8b, Example 15 and `smaller` (from check_g8i)

A cut is `clean` if no order of the steps duplicates a link, `orderly` if some order of the
connectives duplicates none, and `bridged` if a path of the context joins links that lead to the
two halves of a conjunction of the cut formula. All are read off the inputs, without any step. docs/classical/propositional/hughes-and-mckinley.md explains the statements and lists what Lean
proves. Nothing here is used in a proof.
"""
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, combinations_with_replacement, product
import random

if __package__:
    from . import check_g8h as c, check_g8i as i8, check_g8j as j8, hughes_cut as h
    from .atomic_cut import Proof
    from .check_g8b import identity
    from .check_g8a import paired
    from .compound_cut import dual, hub, route
    from .unit_cut import distinct
else:
    import check_g8h as c
    import check_g8i as i8
    import check_g8j as j8
    import hughes_cut as h
    from atomic_cut import Proof
    from check_g8b import identity
    from check_g8a import paired
    from compound_cut import dual, hub, route
    from unit_cut import distinct


SEED = 811
ATOMS = 2       # atoms of a random proof
DEPTH = 2       # nested connectives of a formula
CUT = 5         # links of both inputs of a random cut
EARLY = 24      # links of a state while garbage is collected first
LATE = 32       # the same if it is collected last
LONG = 240      # the same for the 8 long cuts
RUNS = 12       # random runs if not all results are computed
SAMPLES = 160   # random cuts in one job
BETWEEN = 12    # further ones that are neither clean nor bridged
DRAWS = 60000   # random pairs in one job
REPAIRED = 200  # links of a proof during repairs
OUTSIDE = 20    # tokens of both inputs of a cut that fails the test


# The criteria.

class Classes:
    def __init__(self, names):
        self.up = {a: a for a in names}

    def __getitem__(self, a):
        while self.up[a] != a:
            a = self.up[a]
        return a

    def join(self, a, b):
        self.up[self[a]] = self[b]


def connectives(f, p=()):
    if not h.literal(f):
        yield p, f
        yield from connectives(f[1], (*p, 0))
        yield from connectives(f[2], (*p, 1))


def piece(w, q):
    """The pending root of the leaf q once the connectives above w are reduced."""
    n = 0
    while n < min(len(w), len(q)) and w[n] == q[n]:
        n += 1
    return w if n == len(w) else q[:n+1]


def clean(x, i, y, j):
    """At every connective w of the cut formula: links that hang together after the steps above
    w, without the cut at w, lie on one side of it and in one half of the conjunction."""
    ends = [((0, u), x.site[u][1:]) for u in x.fibre(i)] + [((1, u), y.site[u][1:]) for u in y.fibre(j)]
    for w, f in connectives(x.seq[i]):
        at = Classes([(0, u) for u in x.site] + [(1, u) for u in y.site])
        for s, g, z in ((0, x, i), (1, y, j)):
            for u in g.site:
                at.join((s, u), (s, g.mate[u]))
            for u, v in g.edges:
                a, b = (piece(w, g.site[t][1:]) for t in (u, v))
                if g.site[u][0] != z or a == b != w:
                    at.join((s, u), (s, v))
        for (a, p), (b, q) in combinations(ends, 2):
            if a[0] != b[0] and piece(w, p) == piece(w, q) != w:
                at.join(a, b)
        con = 0 if f[0] == '&' else 1
        here = [(at[a], None if a[0] != con else p[len(w)]) for a, p in ends if piece(w, p) == w]
        groups = [{k for k, d in here if d == e} for e in (None, 0, 1)]
        if any(a & b for a, b in combinations(groups, 2)):
            return False
    return True


def pending(done, q):
    """The connective above the leaf q that comes next if those in done are reduced."""
    n = 0
    while q[:n] in done:
        n += 1
    return q[:n]


def apart_at(cut, done, w, f):
    """The step at w shares no link if the connectives in done are reduced."""
    x, i, y, j = cut
    ends = [((0, u), x.site[u][1:]) for u in x.fibre(i)] + [((1, u), y.site[u][1:]) for u in y.fibre(j)]
    at = Classes([(0, u) for u in x.site] + [(1, u) for u in y.site])
    for s, g, z in ((0, x, i), (1, y, j)):
        for u in g.site:
            at.join((s, u), (s, g.mate[u]))
        for u, v in g.edges:
            # A context path can equal an internal cut address in done.
            # Only a path inside the cut has a next pending root.
            if g.site[u][0] != z:
                at.join((s, u), (s, v))
                continue
            a, b = (pending(done, g.site[t][1:]) for t in (u, v))
            if a == b != w:
                at.join((s, u), (s, v))
    for (a, p), (b, q) in combinations(ends, 2):
        if a[0] != b[0] and pending(done, p) == pending(done, q) != w:
            at.join(a, b)
    con = 0 if f[0] == '&' else 1
    here = [(at[a], None if a[0] != con else p[len(w)]) for a, p in ends if pending(done, p) == w]
    groups = [{k for k, d in here if d == e} for e in (None, 0, 1)]
    return not any(a & b for a, b in combinations(groups, 2))


def orderly(*cut):
    """The connectives have an order in which no step shares a link. Fewer links hang together
    when more connectives are reduced, so the first possible step is always a good one."""
    todo, done = dict(connectives(cut[0].seq[cut[1]])), set()
    while todo:
        w = next((w for w, f in todo.items()
                  if (not w or w[:-1] in done) and apart_at(cut, done, w, f)), None)
        if w is None:
            return False
        done.add(w)
        del todo[w]
    return True


def bridged(x, i, y, j):
    for g, z in ((x, i), (y, j)):
        out = {u for u in g.site if g.site[u][0] != z}
        at = Classes(g.site)
        for u in out:
            if g.mate[u] in out:
                at.join(u, g.mate[u])
        for u, v in g.edges:
            if u in out:
                at.join(u, v)
        for w, f in connectives(g.seq[z]):
            if f[0] == '&':
                a, b = ({at[u] for u in out if g.mate[u] not in out
                         and g.site[g.mate[u]][1:len(w)+2] == (*w, d)} for d in (0, 1))
                if a & b:
                    return True
    return False


def sparse(x, i, y, j):
    """Every leaf outside the cut has at most one end."""
    return all(n == 1 for g, z in ((x, i), (y, j))
               for s, n in Counter(g.site.values()).items() if s[0] != z)


def single(x, i, y, j):
    return c.once(x, i) and c.once(y, j)


def renamed(rng, g, z):
    """The same proof with other names for links and roots."""
    order = rng.sample(range(len(g.seq)), len(g.seq))
    k = route(g, tuple(g.seq[r] for r in order), [(order.index(r),) for r in range(len(order))])
    return k.rename(dict(zip(k.site, rng.sample(range(len(k.site)), len(k.site))))), order.index(z)


def criteria(rng, *cut):
    """The criteria, which do not change if the inputs are renamed or exchanged."""
    x, i, y, j = cut
    tests = single, clean, orderly, bridged, sparse
    out = tuple(t(*cut) for t in tests)
    a, b = renamed(rng, x, i), renamed(rng, y, j)
    for other in ((y, j, x, i), (*a, *b), (*b, *a)):
        assert tuple(t(*other) for t in tests) == out
    return out


def one_run(s, rng, early, bound):
    """The result of one random run, or None beyond the bound."""
    while s.cuts:
        s = s._replace(graph=h.number(hub(s.graph) if early else s.graph))
        if c.links(s.graph) > bound:
            return None
        s = rng.choice([t for _, _, t in h.reductions(s)])
    return hub(s.graph)


def verdict(stats, name, rng, cut, old, new):
    """Compare the criteria with early collection. new is None if some result is unknown."""
    one, tidy, order, bridge, thin = criteria(rng, *cut)
    if new is None:
        runs = [one_run(h.encode(*cut), rng, True, EARLY) for _ in range(RUNS)]
        found = distinct([g for g in runs if g])
        stats[f'{name}: all early results beyond the bound, {RUNS} runs instead'] += 1
        stats[f'{name}: random runs beyond the bound'] += runs.count(None)
    else:
        found = new
    part = c.common(found, old) if found else 'unknown'
    part += ' (some runs)' if new is None else ''
    if not one:
        stats[f'{name}: a leaf of the cut formula used twice or not at all, {part}'] += 1
        return
    good = [c.among(g, old) for g in found]
    # `clean_agrees`, `ordered_contact` and `contact_unbridged`
    assert not tidy or order and all(good)
    assert new is None or not order or any(good)
    assert not (bridge and thin and (order or any(good)))
    # Conjectures: without an order there is no contact, and only clean cuts agree.
    assert order or not any(good), 'contact without an order'
    assert new is None or tidy or not all(good), 'agreement of a cut that is not clean'
    kind = 'clean' if tidy else 'not clean, with an order' if order else \
        'no order, bridged' if bridge else 'no order, not bridged'
    stats[f'{name}: every leaf of the cut formula used once, {kind}, {part}'] += 1


# The 308 cuts.

def small_cuts():
    roots = defaultdict(list)
    for g in c.proofs(3, 2):
        for i in c.occurrences(g):
            roots[g.seq[i]].append((g, i))
    return [(x, i, y, j) for f in roots
            if not h.literal(f) and f[0] == '|' and dual(f) in roots
            for (x, i), (y, j) in product(roots[f], roots[dual(f)])
            if c.links(x)+c.links(y) <= 4]


def small(stats, part, parts):
    rng = random.Random(SEED+part)
    for cut in small_cuts()[part::parts]:
        s, old = h.encode(*cut), c.earlier(*cut)
        new = h.results(s, early=True, limit=48)
        verdict(stats, 'small', rng, cut, old, new)
        stats['small: early results'] += len(new)
        stats['small: early results that need Mix'] += sum(bool(c.mixes(g)) for g in new)
        late = h.results(s, limit=LATE)
        if late is None:
            stats['small: late collection beyond 32 links'] += 1
            continue
        assert all(c.mixes(g) for g in late) and not any(c.among(g, old) for g in late)
        stats['small: late results'] += len(late)
        # Conjecture: for Mix-free inputs the time of collection always matters.
        assert not c.same(new, late)


def long(stats):
    for cut in small_cuts():
        s = h.encode(*cut)
        if h.results(s, limit=LATE) is not None:
            continue
        level = [s]
        while level[0].cuts:
            new = [u for t in level for _, _, u in h.reductions(t)]
            if not new[0].cuts:
                ends = {c.links(hub(u.graph)) for u in new}
                break
            by = defaultdict(list)
            for u in new:
                assert c.links(u.graph) <= LONG
                by[u.graph.seq, u.cuts].append(u.graph)
            level = [h.State(g, k) for (_, k), gs in by.items() for g in distinct(gs)]
        assert ends == {8, 12, 24, 36, 48, 84, 192, 240}
        stats['long: cuts with 8 late results'] += 1


# Single examples.

def gap():
    """The pair of `Gap.separates`."""
    f = '&', ('|', 1, -1), ('&', -1, 1)
    x = paired([f, ('&', 1, ('|', 1, -1)), -1],
               [(0, 0, 0), (0, 0, 1), (1, 0), (0, 1, 0), (0, 1, 1), (2,), (1, 1, 0), (1, 1, 1)],
               [(3, 4), (1, 4), (0, 3), (2, 6), (0, 4), (1, 3), (2, 7)])
    y = paired([('|', ('&', -1, 1), ('|', 1, -1))],
               [(0, 1, 0), (0, 0, 0), (0, 0, 1), (0, 1, 1)], [(1, 2)])
    return x, 0, y, 0


def lost():
    """The pair of `Gap.lost`."""
    x = paired([('&', ('|', -1, 1), ('|', -1, 1))], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1)],
               [(u, v) for u in (0, 1) for v in (2, 3)])
    y = paired([('|', ('&', 1, -1), ('&', 1, -1)), ('&', ('|', 1, -1), -1), 1],
               [(0, 1, 0), (1, 0, 1), (0, 0, 0), (0, 1, 1), (1, 0, 0), (0, 0, 1), (2,), (1, 1)],
               [(0, 3), (2, 5), (1, 7), (4, 7)])
    return x, 0, y, 0


def named(stats):
    rng = random.Random(SEED)
    want = {'identity': (True, True, True, False), 'delay': (True, True, True, False),
            'context': (True, False, False, True), 'twice': (False,)}
    cuts = {n: a for n, a, _ in c.examples() if n in want}
    for name, cut in cuts.items():
        out = criteria(rng, *cut)
        assert out[:len(want[name])] == want[name]
        s = h.encode(*cut)
        early, late = h.results(s, early=True), h.results(s)
        verdict(stats, 'named', rng, cut, c.earlier(*cut), early)
        assert not c.same(early, late)
        stats['named: results of early and of late collection'] += len(early)+len(late)
    for name, cut, order in (('Gap.cut', gap(), True), ('Gap.lost', lost(), False)):
        assert all(c.validate(g) is None and c.mixes(g) == 0 for g in cut[::2])
        assert criteria(rng, *cut) == (True, False, order, False, True)
        old, s = c.earlier(*cut), h.encode(*cut)
        verdict(stats, name, rng, cut, old, None if order else h.results(s, early=True))
        # `contact_only` and `lost_apart`
        runs = [one_run(s, rng, True, 40) for _ in range(80)]
        hits = sum(c.among(g, old) for g in runs if g)
        assert (0 < hits < len(list(filter(None, runs)))) if order else not hits
        stats[f'{name}: {hits} of 80 random runs reach the result of G8b'] += 1


def apart(stats):
    """One proof is an identity. In the other a further link stands beside it, joined to the
    conjunction. The exchanged inputs give the cut formulas that are conjunctions."""
    rng = random.Random(SEED)
    p, q = 1, 2
    for f in (('|', p, -p), ('|', p, q), ('|', p, p), ('|', ('&', p, q), p),
              ('|', ('|', p, q), -q), ('|', p, ('|', q, -p)), ('|', ('&', p, -p), ('&', q, p))):
        x = identity(f)
        y = c.tensor(identity(dual(f)), 1, paired([p, -p], [(0,), (1,)]), 0)
        for cut in ((x, 0, y, 0), (y, 0, x, 0)):
            assert c.mixes(x) == c.mixes(y) == 0
            assert criteria(rng, *cut) == (True, False, False, True, True)
            verdict(stats, 'compound_apart', rng, cut, c.earlier(*cut),
                    h.results(h.encode(*cut), early=True, limit=EARLY))


# Random Mix-free cuts.

def grow(rng, n, weak):
    """A random Mix-free proof with n links from the rules."""
    if n == 1:
        a = rng.randrange(1, ATOMS+1)
        g = paired([a, -a], [(0,), (1,)])
    else:
        k = rng.randrange(1, n)
        x, y = grow(rng, k, weak), grow(rng, n-k, weak)
        ends = [(i, j) for i in range(len(x.seq)) for j in range(len(y.seq))
                if max(c.depth(x.seq[i]), c.depth(y.seq[j])) < DEPTH]
        if not ends:
            return grow(rng, n, weak)
        i, j = rng.choice(ends)
        g = c.tensor(x, i, y, j)
    for _ in range(rng.randrange(4)):
        if rng.random() < weak:
            i, s = rng.randrange(len(g.seq)), rng.randrange(2)
            if c.depth(g.seq[i]) < DEPTH:
                new = rng.choice([k*a for a in range(1, ATOMS+1) for k in (1, -1)])
                f = ('|', new, g.seq[i]) if s else ('|', g.seq[i], new)
                g = route(g, tuple(f if k == i else e for k, e in enumerate(g.seq)),
                          [(k, s) if k == i else (k,) for k in range(len(g.seq))])
            continue
        moves = []
        for i, j in combinations(range(len(g.seq)), 2):
            a, b = g.seq[i], g.seq[j]
            moves += [(i, j, a, (), ())]*(4*(a == b))
            if max(c.depth(a), c.depth(b)) < DEPTH:
                moves += [(i, j, ('|', a, b), (0,), (1,)), (i, j, ('|', b, a), (1,), (0,))]
        if moves:
            g = c.join(g, *rng.choice(moves))
    return h.number(g)


def larger(stats, part, weak):
    rng = random.Random(1000*SEED+part)
    roots = defaultdict(list)
    for _ in range(2500):
        g = grow(rng, rng.randrange(1, CUT), weak)
        for i, f in enumerate(g.seq):
            if not h.literal(f):
                roots[f].append((g, i))
    pairs = [f for f in roots if dual(f) in roots]
    name = 'random, with weakening' if weak else 'random'
    seen, quota = Counter(), {'once': SAMPLES//2, 'between': BETWEEN, 'other': SAMPLES//2}
    for _ in range(DRAWS):
        f = rng.choice(pairs)
        cut = *rng.choice(roots[f]), *rng.choice(roots[dual(f)])
        n = c.links(cut[0])+c.links(cut[2])
        if not 3 <= n <= CUT+1:
            continue
        kind = 'other' if not single(*cut) else \
            'once' if clean(*cut) or bridged(*cut) else 'between'
        if seen[kind] == quota[kind] or n > CUT and kind != 'between':
            continue
        seen[kind] += 1
        assert all(c.mixes(g) == 0 or weak and i8.free(g) for g in cut[::2])
        stats[f'{name}: cuts with {n} links'] += 1
        verdict(stats, name, rng, cut, c.earlier(*cut),
                h.results(h.encode(*cut), early=True, limit=EARLY))


# The time of collection.

def timing(stats, part, parts):
    """All Annals proofs with at most two links beside small contexts, and some with three."""
    rng = random.Random(SEED+part)
    for f in (('|', 1, 2), ('|', 1, -1), ('|', 1, 1), 1, ('|', ('&', 1, 2), -1)):
        beside = (1, -1) if h.literal(f) else (1, -1, 2, -2)
        rows = {r: [g for n in range(3) for rest in combinations_with_replacement(beside, n)
                    for k in ((1, 2, 3) if n == 2 else (1, 2)) for g in c.annals([r, *rest], k)]
                for r in (f, dual(f))}
        every = list(product(rows[f], rows[dual(f)]))
        chosen = rng.sample(every, min(len(every), 90))
        stats['timing: pairs not tested'] += (len(every)-len(chosen))*(part == 0)
        for x, y in chosen:
            s = h.encode(x, 0, y, 0)
            early = h.results(s, early=True, limit=EARLY)
            late = h.results(s, limit=EARLY)
            if early is None or late is None:
                stats['timing: beyond the bound'] += 1
                continue
            hit, equal = bool(x.fibre(0))+bool(y.fibre(0)), c.same(early, late)
            # `missed_timing`
            assert hit == 2 or equal == (hit == 0)
            free = 'Mix-free' if c.mixes(x) == c.mixes(y) == 0 else 'with Mix or unused roots'
            if hit == 2 and free == 'Mix-free' and not h.literal(f):
                assert not equal, 'Mix-free inputs, and the time does not matter'
            kind = 'literal' if h.literal(f) else 'compound'
            stats[f'timing: {kind} cut, {hit} inputs meet it, {free}, '
                  + ('equal' if equal else 'different')] += 1


# Inputs outside the image.

def side_by_side(a, b):
    a, b = h.number(a), h.number(b)
    k, n = max(a.site)+1, len(a.seq)
    return Proof(a.seq+b.seq, {**a.site, **{u+k: (s[0]+n, *s[1:]) for u, s in b.site.items()}},
                 {**a.mate, **{u+k: v+k for u, v in b.mate.items()}},
                 a.edges | frozenset(frozenset(v+k for v in e) for e in b.edges))


def orders(g):
    """The results of all sequences of repairs."""
    todo, out = [g], []
    while todo:
        g = todo.pop()
        assert c.links(g) <= REPAIRED
        bad = j8.bad(g)
        if not bad:
            out.append(g)
        todo += [h.number(hub(j8.invert(g, z))) for z in bad]
    return distinct(out)


def repairs(stats):
    rng = random.Random(SEED)
    fails = []
    while len(fails) < 24:
        f = j8.formula(rng, j8.DEPTH, j8.PAIRS)
        if not h.literal(f):
            g = j8.move(identity(f), 0, rng, rng.randrange(2, 12))
            if j8.bad(g):
                fails.append(g)
    fails.sort(key=c.links)
    x = j8.figure()
    for name, pairs in (('two copies of the ten-token proof', [(x, x)]),
                        ('two failing proofs side by side', product(fails[:6], repeat=2))):
        for a, b in pairs:
            g = side_by_side(a, b)
            assert len(j8.bad(g)) == 2
            stats[f'repairs: {name}, {len(orders(g))} results'] += 1
    # One proof with one failing root has one result.
    for g in fails:
        assert len(j8.bad(g)) == len(orders(g)) == 1
        stats['repairs: one failing root, 1 result'] += 1


def outside(stats, part):
    rng = random.Random(100*SEED+part)
    source = {kind: j8.pairs(rng, kind) for kind in ('port', 'context')}
    seen = Counter()
    while min(seen['port'], seen['context']) < SAMPLES//2:
        kind = min(('port', 'context'), key=seen.__getitem__)
        x, y = next(source[kind])
        port = 0 in j8.bad(x)+j8.bad(y)
        beside = any(j8.bad(x)+j8.bad(y))
        if not port and not beside or len(x.site)+len(y.site) > OUTSIDE:
            continue
        seen[kind] += 1
        if rng.random() < .5:
            x, y = y, x
        name = f'outside: {"a context root" if beside else "only the cut formula"} fails'
        z = j8.hughes(x, y, rng)
        if z is None:
            stats[f'{name}, beyond the bound'] += 1
            continue
        # `hughes_context`
        assert beside or not j8.bad(z)
        stats[f'{name}, the result {"fails" if j8.bad(z) else "passes"}'] += 1
    # `hughes_keeps_failure`. The guest does not meet the cut.
    x = j8.figure()
    for _ in range(4):
        z = j8.hughes(side_by_side(identity(('|', 1, 2)), x), identity(('&', -1, -2)), rng)
        assert z and j8.bad(z)
        stats['outside: a failing proof beside the cut stays'] += 1


def opaque(stats):
    """`shallow_once` for cut formulas used once. Otherwise the agreement is only tested."""
    rng, part = random.Random(SEED), Counter()
    j8.sampled(rng, part)
    for kind in ('context', 'port'):
        for word in ('pairs', 'shallow', 'shallow agrees'):
            stats[f'opaque: {kind} pass, {word}'] += part[f'{kind} pass', word]
    source = [j8.pairs(rng, kind) for kind in ('port', 'context')]
    while stats['opaque: every leaf used once, agrees'] < 40:
        x, y = next(rng.choice(source))
        if j8.bad(x) or j8.bad(y) or not single(x, 0, y, 0):
            continue
        plain = [j8.eliminate(x, 0, y, 0, copy=a, reverse=r) for a, r in j8.CHOICES]
        new = [j8.shallow(x, y, a, r) for a, r in j8.CHOICES]
        assert len(distinct(plain)) == 1 and c.same(distinct(plain), distinct(new))
        stats['opaque: every leaf used once, agrees'] += 1


# The points of G8i.

def controls(stats):
    part = Counter()
    i8.named(part)
    stats['controls: Example 15, one class, the same for G8b and the strategy'] += part[
        'Example 15: the strategy gives the one class of G8b, not the printed net']
    a, b, d, e, f, g = i8.examples_g8b()
    for name, x, y in (('A', a, b), ('B', d, e), ('C', f, g), ('smaller', *i8.NAMED['smaller'])):
        s, old = h.encode(x, 0, y, 0), c.earlier(x, 0, y, 0)
        early, late = (h.results(s, early=k, limit=i8.WIDE) for k in (True, False))
        sizes = [sorted(map(c.links, gs)) for gs in (early, late, old)]
        assert name != 'A' or not any(z.fibre(1) for z in early+late+old)
        assert name != 'B' or not any(map(i8.free, early+late+old))
        eight = [14, 14, 18, 18, 26, 26, 32, 32]
        assert name != 'C' or sizes[:2] == [eight, eight] and c.same(early, late) and not any(
            c.among(z, old) for z in early)
        assert name != 'smaller' or sizes == [[7, 7]]*3 and c.same(early, old) and c.same(late, old)
        stats[f'controls: Example {name}, links of the results first, last, G8b: {sizes}'] += 1


JOBS = [(long,), (named,), (apart,), (repairs,), (opaque,), (controls,)] + [
    (small, k, 4) for k in range(4)] + [(timing, k, 4) for k in range(4)] + [
    (larger, k, w) for k, w in enumerate((0, 0, 0, .3, .3))] + [(outside, k) for k in range(2)]


def job(k):
    run, *args = JOBS[k]
    stats = Counter()
    run(stats, *args)
    return stats


def suite(workers=4):
    total = Counter()
    with ProcessPoolExecutor(workers) as pool:
        for part in pool.map(job, range(len(JOBS))):
            total += part
    print('Seed', SEED, 'jobs', len(JOBS))
    print('Bounds', dict(atoms=ATOMS, depth=DEPTH, links_of_a_cut=CUT, links_first=EARLY,
                         links_last=LATE, links_long=LONG, runs=RUNS, samples=SAMPLES,
                         between=BETWEEN, draws=DRAWS, links_repaired=REPAIRED,
                         tokens_outside=OUTSIDE, hughes_links=j8.LIMIT))
    for k, n in sorted(total.items()):
        print(f'  {k}: {n}')
    once = 'small: every leaf of the cut formula used once, '
    assert (total[once+'clean, the results of G8b'], total[once+'no order, bridged, no result of G8b']) == (258, 32)
    assert (total['small: early results'], total['small: early results that need Mix']) == (332, 24)
    assert (total['small: late results'], total['long: cuts with 8 late results']) == (672, 8)
    print('mismatches 0')
    return total


if __name__ == '__main__':
    assert __debug__, 'Run without -O'
    suite()
