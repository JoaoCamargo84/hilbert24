"""Bounded checks of Hughes's cut elimination for G8h. Run without -O.
Use --trace NAME for one example.

  figure     Hughes's worked example, which is the two-by-two grid of G8a
  fixtures   the seed-802 literal cuts of check_g8a.py
  pairs      every pair of small Annals proofs at a literal cut
  lemma      hubs and projections of every small coupling
  compound   every order of steps from the compound cuts of check_g8b.py
  timing     garbage collected first, last and at any time
  leaves     the same for all small cuts with every leaf of the cut formula used
  mixfree    compound cuts of all small Mix-free LK* proofs, compared with G8b

A link is a couple of tokens. The spare part of an input is the hub of the
links that avoid the cut port. docs/classical/propositional/hughes-and-mckinley.md explains the statements.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
import random

if __package__:
    from . import hughes_cut as h
    from .atomic_cut import Proof, cut
    from .check_g8a import double, fixtures as seed_802, paired, recognize, target, validate
    from .check_g8b import cases, identity
    from .compound_cut import disjoint, dual, hub, restrict, route
    from .unit_cut import decomposes, distinct, isomorphic, outcomes
else:
    import hughes_cut as h
    from atomic_cut import Proof, cut
    from check_g8a import double, fixtures as seed_802, paired, recognize, target, validate
    from check_g8b import cases, identity
    from compound_cut import disjoint, dual, hub, restrict, route
    from unit_cut import decomposes, distinct, isomorphic, outcomes


SEED = 802
DEPTH = 3       # nested connectives of a cut formula
COPIES = 4      # links of an input at one leaf of the cut formula
LINKS = 32      # links of a coupling, while the steps are taken in every order
VALID = 12      # links of a hub that is checked against every union of links


def links(g):
    return len(g.site)//2


def depth(f):
    return 0 if f is None or h.literal(f) else 1 + max(depth(f[1]), depth(f[2]))


def bounded(stats, *ports):
    """Keep to the bounds on the cut formula and on the use of its leaves."""
    for g, z in ports:
        deep = depth(g.seq[z])
        most = max(Counter(g.site[u] for u in g.fibre(z)).values(), default=0)
        assert deep <= DEPTH and most <= COPIES
        for k, n in (('largest depth of a cut formula', deep),
                     ('largest number of links at a leaf of the cut formula', most),
                     ('largest number of links of an input', links(g))):
            stats[k] = max(stats[k], n)


def spare(g, z):
    port = set(g.fibre(z))
    return hub(restrict(g, {u for u in g.site if u not in port and g.mate[u] not in port}))


def beside(*gs):
    out = gs[0]
    for g in gs[1:]:
        assert out.seq == g.seq
        out = h.number(route(disjoint(out, g), out.seq, [(i,) for i in range(len(out.seq))]*2))
    return out


def copies(g, k):
    return beside(restrict(g, set()), *[g]*k)


def leftovers(x, a, y, b):
    """The spare parts of both inputs over the residual sequent."""
    m, n = len(x.seq)-1, len(y.seq)-1
    rest = x.seq[:a] + x.seq[a+1:] + y.seq[:b] + y.seq[b+1:]
    return (route(spare(x, a), rest, [(0,) if i == a else (i-int(i > a),) for i in range(m+1)]),
            route(spare(y, b), rest, [(0,) if i == b else (m+i-int(i > b),) for i in range(n+1)]))


def among(g, gs):
    return any(isomorphic(g, k) for k in gs)


def same(fs, gs):
    return all(among(f, gs) for f in fs) and all(among(g, fs) for g in gs)


def good(g, stats):
    """A hub is an Annals proof."""
    assert g.site and not h.failing(g)
    h.coupling(g)
    if links(g) <= VALID:
        assert validate(g) is None
        stats['hubs validated'] += 1
    return g


# Hughes's example on page 54 of the paper.

def figure(stats):
    a = ('&', -1, -1), ('&', 1, 1)
    g = paired([*a, 1], [(2,), (0, 0), (2,), (0, 1)], [(1, 3)])
    k = paired([*a, -1], [(1, 0), (2,), (1, 1), (2,)], [(0, 2)])
    once = paired([*a, 1], [(2,), (0, 1), (1, 0), (0, 0), (1, 1), (0, 0)],
                  [(1, 3), (1, 5), (2, 4)])
    assert isomorphic(h.insert(g, 0, k), once)
    gk = paired(a, [(1, 0), (0, 0), (1, 1), (0, 0), (1, 0), (0, 1), (1, 1), (0, 1)],
                [(i, j) for i, j in product((1, 3), (5, 7))] + [(0, 2), (4, 6)])
    kg = paired(a, [(1, 0), (0, 0), (1, 0), (0, 1), (1, 1), (0, 0), (1, 1), (0, 1)],
                [(i, j) for i, j in product((0, 2), (4, 6))] + [(1, 3), (5, 7)])
    assert isomorphic(h.insert_all(g, 2, k), gk) and isomorphic(h.insert_all(k, 2, g), kg)
    f = h.conjoin(k, g, 2)
    assert h.project(f, 2, 0) == k.rename({u: (0, u) for u in k.site})
    assert h.project(f, 2, 1) == g.rename({u: (1, u) for u in g.site})
    assert isomorphic(h.literal_cut(f, 2, 0), kg) and isomorphic(h.literal_cut(f, 2, 1), gk)
    # The same proof from the two contracted inputs of G8a.
    x, y = double(1), double(-1)
    s = h.encode(x, 1, y, 1)
    both = [cut(x, 1, y, 1, copy=1), cut(x, 1, y, 1, copy=0)]
    assert not isomorphic(*both) and same(h.results(s), both)
    turned = f._replace(seq=(*a, ('&', 1, -1)), site={
        u: (2, 1-p[1]) if p[0] == 2 else p for u, p in f.site.items()})
    assert isomorphic(turned, s.graph)
    stats['figures of Hughes 2006'] += 6


# The seed-802 cuts.

def fixtures(stats):
    rng = random.Random(SEED)

    def shuffled(g):
        return g.rename(dict(zip(g.site, rng.sample(list(g.site), len(g.site)))))

    for (x, a), (y, b) in product(seed_802(1), seed_802(-1)):
        if len(x.site) > 6 and len(y.site) > 6:
            continue
        x, y = shuffled(x), shuffled(y)
        s = h.encode(x, a, y, b)
        h.coupling(s.graph)
        m, n = len(x.fibre(a)), len(y.fibre(b))
        bounded(stats, (x, a), (y, b))
        assert h.lax(s.graph) and (not h.failing(s.graph)) == (bool(m) == bool(n))
        parts = leftovers(x, a, y, b)
        for side in (0, 1):
            out = h.coupling(h.literal_cut(s.graph, s.cuts[0], side))
            for order in (sorted, lambda ys: rng.sample(ys, len(ys))):
                assert isomorphic(out, h.literal_cut(s.graph, s.cuts[0], side, order))
                stats['insertion orders'] += 1
            apart = h.coupling(h.separated(x, a, y, b, side))
            k, other = (n, m) if side else (m, n)
            if other or not k:
                assert isomorphic(apart, cut(x, a, y, b, copy=1-side))
                stats['separated variant equal to G8a'] += 1
            else:
                stats['separated variant without an orientation of G8a'] += 1
            want = beside(hub(apart), copies(parts[side], k), parts[1-side])
            assert isomorphic(good(hub(out), stats), want)
            stats['fixture reductions'] += 1


# Every pair of small Annals proofs.

def couplings(seq, k, keep=lambda g: True):
    """Every coupling with k links over the sequent, one per edge set."""
    labels, edges = target(seq)
    ends = [(s, t) for s in labels for t in labels if labels[s] > 0 and labels[t] == -labels[s]]
    for group in combinations_with_replacement(ends, k):
        site = dict(enumerate(s for p in group for s in p))
        can = [frozenset((u, v)) for u, v in combinations(site, 2)
               if u ^ 1 != v and frozenset((site[u], site[v])) in edges]
        for bits in range(1 << len(can)):
            g = Proof(tuple(seq), site, {i: i ^ 1 for i in site},
                      frozenset(e for i, e in enumerate(can) if bits >> i & 1))
            if keep(g) and decomposes(g):
                yield g


def annals(seq, k):
    return distinct(couplings(seq, k, lambda g: not h.failing(g)))


SMALL = [[1, -1], [1, 2, -2], [1, -1, 2, -2], [1, -1, 1, -1], [1, ('&', -1, 2), -2],
         [1, ('&', -1, -1)], [1, ('&', -1, -1), 1], [1, ('&', -1, -1), 1, 1],
         [1, ('|', -1, 1), ('&', 2, -1), -2], [1, ('&', 2, 3), -2, -3]]


def flip(f):
    return -f if h.literal(f) else (f[0], flip(f[1]), flip(f[2]))


class Port:
    """What the statements say about one input with the cut at root 0."""
    def __init__(self, g):
        hits = set(g.fibre(0))
        inside = hits | {g.mate[u] for u in hits}
        self.hits = len(hits)
        self.loose = links(g)-len(hits)
        self.spare = links(spare(g, 0))
        self.free = not any(u in inside for e in g.edges for u in e)
        self.plain = not self.loose and not g.edges


@lru_cache(None)
def pool():
    out = [g for seq in SMALL for k in (1, 2, 3) for g in annals(seq, k)]
    out += annals([1, ('&', -1, -1), 1], 4)
    ports = [Port(g) for g in out]
    neg = [Proof(tuple(map(flip, g.seq)), g.site, g.mate, g.edges) for g in out]
    return out, neg, ports


def crossed(a, b):
    """The exception of the agreement theorem, for f1[f2] with a on the left."""
    return bool(a.loose and b.hits == a.hits+1 and a.free and not b.spare
                and (a.hits == 1 or b.plain))


def inputs(stats):
    out, _, ports = pool()
    for g, p in zip(out, ports):
        assert validate(g) is None
        r = recognize(g)
        if r.image.lkstar and r.lkstar_mixes == 0:
            assert not (p.hits and p.spare)
            stats['Mix-free LK* inputs, none with a spare part'] += 1
        stats['small Annals proofs'] += 1
        stats['inputs with a spare part'] += bool(p.hits and p.spare)
    bounded(stats, *((g, 0) for g in out))


def pairs(stats, part, parts):
    xs, ys, ports = pool()
    for i, j in product(range(len(xs)), repeat=2):
        if (i+j) % parts != part:
            continue
        x, y, a, b = xs[i], ys[j], ports[i], ports[j]
        s = h.encode(x, 0, y, 0)
        hub_of = [hub(h.literal_cut(s.graph, s.cuts[0], side)) for side in (0, 1)]
        g8a = [cut(x, 0, y, 0, copy=1), cut(x, 0, y, 0, copy=0)]
        none = not a.spare and not b.spare
        stats['pairs'] += 1
        for side, (c, d) in enumerate(((a, b), (b, a))):
            assert links(hub_of[side]) == (c.loose if d.hits or not c.hits else c.spare) + (
                c.hits*(links(y if side == 0 else x)-(0 if d.hits else d.loose-d.spare)
                        + c.spare) + d.spare if d.hits else c.hits*(d.spare+c.spare)+d.spare)
        if a.hits and b.hits:
            stats['pairs with both ports used'] += 1
            stats['pairs without a spare part'] += none
            equal = isomorphic(*g8a)
            assert equal == ((a.hits == 1 or b.plain) and (b.hits == 1 or a.plain))
            stats['pairs with equal orientations of G8a'] += equal
            for side, (c, d) in enumerate(((a, b), (b, a))):
                assert isomorphic(hub_of[side], g8a[side]) == none
                other = isomorphic(hub_of[side], g8a[1-side])
                assert other == (none and equal or crossed(c, d))
                stats['crossed agreements'] += crossed(c, d)
                stats['crossed agreements with several links'] += crossed(c, d) and c.hits > 1
        elif a.hits or b.hits:
            stats['pairs with one port used'] += 1
            used, side = (a, 0) if a.hits else (b, 1)
            # f1[f2] copies the leftovers, f2[f1] keeps them once.
            assert isomorphic(*g8a)
            assert isomorphic(hub_of[1-side], g8a[0]) == (not used.spare)
            assert not isomorphic(hub_of[side], g8a[0])
            assert isomorphic(hub_of[side], copies(hub_of[1-side], used.hits+1))
            first = h.results(s, early=True)
            assert len(first) == 1 and isomorphic(first[0], hub_of[1-side])
        else:
            stats['pairs with no port used'] += 1
            assert isomorphic(*hub_of) and not among(hub_of[0], g8a)


# Lemma 6.1.

LEMMA = [([('&', 1, 1), -1, -1], 3), ([('&', 1, 2), -1, -2], 4), ([('&', 1, -1)], 2),
         ([('&', 1, -1), 1, -1], 3), ([('&', ('|', 1, -1), 2), -2], 4),
         ([('&', ('|', 1, 2), 3), ('|', -1, ('&', -2, -3))], 3),
         ([('&', ('&', 1, 1), 1), -1], 4), ([('&', 1, ('|', ('&', -1, 1), -1))], 3),
         ([('&', ('|', 1, -1), ('|', 1, -1))], 3), ([('&', 1, 1), ('&', -1, -1)], 3)]


def lemma(stats):
    rng = random.Random(SEED)
    for seq, most in LEMMA:
        for k in range(1, most+1):
            for g in couplings(seq, k):
                stats['couplings'] += 1
                # Lemma 5.2: deletions in a random order. Lemma 5.4: all factors.
                f = g
                while bad := sorted(map(sorted, h.failing(f))):
                    f = h.delete(f, frozenset(rng.choice(bad)))
                assert f == hub(g)
                parts = list(h.couples(g))
                factors = [frozenset().union(*c) for n in range(k+1)
                           for c in combinations(parts, n)
                           if not h.failing(restrict(g, frozenset().union(*c)))]
                assert frozenset().union(*factors) == f.site.keys()
                stats['sets of links tested for Lemma 5.4'] += 2**k
                if not h.lax(g):
                    continue
                stats['lax couplings'] += 1
                for side in (0, 1):
                    assert h.lax(h.coupling(h.project(g, 0, side)))
                    stats['projections'] += 1


# Compound cuts.

def advance(level, stats, bound):
    """All next states, one per isomorphism class. Every step is checked."""
    new = {}
    for t in level:
        assert h.measure(t) <= sum(map(h.connectives, t.graph.seq))
        for z, _, u in h.reductions(t):
            assert h.measure(u) == h.measure(t)-1
            if links(u.graph) > bound:
                stats['states beyond the bound'] += 1
                continue
            assert h.lax(h.coupling(u.graph))
            for c in u.cuts:
                assert u.graph.seq[c] == ('&', u.graph.seq[c][1], dual(u.graph.seq[c][1]))
            stats['steps'] += 1
            new.setdefault((u.graph.seq, u.cuts), []).append(u.graph)
    return [h.State(g, k) for (_, k), gs in new.items() for g in distinct(gs)]


def compound(stats):
    for x, y, _ in cases():
        for x, y in ((x, y), (y, x)):
            s = h.encode(x, 0, y, 0)
            s = s._replace(graph=h.coupling(h.number(s.graph)))
            stats['compound cuts'] += 1
            bounded(stats, (x, 0), (y, 0))
            need = sum(h.rank(s.graph.seq[c]) for c in s.cuts)
            stats['largest measure of a cut'] = max(stats['largest measure of a cut'], need)
            level, dropped = [s], stats['states beyond the bound']
            for _ in range(need):
                level = advance(level, stats, LINKS)
            assert all(not t.cuts for t in level)
            stats['compound cuts with every order complete'] += (
                dropped == stats['states beyond the bound'])
            for t in level:
                good(hub(t.graph), stats)
                stats['final couplings'] += 1


# Garbage collection.

def every(s, bound=LINKS):
    """The final hubs of all runs, with collection steps at any time."""
    seen, todo, final = {}, [s], []
    while todo:
        t = todo.pop()
        found = seen.setdefault((t.graph.seq, t.cuts), [])
        if among(t.graph, found):
            continue
        found.append(t.graph)
        assert links(t.graph) <= bound
        after = [u for _, _, u in h.reductions(t)]
        assert all(h.measure(u) < h.measure(t) for u in after)
        rest = list(h.collections(t))
        assert all(h.measure(u) == h.measure(t) and links(u.graph) < links(t.graph)
                   for u in rest)
        if not after + rest:
            final.append(t.graph)
        todo += after + rest
    return distinct(final), sum(map(len, seen.values()))


def strategies(s, stats):
    """The results of collecting first, last and at any time."""
    first, last = (h.results(s, early=e) for e in (True, False))
    whole, states = every(s)
    for g in first + last + whole:
        good(g, stats)
    assert all(among(g, whole) for g in first + last)
    stats['states of all runs'] += states
    return first, last, whole


def examples():
    """The inputs and the numbers of links of the results: garbage collected
    first, last, at any time, and the results of G8a or G8b."""
    p, q = 1, 2
    yield 'mix-pair', (paired([p, -p, q, -q], [(0,), (1,), (2,), (3,)]), 0,
                       paired([-p, p], [(1,), (0,)]), 0), ([3], [3], [3], [2])
    yield 'crossed', (paired([p, -p, q, -q], [(0,), (1,), (2,), (3,)]), 0,
                      paired([-p, p], [(1,), (0,)]*2), 0), ([4, 5], [4, 5], [4, 5], [3, 4])
    yield 'unused-port', (paired([p, -p], [(0,), (1,)]), 0,
                          paired([-p, q, -q], [(1,), (2,)]), 0), ([1], [1, 2], [1, 2], [1])
    yield 'unused-ports', (paired([p, q, -q], [(1,), (2,)]), 0,
                           paired([-p, 3, -3], [(1,), (2,)]), 0), ([2], [2], [2], [1, 1])
    yield 'grid', (double(1), 1, double(-1), 1), ([4, 4], [4, 4], [4, 4], [4, 4])
    yield 'delay', (paired([('|', p, -p)], [(0, 0), (0, 1)]), 0,
                    paired([('&', -p, p), -p, p], [(1,), (0, 1), (0, 0), (2,)], [(1, 2)]), 0), (
        [1], [2], [1, 2], [1])
    yield 'context', (paired([('|', p, -p)], [(0, 0), (0, 1)]), 0,
                      paired([('&', -p, p), ('&', ('|', -p, p), p), -p],
                             [(1, 0, 1), (0, 0), (1, 0, 0), (0, 1), (1, 1), (2,)],
                             [(1, 3), (0, 4), (2, 4)]), 0), (
        [3], [5, 5, 6], [3, 5, 5, 6], [2])
    yield 'twice', (paired([('|', p, -p)], [(0, 0), (0, 1)]), 0,
                    paired([('&', -p, p), ('&', p, p), -p],
                           [(1, 0), (0, 0), (1, 1), (0, 0), (0, 1), (2,)],
                           [(1, 4), (3, 4), (0, 2)]), 0), (
        [2, 4, 4], [4, 4, 6, 6], [2, 4, 4, 6, 6], [2])
    yield 'unused-leaf', (paired([('|', p, q), -p], [(0, 0), (1,)]), 0,
                          paired([('&', -p, -q), p, q],
                                 [(1,), (0, 0), (2,), (0, 1)], [(1, 3)]), 0), (
        [1], [1, 3, 4], [1, 2, 3, 4], [1])
    yield 'identity', (identity(('&', p, q)), 0, identity(('|', -p, -q)), 0), (
        [2], [3, 3, 4], [2, 3, 3, 4], [2])


# Mix rules of the results for Mix-free inputs, with garbage collected first and last.
MIXES = {'delay': ([0], [1]), 'identity': ([0], [1, 1, 1]), 'context': ([0], [1, 1, 1]),
         'twice': ([0, 1, 2], [1, 2, 2, 4])}


def earlier(x, a, y, b):
    """All results of G8a or G8b."""
    if not h.literal(x.seq[a]):
        return outcomes(x, a, y, b)
    m, n = len(x.fibre(a)), len(y.fibre(b))
    return distinct([cut(x, a, y, b, copy=c) for c, live in ((1, n or not m), (0, m or not n))
                     if live])


def common(new, old):
    return 'the results of G8b' if same(new, old) else (
        'some result of G8b' if any(among(g, old) for g in new) else 'no result of G8b')


def mixes(g):
    """The number of Mix rules, or None outside the LK* image."""
    r = recognize(g)
    return r.lkstar_mixes if r.image.lkstar else None


def timing(stats):
    for name, (x, a, y, b), want in examples():
        assert validate(x) is None and validate(y) is None
        out = [*strategies(h.encode(x, a, y, b), stats), earlier(x, a, y, b)]
        assert tuple(sorted(map(links, gs)) for gs in out) == want, name
        if name in MIXES:
            assert all(mixes(g) == 0 for g in (x, y, *out[3]))
            assert tuple(sorted(map(mixes, gs)) for gs in out[:2]) == MIXES[name]
            # Collected last, no result is one of G8b. Collected first, they are the
            # results of G8b for delay and identity, one of three for twice and
            # none for context.
            assert not any(among(g, out[1]) for g in out[3])
            assert same(out[0], out[3]) == (name in ('delay', 'identity'))
            assert all(among(g, out[0]) == (name != 'context') for g in out[3])
        stats['named examples'] += 1
    # One used port: k+1 copies of the leftovers for every k up to the number of links.
    for m in range(1, 5):
        for y in (paired([-1, 2, -2], [(1,), (2,)]),
                  paired([-1, 2, ('&', -2, 3), -3], [(1,), (2, 0), (3,), (2, 1)], [(1, 3)])):
            x = paired([1, -1], [(0,), (1,)]*m)
            assert validate(x) is None and validate(y) is None
            first, last, whole = strategies(h.encode(x, 0, y, 0), stats)
            one = first[0]
            assert len(first) == 1 and same(last, [one, copies(one, m+1)])
            assert same(whole, [copies(one, k+1) for k in range(m+1)])
            stats['unused ports collected at any time'] += 1


def places(f):
    return {()} if h.literal(f) else {(i, *p) for i in (0, 1) for p in places(f[1+i])}


def leaves(stats):
    """All pairs with at most four links in all that use every root and every
    leaf of the cut formula. It has two leaves, and beside it are literals over
    its atoms. The example `delay` is the only pair with three links."""
    smallest = []
    for f in (('|', 1, 2), ('|', 1, 1), ('|', 1, -1)):
        literals = sorted({s*abs(a) for a in f[1:] for s in (1, -1)})
        rows = {}
        for root in (f, dual(f)):
            rows[root] = [
                g for n in range(5) for rest in combinations_with_replacement(literals, n)
                for k in (1, 2, 3) for g in annals([root, *rest], k)
                if {g.site[u][1:] for u in g.fibre(0)} == places(root)
                and all(g.fibre(i) for i in range(1, n+1))]
        for x, y in product(rows[f], rows[dual(f)]):
            if links(x)+links(y) > 4:
                continue
            s = h.encode(x, 0, y, 0)
            assert not h.failing(s.graph)
            first, last = (h.results(s, early=e, limit=LINKS) for e in (True, False))
            stats['cuts with every leaf used'] += 1
            if first is None or last is None:
                stats['cuts with every leaf used, beyond the bound'] += 1
                continue
            for g in first + last:
                good(g, stats)
            part = common(first, earlier(x, 0, y, 0))
            stats[f'cuts with every leaf used, garbage first, {part}'] += 1
            if mixes(x) == mixes(y) == 0:
                stats[f'cuts with every leaf used and no Mix, garbage first, {part}'] += 1
            if not same(first, last):
                stats['cuts with every leaf used, results depend on the time'] += 1
                smallest.append((links(x)+links(y), len(x.seq)+len(y.seq), x, y))
    smallest.sort(key=lambda r: r[:2])
    (n, _, x, y), other = smallest[:2]
    _, (a, _, b, _), _ = next(e for e in examples() if e[0] == 'delay')
    assert isomorphic(x, a) and isomorphic(y, b) and n == 3 and other[0] == 4


# Mix-free LK* proofs from their rules.

def join(g, i, j, f, a, b):
    """Roots i < j become one root f, with the prefixes a and b."""
    seq = tuple(f if k == i else e for k, e in enumerate(g.seq) if k != j)
    return route(g, seq, [(i, *a) if k == i else (i, *b) if k == j else (k-int(k > j),)
                          for k in range(len(g.seq))])


# In a derivation a disjunct may be unused until a contraction with a copy that uses it.
# It is written as None. With at most two nested connectives the contraction is one of two
# conjunctions, and the unused disjunct stands beside a literal in one of their parts.

def unused(f):
    return f is None or not h.literal(f) and (unused(f[1]) or unused(f[2]))


def fill(f, g):
    """The common formula of two copies with unused parts, or None."""
    if f is None or g is None or f == g:
        return f or g
    if h.literal(f) or h.literal(g) or f[0] != g[0]:
        return None
    parts = [(a, b, fill(a, b)) for a, b in zip(f[1:], g[1:])]
    if any(c is None and (a or b) for a, b, c in parts):
        return None
    return f[0], parts[0][2], parts[1][2]


def unary(g, last):
    """Contraction and the rules for |, in both orders. A proof with the largest number of
    links gets no new unused disjunct, because no conjunction can follow."""
    for i, j in combinations(range(len(g.seq)), 2):
        a, b = g.seq[i], g.seq[j]
        f = fill(a, b)
        if f:
            yield join(g, i, j, f, (), ())
        if not unused(a) and not unused(b):
            yield join(g, i, j, ('|', a, b), (0,), (1,))
            yield join(g, i, j, ('|', b, a), (1,), (0,))
    for i, a in enumerate(g.seq):
        if h.literal(a) and not last:
            for f, k in ((('|', a, None), 0), (('|', None, a), 1)):
                yield route(g, tuple(f if j == i else e for j, e in enumerate(g.seq)),
                            [(j, k) if j == i else (j,) for j in range(len(g.seq))])


def hopeless(g):
    """Some root has an unused disjunct, and no other root can fill it."""
    return any(unused(f) and not any(fill(f, e) for j, e in enumerate(g.seq) if j != i)
               for i, f in enumerate(g.seq))


def tensor(x, i, y, j):
    m, n = len(x.seq), len(y.seq)
    g = route(disjoint(x, y), x.seq+y.seq, [(k,) for k in range(m+n)])
    new = {frozenset(((0, u), (1, v))) for u, v in product(x.fibre(i), y.fibre(j))}
    return join(g._replace(edges=g.edges | new), i, m+j, ('&', x.seq[i], y.seq[j]), (0,), (1,))


def exchanges(g):
    """The permutations q of equal roots, each with the proof whose root q[i] is root i of g."""
    for q in permutations(range(len(g.seq))):
        if all(g.seq[i] == g.seq[k] for i, k in enumerate(q)):
            yield q, route(g, g.seq, [(k,) for k in q])


def occurrences(g):
    """One root from every class of roots that a symmetry of g exchanges."""
    same_ = [q for q, x in exchanges(g) if isomorphic(x, g)]
    return [i for i in range(len(g.seq)) if min(q[i] for q in same_) == i]


def ends(g):
    return g.seq, tuple(sorted((g.site[u], g.site[g.mate[u]]) for u in g.site))


def proofs(most, deep):
    """All Mix-free LK* proofs over one atom with at most so many links and nested
    connectives that use every leaf, up to isomorphism and the order of the roots."""
    assert deep <= 2
    level = {}
    for n in range(1, most+1):
        todo = [paired([1, -1], [(0,), (1,)])] if n == 1 else [
            tensor(x, i, y, j) for k in range(1, n) for x in level[k] for y in level[n-k]
            for i in range(len(x.seq)) for j in range(len(y.seq))]
        found = defaultdict(list)
        while todo:
            g = todo.pop()
            if max(map(depth, g.seq)) > deep or n == most and hopeless(g):
                continue
            order = sorted(range(len(g.seq)), key=lambda i: repr(g.seq[i]))
            g = h.number(route(g, tuple(g.seq[i] for i in order),
                               [(order.index(i),) for i in range(len(order))]))
            if not any(among(x, found[ends(x)]) for _, x in exchanges(g)):
                assert links(g) == n
                found[ends(g)].append(g)
                todo += unary(g, n == most)
        level[n] = [g for gs in found.values() for g in gs]
    out = [g for gs in level.values() for g in gs if not any(map(unused, g.seq))]
    assert all(mixes(g) == 0 for g in out)
    return out


def once(g, z):
    """Every leaf of root z has one token, and tokens on both sides of a conjunction
    of z are adjacent."""
    at = {g.site[u][1:]: u for u in g.fibre(z)}
    return len(at) == len(g.fibre(z)) and at.keys() == places(g.seq[z]) and all(
        frozenset(at[v[1:]] for v in e) in g.edges for e in target((g.seq[z],))[1])


def mixfree(stats):
    roots = defaultdict(list)
    for g in proofs(3, 2):
        stats['Mix-free LK* proofs with at most 3 links'] += 1
        for i in occurrences(g):
            roots[g.seq[i]].append((g, i))
    for f in [f for f in roots if not h.literal(f) and f[0] == '|' and dual(f) in roots]:
        for (x, i), (y, j) in product(roots[f], roots[dual(f)]):
            if links(x)+links(y) > 4:
                continue
            stats['Mix-free cuts'] += 1
            s, old = h.encode(x, i, y, j), earlier(x, i, y, j)
            assert all(mixes(g) == 0 for g in old)
            single = once(x, i) and once(y, j)
            if single:
                # Then G8b copies nothing.
                assert all(links(g) == links(x)+links(y)-len(places(f)) for g in old)
                stats['Mix-free cuts, every leaf used once'] += 1
            for name, early in (('first', True), ('last', False)):
                new = h.results(s, early=early, limit=LINKS)
                if new is None:
                    stats[f'Mix-free cuts, garbage {name}, beyond the bound'] += 1
                    continue
                part = common(new, old)
                # The smallest cuts for which early collection differs from G8b have 4 links.
                assert not early or same(new, old) or links(x)+links(y) == 4
                stats[f'Mix-free cuts, garbage {name}, {part}'] += 1
                if single:
                    stats[f'Mix-free cuts, every leaf used once, garbage {name}, {part}'] += 1
                for g in new:
                    good(g, stats)
                    # Every result is in the LK* image. Collected last, it needs a Mix.
                    assert mixes(g) is not None and (early or mixes(g))
                    stats[f'Mix-free cuts, garbage {name}, results'] += 1
                    stats[f'Mix-free cuts, garbage {name}, results with Mix'] += bool(mixes(g))


JOBS = [(figure,), (fixtures,), (inputs,), (lemma,), (compound,), (timing,), (leaves,),
        (mixfree,)] + [
    (pairs, k, 8) for k in range(8)]


def job(k):
    run, *args = JOBS[k]
    stats = Counter()
    run(stats, *args)
    return stats


def suite(workers=4):
    total = Counter()
    with ProcessPoolExecutor(workers) as pool_:
        for part in pool_.map(job, reversed(range(len(JOBS)))):
            for k, n in part.items():
                total[k] = max(total[k], n) if k.startswith('largest') else total[k]+n
    print('Seed', SEED, 'jobs', len(JOBS))
    for k, n in sorted(total.items()):
        print(f'  {k}: {n}')
    print('mismatches 0')
    return total


def text(f):
    if h.literal(f):
        return ('' if f > 0 else '~') + 'pqrstuvw'[abs(f)-1]
    return f'({text(f[1])} {f[0]} {text(f[2])})'


def show(g):
    order = {u: i for i, u in enumerate(sorted(g.site, key=lambda u: (g.site[u], repr(u))))}
    def spot(u):
        return f'{order[u]}@' + '.'.join(map(str, g.site[u]))
    pairs_ = sorted({tuple(sorted((order[u], order[g.mate[u]]))) for u in g.site})
    back = {i: u for u, i in order.items()}
    lines = ['  links ' + ', '.join(f'{spot(back[i])}-{spot(back[j])}' for i, j in pairs_)]
    if g.edges:
        lines.append('  edges ' + ', '.join(f'{i}-{j}' for i, j in sorted(
            tuple(sorted(order[u] for u in e)) for e in g.edges)))
    return '\n'.join(lines)


def trace(name):
    x, a, y, b = {n: args for n, args, _ in examples()}[name]
    s = h.encode(x, a, y, b)
    for title, g in (('left', x), ('right', y), ('encoding', h.number(s.graph))):
        print(title, 'over', ', '.join(map(text, g.seq)))
        print(show(g))
    out = dict(zip(('first', 'last', 'at any time'), strategies(s, Counter())))
    for when, gs in out.items():
        print(f'garbage collected {when}: {len(gs)} result{"s"[:len(gs) != 1]}')
        for g in sorted(gs, key=links):
            print(show(h.number(g)))
    print('results of', 'G8a' if h.literal(x.seq[a]) else 'G8b')
    for g in earlier(x, a, y, b):
        print(show(h.number(g)))


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--trace', choices=[n for n, _, _ in examples()],
                        help='print the inputs and all results of one example')
    args = parser.parse_args()
    if args.trace:
        trace(args.trace)
    else:
        suite()


if __name__ == '__main__':
    assert __debug__, 'Run without -O'
    main()
