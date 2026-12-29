"""Bounded checks for G8k. See docs/classical/propositional/hughes-and-mckinley.md. Run without -O.

  sample     the 308 cuts of G8h, with the criterion `balance`
  named      the named examples of G8h and the inputs of compound_apart
  single     random Mix-free inputs with two atoms and up to eight links in all,
             where every leaf of the cut formula has one link
  time       early against late collection, without and with Mix
  small      a second enumeration of the 1,923 small Mix-free proofs
  repairs    all orders of the repairs of G8j
  mckinley   Example 15, Examples A to C and `Smaller`

Nothing here is used in a proof. A state beyond a bound is counted as unexplored.
"""
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, combinations_with_replacement, permutations, product
import random

if __package__:
    from . import (check_g8h as c, check_g8i as i8, check_g8j as j8, export_g8h as e,
                   hughes_cut as h, mckinley_cut as m)
    from .check_g8a import paired
    from .check_g8b import fan, identity
    from .compound_cut import disjoint, dual, hub
    from .unit_cut import distinct, isomorphic
else:
    import check_g8h as c
    import check_g8i as i8
    import check_g8j as j8
    import export_g8h as e
    import hughes_cut as h
    import mckinley_cut as m
    from check_g8a import paired
    from check_g8b import fan, identity
    from compound_cut import disjoint, dual, hub
    from unit_cut import distinct, isomorphic


SEED = 811
ATOMS = 2       # atoms of the random inputs
DEPTH = 3       # nested connectives of a random cut formula
INPUT = 5       # links of one random input
CUT = 8         # links of both inputs of a random cut
STATE = 24      # links of a state during the steps of a random cut
TIMED = 24      # the same for the time of collection
PAIR = 6        # links of both inputs there
SAMPLE = 32     # the same for the 308 cuts
WIDE = 100      # the same for two identities and for the inputs of compound_apart
GROW = 4000     # random proofs in a pool
TRIES = 700     # random cuts of each kind
FORMS = 5000    # states of McKinley's steps with arbitrary subnets


def conjunctions(f):
    return 0 if h.literal(f) else (f[0] == '&') + conjunctions(f[1]) + conjunctions(f[2])


def pure(f):
    """Only one connective occurs."""
    def only(f, o):
        return h.literal(f) or f[0] == o and only(f[1], o) and only(f[2], o)
    return only(f, '|') or only(f, '&')


def balance(g, z):
    """The parts of g that hang together without the edges at the root z, minus the number
    that a single copy of the formula needs. Zero is the criterion."""
    up = {u: u for u in g.site}

    def find(u):
        while up[u] != u:
            u = up[u]
        return u
    for u in g.site:
        up[find(u)] = find(g.mate[u])
    for u, v in map(tuple, g.edges):
        if g.site[u][0] != z:
            up[find(u)] = find(v)
    return len({find(u) for u in g.site})-1-conjunctions(g.seq[z])


def early(x, a, y, b, limit):
    return h.results(h.encode(x, a, y, b), early=True, limit=limit)


def sample(stats):
    for f, xs, ys in e.sample():
        for (x, a), (y, b) in product(xs, ys):
            if c.links(x)+c.links(y) > 4:
                continue
            # The list has one of the two cuts that differ by the names p and -p.
            new, old = early(x, a, y, b, SAMPLE), c.earlier(x, a, y, b)
            part = c.common(new, old)
            single = c.once(x, a) and c.once(y, b)
            stats['cut formulas whose first literal is p'] += 1
            if single:
                level = balance(x, a) == balance(y, b) == 0
                assert level == (part == 'the results of G8b')
                stats['single copies', 'pure' if pure(f) else 'mixed', part] += 1
            else:
                stats['several copies', part] += 1
            late = h.results(h.encode(x, a, y, b), limit=SAMPLE)
            if late is None:
                stats['late collection beyond the bound'] += 1
            else:
                assert not c.same(new, late) and c.common(late, old) == 'no result of G8b'
                stats['late collection differs'] += 1


def axiom(rng, atoms):
    a = rng.randrange(1, atoms+1)
    return paired([a, -a], [(0,), (1,)])


def grow(rng, n, mix):
    """A random derivation with n axioms, with contraction and, if allowed, Mix and unused
    disjuncts."""
    if n == 1:
        g = axiom(rng, ATOMS)
    else:
        k = rng.randrange(1, n)
        x, y = grow(rng, k, mix), grow(rng, n-k, mix)
        if mix and rng.random() < .4:
            k = len(x.seq)
            g = c.route(disjoint(x, y), x.seq+y.seq, [(i,) for i in range(k+len(y.seq))])
        else:
            g = c.tensor(x, rng.randrange(len(x.seq)), y, rng.randrange(len(y.seq)))
    for _ in range(rng.randrange(3)):
        if len(g.seq) < 2:
            break
        i, j = sorted(rng.sample(range(len(g.seq)), 2))
        a, b = g.seq[i], g.seq[j]
        if a == b and rng.random() < .6:
            g = c.join(g, i, j, a, (), ())
        else:
            g = c.join(g, i, j, ('|', a, b), (0,), (1,))
        if mix and rng.random() < .15:
            i = rng.randrange(len(g.seq))
            f, s = ('|', g.seq[i], 1), (i, 0)
            g = c.route(g, tuple(f if k == i else a for k, a in enumerate(g.seq)),
                        [s if k == i else (k,) for k in range(len(g.seq))])
    return h.number(g)


def pool(rng, mix, keep, most, deep):
    out = defaultdict(list)
    for _ in range(GROW):
        g = grow(rng, rng.randrange(1, most+1), mix)
        if mix and rng.random() < .1:
            # An unused root.
            f = rng.choice('&|'), *rng.choice(((1, -1), (-1, 1), (1, 1), (-1, -1)))
            g = c.route(g, (*g.seq, f), [(k,) for k in range(len(g.seq))])
        for i, f in enumerate(g.seq):
            if not h.literal(f) and c.depth(f) <= deep and keep(g, i) and not any(
                    i == j and c.ends(g) == c.ends(k) and g.edges == k.edges for k, j in out[f]):
                out[f].append((g, i))
    return out, sorted((f for f in out if f[0] == '|' and out.get(dual(f))), key=repr)


def cuts(rng, mix, keep, most, both, deep):
    out, forms = pool(rng, mix, keep, most, deep)
    for _ in range(TRIES):
        f = rng.choice(forms)
        (x, a), (y, b) = rng.choice(out[f]), rng.choice(out[dual(f)])
        if c.links(x)+c.links(y) <= both:
            yield f, x, a, y, b


def single(stats):
    rng = random.Random(SEED)
    for f, x, a, y, b in cuts(rng, False, c.once, INPUT, CUT, DEPTH):
        kind = 'pure' if pure(f) else 'mixed'
        size = 'at least five links' if c.links(x)+c.links(y) >= 5 else 'fewer links'
        new = early(x, a, y, b, STATE)
        if new is None:
            stats[kind, 'beyond the bound'] += 1
            continue
        part = c.common(new, c.earlier(x, a, y, b))
        level = balance(x, a) == balance(y, b) == 0
        # Proved for pure formulas (`agreement_iff`), a conjecture for the others.
        assert level == (part == 'the results of G8b'), (c.show(x), a, c.show(y), b)
        if kind == 'pure':
            assert part != 'some result of G8b'
        stats[kind, size, part] += 1


def time(stats, mix):
    rng = random.Random(SEED+mix)
    name = 'with Mix' if mix else 'Mix-free'
    for f, x, a, y, b in cuts(rng, mix, lambda g, i: True, PAIR-2, PAIR, 2):
        s = h.encode(x, a, y, b)
        late = h.results(s, limit=TIMED)
        if late is None:
            stats[name, 'beyond the bound'] += 1
            continue
        equal = c.same(h.results(s, early=True, limit=TIMED), late)
        full = all({g.site[u][1:] for u in g.fibre(z)} == c.places(g.seq[z])
                   for g, z in ((x, a), (y, b)))
        # Two empty ports have no garbage at the cut (`time_unused`), one empty port has
        # (`time_one`), and equality needs every leaf if both are used (`time_needs`).
        used = bool(x.fibre(a))+bool(y.fibre(b))
        if used < 2:
            assert equal == (used == 0)
        else:
            assert full or not equal
        assert mix or not equal
        stats[name, f'{used} ports used', 'all leaves' if full else 'some leaf unused',
              'no difference' if equal else 'the time matters'] += 1


def mixed_pair():
    """The pair of `mixed_separates`: no port has a loop, and one is out of balance."""
    p, q = 1, 2
    a = '&', ('|', -p, p), ('|', p, p)
    x = paired([a, ('&', -p, -p)], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0), (0, 1, 1), (1, 1)],
               [(0, 2), (0, 4), (1, 2), (1, 4), (3, 5)])
    y = paired([dual(a), ('&', p, q), -q],
               [(0, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0), (0, 1, 1), (1, 0), (1, 1), (2,)],
               [(0, 2), (1, 4), (3, 6), (5, 6)])
    return x, y


def named(stats):
    x, y = mixed_pair()
    assert [balance(x, 0), balance(y, 0)] == [0, -1]
    assert c.common(early(x, 0, y, 0, SAMPLE), c.earlier(x, 0, y, 0)) == 'no result of G8b'
    stats['the pair of mixed_separates', 'no result of G8b'] += 1
    for name, (x, a, y, b), _ in c.examples():
        if h.literal(x.seq[a]) or c.mixes(x) != 0 or c.mixes(y) != 0:
            continue
        part = c.common(early(x, a, y, b, SAMPLE), c.earlier(x, a, y, b))
        if c.once(x, a) and c.once(y, b):
            level = balance(x, a) == balance(y, b) == 0
            assert level == (part == 'the results of G8b')
        stats['named examples', name, part] += 1
    p, q, r = 1, 2, 3
    small_ = [p, -p, q]
    both = [('&', ('|', a, b), l) for a in small_ for b in small_ for l in (p, -p, q, r)] + [
        ('&', ('|', p, q), ('&', a, b)) for a, b in ((p, p), (p, -p), (p, q), (-p, p), (-p, -p))]
    for f in [('&', p, q), ('&', p, p), ('&', p, -p), ('&', ('&', p, q), r),
              ('&', ('&', p, q), ('&', p, q))]+both:
        # Two identities. Those on the mixed formulas are out of balance on one side.
        x, y = identity(dual(f)), identity(f)
        kind = 'pure' if pure(f) else 'mixed'
        new = early(x, 0, y, 0, WIDE)
        if new is None:
            stats['two identities', kind, 'beyond the bound'] += 1
        else:
            part = c.common(new, c.earlier(x, 0, y, 0))
            level = balance(x, 0) == balance(y, 0) == 0
            assert level == pure(f) == (part == 'the results of G8b')
            stats['two identities', kind, part] += 1
        if f in both[1:]:
            continue
        # The identity against the identity with an axiom beside it, as in `compound_apart`.
        x = identity(dual(f))
        y = c.tensor(identity(f), 1, axiom(random.Random(0), 1), 0)
        new = early(x, 0, y, 0, WIDE)
        if new is None:
            stats['compound_apart', 'beyond the bound'] += 1
            continue
        assert c.common(new, c.earlier(x, 0, y, 0)) == 'no result of G8b'
        assert balance(y, 0) != 0
        stats['compound_apart', 'no result of G8b'] += 1


# The small proofs, without the rules.

def leaves(f, p=()):
    if h.literal(f):
        yield p, f
    else:
        yield from leaves(f[1], (*p, 0))
        yield from leaves(f[2], (*p, 1))


def crossing(fs, a, b):
    """Two leaves are joined by a conjunction of the same root."""
    if a[0] != b[0]:
        return False
    f, p, q = fs[a[0]], a[1:], b[1:]
    while p and q and p[0] == q[0]:
        f, p, q = f[1+p[0]], p[1:], q[1:]
    return bool(p and q) and f[0] == '&'


def contexts(forms, most):
    """All multisets of formulas with at most so many leaves."""
    if not forms:
        yield ()
        return
    size = len(list(leaves(forms[0])))
    for k in range(most//size, -1, -1):
        for rest in contexts(forms[1:], most-k*size):
            yield (forms[0],)*k+rest


def meets(fs, a, b):
    return a[1] == b[1] and crossing(fs, a[0], b[0])


def matched(fs, ls):
    """Some links induce a matching."""
    for k in range(1, len(ls)+1):
        for part in combinations(ls, k):
            ends = [d for l in part for d in l]
            if all(sum(meets(fs, a, b) for b in ends) == 1 for a in ends):
                return True
    return False


def tables(fs, n):
    """All ways to use every leaf with n links. If there is a link too many, then the single
    conjunction has two components, and the leaves get two colours."""
    places = [((i, *p), f) for i, g in enumerate(fs) for p, f in leaves(g)]
    knots = sum(map(conjunctions, fs))
    if knots+1 == n:
        coats = [[((a, 0), s) for a, s in places]]
    elif knots == 1 and n == 3:
        coats = [[]]
        for a, s in places:
            deep = any(crossing(fs, a, b) for b, _ in places)
            coats = [d+[((a, t), s) for t in ts] for d in coats
                     for ts in ([(0,), (1,), (0, 1)] if deep else [(0,)])]

        def dense(d):
            low = [a for a, _ in d if any(crossing(fs, a[0], b) for b, _ in places)]
            return {t for _, t in low} == {0, 1} and all(any(meets(fs, a, b) for b in low) for a in low)
        coats = list(filter(dense, coats))
    else:
        return
    for d in coats:
        pos, neg = ([a for a, s in d if (s > 0) == side] for side in (True, False))
        if max(len(pos), len(neg)) <= n:
            for ls in combinations_with_replacement(list(product(pos, neg)), n):
                if {a for a, _ in ls} == set(pos) and {b for _, b in ls} == set(neg):
                    if not matched(fs, ls):
                        yield ls


def alike(fs, l, k):
    """The same table up to the order of the links and of equal roots."""
    n = len(l)
    for q in permutations(range(len(fs))):
        if any(fs[i] != fs[j] for i, j in enumerate(q)):
            continue
        new = [[((q[a[0]], *a[1:]), t) for a, t in r] for r in l]
        for r in permutations(range(n)):
            ends = [(i, s) for i in range(n) for s in (0, 1)]
            if all(new[i][s][0] == k[r[i]][s][0] for i, s in ends) and all(
                    meets(fs, new[i][s], new[j][t]) == meets(fs, k[r[i]][s], k[r[j]][t])
                    for (i, s), (j, t) in product(ends, ends)):
                return True
    return False


def small(stats):
    forms = [-1, 1]
    for _ in range(2):
        forms = [(o, a, b) for o in '&|' for a in forms for b in forms]+[-1, 1]
    for n in (1, 2, 3):
        few = [f for f in forms if len(list(leaves(f))) <= 2*n]
        for fs in contexts(few, 2*n):
            stats['contexts', n] += 1
            found = []
            for t in tables(fs, n):
                stats['tables', n] += 1
                if not any(alike(fs, t, k) for k in found):
                    found.append(t)
            stats['small proofs', n] += len(found)
    assert [stats['small proofs', n] for n in (1, 2, 3)] == [3, 62, 1858]
    stats['small proofs from the rules'] = len(c.proofs(3, 2))
    assert stats['small proofs from the rules'] == 1923


def orders(g):
    """The ends of all sequences of repairs."""
    todo = j8.bad(g)
    if not todo:
        return [g]
    return distinct([k for z in todo
                     for k in orders(j8.annals(h.number(hub(j8.invert(g, z)))))])


def repairs(stats):
    rng = random.Random(SEED)
    fail = []
    for kind in ('port', 'context'):
        fail += [g for (x, y), _ in zip(j8.pairs(rng, kind), range(80)) for g in (x, y) if j8.bad(g)]
    stats['proofs with one failing root'] = len(fail)
    for g, k in zip(fail[::2], fail[1::2]):
        # Beside each other, and joined by a conjunction at two roots that pass or fail.
        n = len(g.seq)
        for t in (c.route(disjoint(g, k), g.seq+k.seq, [(i,) for i in range(n+len(k.seq))]),
                  c.tensor(g, rng.randrange(n), k, rng.randrange(len(k.seq)))):
            if len(j8.bad(t)) > 1:
                stats['proofs with several failing roots'] += 1
                stats['the ends of the repairs differ'] += len(orders(h.number(t))) > 1
    # Two copies of the ten-token proof beside each other, as in `repairs_diverge`, and joined
    # at one root.
    g = j8.figure()
    k = len(g.seq)
    two = c.route(disjoint(g, g), g.seq+g.seq, [(i,) for i in range(2*k)])
    assert len(j8.bad(two)) == 2
    stats['two copies of the ten-token proof, ends of the repairs'] = len(orders(two))
    x, y = h.number(two), identity(dual(two.seq[0]))
    out = [j8.hughes(j8.turn(x, 0), y, rng) for _ in range(4)]
    for z in out:
        stats['Hughes, one failing root away from the cut',
              'beyond the bound' if z is None else 'fails the test' if j8.bad(z) else 'passes'] += 1


def mckinley(stats):
    x, y, printed = i8.example_15()
    old = c.earlier(x, 0, y, 0)
    assert [*map(c.links, old)] == [6] and not isomorphic(old[0], printed)
    ends = i8.strategy(x, y, limit=FORMS)
    assert len(ends) == 1 and isomorphic(ends[0], old[0])
    stats['Example 15', 'one result of G8b, also of the strategy'] += 1
    a, b, p, q, r, s = i8.examples_g8b()
    for name, (x, y), size in (('A', (a, b), [1]), ('B', (p, q), [2]), ('C', (r, s), [4])):
        old = c.earlier(x, 0, y, 0)
        assert sorted(map(c.links, old)) == size
        for early_ in (True, False):
            new = h.results(h.encode(x, 0, y, 0), early=early_, limit=SAMPLE)
            for g in new or ():
                stats['Example', name, 'early' if early_ else 'late', c.links(g), 'links',
                      'in G8b' if c.among(g, old) else 'not in G8b'] += 1
            if new is None:
                stats['Example', name, 'beyond the bound'] += 1
    x, y = i8.NAMED['smaller']
    old = c.earlier(x, 0, y, 0)
    forms = m.all_forms(m.start(x, 0, y, 0), lambda s: None, FORMS)
    assert [*map(c.links, old)] == [7, 7] and sum(c.among(g, old) for g in distinct(forms)) == 1
    assert c.same(early(x, 0, y, 0, SAMPLE), old)
    stats['Smaller', 'one of two results of G8b by copies of any subnet'] += 1


JOBS = [(sample,), (small,), (single,), (time, 0), (time, 1), (named,), (repairs,), (mckinley,)]


def job(k):
    f, *args = JOBS[k]
    stats = Counter()
    f(stats, *args)
    return f.__name__, stats


def suite(workers=4):
    if not __debug__:
        raise RuntimeError('Run without -O so the checks are enabled')
    out = Counter()
    with ProcessPoolExecutor(workers) as run:
        for name, stats in run.map(job, range(len(JOBS))):
            for k, v in stats.items():
                out[(name, *k) if isinstance(k, tuple) else (name, k)] += v
    return out


if __name__ == '__main__':
    print('Seed', SEED)
    print('Bounds', dict(atoms=ATOMS, depth=DEPTH, input_links=INPUT, cut_links=CUT,
                         state_links=STATE, timed_links=TIMED, timed_inputs=PAIR, sample_links=SAMPLE, wide_links=WIDE,
                         pool=GROW, cuts=TRIES, mckinley_states=FORMS))
    for k, v in sorted(suite().items(), key=str):
        print(', '.join(map(str, k)), v)
    print('Not explored: the counts above that are beyond a bound, contracted cut formulas outside')
    print('the sample, more than two atoms, and the order of choices inside one result of G8b.')
