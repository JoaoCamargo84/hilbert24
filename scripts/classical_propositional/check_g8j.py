"""Bounded checks for G8j. See docs/classical/propositional/hughes-and-mckinley.md. Run without -O.

  passes, repair   the test of G6 at one root, and the repair of a failing root
  total            repair both inputs, then G8b
  shallow          G8b over contexts that only list the vertices over each root
  hughes           one run of Hughes's procedure in a random order

Random inputs are identities and fans of random formulas. `coarsen` applies
random skew fibrations to one root (medial, contraction, associativity and
exchange), so many of these inputs lie outside the image of G6.
"""
from collections import Counter
from itertools import permutations, product
import random

if __package__:
    from . import check_g8c as c8, compound_cut as g8b
    from .atomic_cut import Proof, cut
    from .check_g8a import fixtures, paired, recognize, target
    from .check_g8b import binary, cases, copies, fan, identity
    from .check_g8b_pilot import lost_coverage
    from .compound_cut import cells, dual, eliminate, hub, open_root, restrict, route
    from .g6_image import recognize_mix
    from .hughes_cut import (conjoin, coupling, encode, failing, literal, literal_cut, number,
                             project, reductions, separated)
    from .unit_cut import distinct, isomorphic
else:
    import check_g8c as c8
    import compound_cut as g8b
    from atomic_cut import Proof, cut
    from check_g8a import fixtures, paired, recognize, target
    from check_g8b import binary, cases, copies, fan, identity
    from check_g8b_pilot import lost_coverage
    from compound_cut import cells, dual, eliminate, hub, open_root, restrict, route
    from g6_image import recognize_mix
    from hughes_cut import (conjoin, coupling, encode, failing, literal, literal_cut, number,
                            project, reductions, separated)
    from unit_cut import distinct, isomorphic


SEED = 810
DEPTH = 3       # depth of the random cut formulas
PAIRS = 6       # links of one random input
COPIES = 2      # copies of an input before the cut
SAMPLES = 220   # random pairs of each kind
LIMIT = 40      # links of one state of Hughes's procedure
WIDE = 400      # further runs when the four choices do not suffice
CHOICES = list(product((0, 1), (False, True)))


def annals(g):
    """All conditions on an Annals proof, for any number of links."""
    assert g.site
    coupling(g)
    assert not failing(g)
    return g


def info(g):
    ids = {u: i for i, u in enumerate(g.site)}
    return recognize_mix(g.seq, list(g.site.values()), [tuple(ids[u] for u in e) for e in g.edges])


def passes(g, z):
    """The test of G6 at the root z alone."""
    ids = {u: i for i, u in enumerate(g.fibre(z))}
    return not ids or recognize_mix(
        (g.seq[z],), [(0, *g.site[u][1:]) for u in ids],
        [tuple(ids[u] for u in e) for e in g.edges if e <= ids.keys()]).image.join_ok


def bad(g):
    return [z for z in range(len(g.seq)) if not passes(g, z)]


# The total relation.

def close(g, z):
    """Inverse of open_root."""
    seq = g.seq[:z] + (('|', g.seq[z], g.seq[z+1]),) + g.seq[z+2:]
    return g._replace(seq=seq, site={
        u: (z, r-z, *s) if r in (z, z+1) else (r-int(r > z), *s) for u, (r, *s) in g.site.items()})


def invert(g, z):
    """Rebuild the formula at z by projections and conjunctions."""
    f = g.seq[z]
    if literal(f):
        return g
    if f[0] == '|':
        return close(invert(invert(open_root(g, z), z), z+1), z)
    return conjoin(invert(project(g, z, 0), z), invert(project(g, z, 1), z), z)


def repair(g, rng, stats):
    """Rebuild failing roots in a random order until none is left."""
    while todo := bad(g):
        z = rng.choice(todo)
        h = annals(number(hub(invert(g, z))))
        assert set(bad(h)) < set(todo) and z not in bad(h)
        stats['repairs'] += 1
        stats['max_repaired_links'] = max(stats['max_repaired_links'], len(h.site)//2)
        g = h
    return g


# Contexts that are not inspected.

def cotree(g, vs):
    """The formula of the graph on vs, and the leaf of every vertex."""
    labels = target(g.seq)[0]
    vs = sorted(vs, key=repr)
    if len(vs) == 1:
        return labels[g.site[vs[0]]], {vs[0]: ()}
    for op, sign in (('|', True), ('&', False)):
        part, new = set(), {vs[0]}
        while new:
            part |= new
            new = {v for u in new for v in vs if v != u and v not in part
                   and (frozenset((u, v)) in g.edges) == sign}
        if len(part) < len(vs):
            (f, a), (h, b) = cotree(g, part), cotree(g, set(vs) - part)
            return (op, f, h), {u: (0, *s) for u, s in a.items()} | {u: (1, *s) for u, s in b.items()}
    raise AssertionError('not a cograph')


def linearize(g, port):
    """List every other root that is hit. Return the map of the new leaves."""
    seq, site, back = list(g.seq), dict(g.site), {}
    for z in range(len(g.seq)):
        if z != port and g.fibre(z):
            seq[z], leaves = cotree(g, g.fibre(z))
            for u, s in leaves.items():
                site[u] = (z, *s)
                back[z, *s] = g.site[u]
    return annals(g._replace(seq=tuple(seq), site=site)), back


def shallow(x, y, copy, reverse):
    """Cut at the roots 0 of both inputs, without inspecting the contexts."""
    (l, p), (r, q) = linearize(x, 0), linearize(y, 0)
    g = eliminate(l, 0, r, 0, copy=copy, reverse=reverse)
    m = len(x.seq) - 1

    def push(s):
        z, back, shift = (s[0]+1, p, -1) if s[0] < m else (s[0]-m+1, q, m-1)
        t = back[z, *s[1:]]
        return (t[0]+shift, *t[1:])
    return annals(g._replace(seq=x.seq[1:] + y.seq[1:],
                             site={u: push(s) for u, s in g.site.items()}))


def loose_split(rng):
    """compound_cut.split, with every Mix part that meets neither conjunct on a random
    side. `split` always puts these parts on the right. G8b allows both."""
    def split(p, z):
        q = open_root(p, z)
        n = len(q.seq)
        parts = [{i} for i in range(n)]
        for u, s in q.site.items():
            a, b = (next(c for c in parts if i in c) for i in (s[0], q.site[q.mate[u]][0]))
            if a is not b:
                parts.remove(b)
                a |= b
        l, r = (next(c for c in parts if i in c) for i in (z, z+1))
        if l is r:
            return None
        left = set(l)
        for c in parts:
            if c is not l and c is not r and rng.random() < .5:
                left |= c

        def half(t, roots):
            tail = [i for i in range(n) if i in roots and i != t]
            rows = [t] + tail
            g = restrict(q, {u for u, s in q.site.items() if s[0] in roots})
            return (route(g, [q.seq[i] for i in rows],
                          [(rows.index(i),) if i in roots else () for i in range(n)]),
                    [i-int(i > z) for i in tail])
        return half(z, left), half(z+1, set(range(n)) - left)
    return split


def contained(gs, run, rng, stats, name):
    """Find every graph of gs among results of run, first with the usual splits."""
    todo = [g for g in gs if not any(isomorphic(g, h) for h in (run(*c) for c in CHOICES))]
    old, g8b.split = g8b.split, loose_split(rng)
    try:
        for _ in range(WIDE):
            if not todo:
                return
            stats[name, 'runs with loose splits'] += 1
            h = annals(run(*rng.choice(CHOICES)))
            assert not bad(h)
            todo = [g for g in todo if not isomorphic(g, h)]
    finally:
        g8b.split = old
    assert not todo, name


def hughes(x, y, rng):
    """One maximal run, with garbage collected before every step. None beyond LIMIT."""
    s = encode(x, 0, y, 0)
    while s.cuts:
        s = s._replace(graph=hub(s.graph))
        if len(s.graph.site) > 2*LIMIT:
            return None
        s = rng.choice([t for _, _, t in reductions(s)])
    if len(s.graph.site) > 8*LIMIT:
        return None
    return annals(hub(s.graph))


# Random inputs.

def coarsen(f, rng, steps):
    """A random skew fibration from f. Return its target and the map of leaves."""
    def mark(f, path):
        return ('leaf', f, (path,)) if literal(f) else (
            f[0], mark(f[1], path+(0,)), mark(f[2], path+(1,)))

    def merge(a, b):
        if a[0] != b[0] or a[0] == 'leaf' and a[1] != b[1]:
            return None
        if a[0] == 'leaf':
            return ('leaf', a[1], a[2]+b[2])
        l, r = merge(a[1], b[1]), merge(a[2], b[2])
        return l and r and (a[0], l, r)

    def moves(t):
        if t[0] == 'leaf':
            return
        op, a, b = t
        yield op, b, a
        if a[0] == op:
            yield op, a[1], (op, a[2], b)
        if b[0] == op:
            yield op, (op, a, b[1]), b[2]
        if op == '|':
            if m := merge(a, b):
                yield m
            if a[0] == b[0] == '&':
                yield '&', ('|', a[1], b[1]), ('|', a[2], b[2])
        for new in moves(a):
            yield op, new, b
        for new in moves(b):
            yield op, a, new

    def size(t):
        """The number of conjunctions."""
        return 0 if t[0] == 'leaf' else (t[0] == '&') + size(t[1]) + size(t[2])

    t = mark(f, ())
    for _ in range(steps):
        new = list(moves(t))
        # Medial and most contractions lose conjunctions. Prefer them half of the time.
        small = [u for u in new if size(u) < size(t)]
        if not new:
            break
        t = rng.choice(small if small and rng.random() < .5 else new)
    back = {}

    def read(t, path):
        if t[0] == 'leaf':
            back.update({p: path for p in t[2]})
            return t[1]
        return t[0], read(t[1], path+(0,)), read(t[2], path+(1,))
    return read(t, ()), back


def move(g, z, rng, steps):
    f, back = coarsen(g.seq[z], rng, steps)
    return annals(g._replace(seq=g.seq[:z] + (f,) + g.seq[z+1:], site={
        u: (z, *back[s[1:]]) if s[0] == z else s for u, s in g.site.items()}))


def formula(rng, depth, links):
    """A random formula with at most the given number of leaves."""
    if depth == 0 or links < 2 or rng.random() < .1:
        return rng.choice((1, -1, 2, -2, 3))
    if depth == DEPTH and rng.random() < .6:
        # Medial and associativity take this formula out of the image.
        a, b, c = (formula(rng, 0, 1) for _ in range(3))
        d, e = (a, b) if rng.random() < .7 else (formula(rng, 0, 1), b)
        return '&', ('|', ('&', a, b), ('&', d, e)), c
    if rng.random() < .4:
        a = formula(rng, depth-1, links//2)
        return '|', a, a
    a = formula(rng, depth-1, links//2)
    return rng.choice('&&|'), a, formula(rng, depth-1, links//2)


def pairs(rng, kind):
    """Pairs that are cut at the roots 0. The kind says which root is changed."""
    while True:
        f = formula(rng, DEPTH, PAIRS)
        if literal(f):
            continue
        x = identity(f if kind == 'port' else dual(f))
        if kind == 'port':
            x = move(x, 0, rng, rng.randrange(4, 14))
        else:
            x = move(x, 1, rng, rng.randrange(4, 14))
        g = dual(x.seq[0])
        if literal(g):
            continue
        y = rng.choice((fan, identity))(g)
        x, y = (copies(p, rng.randrange(1, COPIES+1)) for p in (x, y))
        if len(x.site) + len(y.site) <= 4*PAIRS:
            yield x, y


# The checks.

def figure():
    """The ten-token proof of G8i. It fails the test at the root 2 only."""
    f = '&', ('|', 2, 2), ('|', ('&', 1, 2), 3)
    return paired([('&', -1, -1), -2, f],
                  [(2, 1, 0, 0), (0, 0), (2, 1, 0, 0), (0, 1), (2, 0, 0), (1,), (2, 0, 1), (1,),
                   (2, 1, 0, 1), (1,)],
                  [(1, 3), (4, 2), (4, 8), (6, 0), (6, 8), (2, 8), (0, 8)])


def turn(g, z):
    """Put the root z first."""
    order = [z] + [i for i in range(len(g.seq)) if i != z]
    return g._replace(seq=tuple(g.seq[i] for i in order), site={
        u: (order.index(s[0]), *s[1:]) for u, s in g.site.items()})


def direct(x, y, stats, name):
    """Run the operations of Calculate although the inputs fail the test."""
    out = {}
    for c, r in CHOICES:
        try:
            g = eliminate(x, 0, y, 0, copy=c, reverse=r)
        except (ValueError, AssertionError):
            stats[name, 'stuck'] += 1
            continue
        try:
            out[c, r] = annals(g)
            stats[name, 'finished'] += 1
        except AssertionError:
            stats[name, 'finished, no Annals proof'] += 1
    return out


def compare(x, y, rng, stats, name):
    """All candidates on one pair with a compound cut formula."""
    seq = x.seq[1:] + y.seq[1:]
    ok = not bad(x) and not bad(y)
    ports = passes(x, 0) and passes(y, 0)
    stats[name, 'pairs'] += 1
    if ok:
        plain = [eliminate(x, 0, y, 0, copy=c, reverse=r) for c, r in CHOICES]
        assert repair(x, rng, stats) is x and repair(y, rng, stats) is y
    else:
        loose = direct(x, y, stats, name)
    a, b = repair(x, rng, stats), repair(y, rng, stats)
    c, r = rng.choice(CHOICES)
    z = annals(eliminate(a, 0, b, 0, copy=c, reverse=r))
    assert z.seq == seq and not bad(z)
    stats[name, 'total'] += 1
    if ports:
        new = [shallow(x, y, c, r) for c, r in CHOICES]
        stats[name, 'shallow'] += 1
        if ok:
            contained(distinct(new), lambda c, r: eliminate(x, 0, y, 0, copy=c, reverse=r),
                      rng, stats, name)
            contained(distinct(plain), lambda c, r: shallow(x, y, c, r), rng, stats, name)
            stats[name, 'shallow agrees'] += 1
        else:
            stats[name, 'shallow result outside G6'] += any(bad(g) for g in new)
            for (c, r), g in zip(CHOICES, new):
                if h := loose.get((c, r)):
                    stats[name, 'direct run', 'shallow' if isomorphic(g, h) else 'other'] += 1
    z = hughes(x, y, rng)
    if z is None:
        stats[name, 'hughes beyond the limit'] += 1
        return
    assert z.seq == seq and (not ok or not bad(z))
    stats[name, 'hughes'] += 1
    stats[name, 'hughes result outside G6'] += bool(bad(z))
    if ok and not any(isomorphic(z, g) for g in plain):
        stats[name, 'hughes not in G8b sample'] += 1
    stats['max_result_links'] = max(stats['max_result_links'], len(z.site)//2)


def named(rng, stats):
    """The two pairs of LKStarOutsidePairs."""
    x = annals(figure())
    assert bad(x) == [2] and len(x.site) == 10
    for z, name in ((0, 'context pair'), (2, 'port pair')):
        l = turn(x, z)
        r = identity(dual(l.seq[0]))
        assert bad(l) == ([2] if z == 0 else [0]) and not bad(r)
        compare(l, r, rng, stats, name)
        compare(r, l, rng, stats, name)


def sampled(rng, stats):
    for kind in ('context', 'port'):
        source = pairs(rng, kind)
        n = Counter()
        while min(n['fail'], n['pass']) < SAMPLES//2:
            x, y = next(source)
            key = 'fail' if bad(x) or bad(y) else 'pass'
            if n[key] == SAMPLES//2:
                stats['skipped'] += 1
                continue
            n[key] += 1
            if rng.random() < .5:
                x, y = y, x
            compare(x, y, rng, stats, f'{kind} {key}')


def literals(rng, stats):
    """The inputs outside G6 in the G8a run."""
    for (x, a), (y, b) in product(fixtures(1), fixtures(-1)):
        if len(x.site) > 6 and len(y.site) > 6:
            continue
        if recognize(x).image.join_ok and recognize(y).image.join_ok:
            continue
        for copy in (0, 1):
            stats['literal cuts'] += 1
            z = annals(cut(x, a, y, b, copy=copy))
            both = [cut(x, a, y, b, copy=c) for c in (0, 1)]
            stats['literal result outside G6'] += bool(bad(z))
            m = len(x.fibre(a)) and len(y.fibre(b))
            if m:
                assert isomorphic(z, separated(x, a, y, b, 1-copy))
                stats['literal separated agrees'] += 1
            s = encode(x, a, y, b)
            h = annals(hub(literal_cut(s.graph, s.cuts[0], 1-copy)))
            stats['literal hughes in G8a'] += any(isomorphic(h, g) for g in both)
            p, q = repair(x, rng, stats), repair(y, rng, stats)
            w = annals(cut(p, a, q, b, copy=copy))
            assert not bad(w)
            # Repair before a literal cut leaves G8a, so the total relation does not do it.
            stats['literal repaired in G8a'] += any(isomorphic(w, g) for g in both)


def unweakened(stats):
    """Binary inputs of G8b, with the exact number of Mix rules."""
    double = paired([('&', -1, -1), 1], [(1,), (0, 0), (1,), (0, 1)], [(1, 3)])
    extra = [(double, identity(('|', 1, 1)), None), (identity(('|', 1, 1)), double, None)]
    for l, r, _ in [*cases(), *extra]:
        for x, y in ((l, r), (r, l)):
            if not (binary(x) and binary(y)):
                continue
            a, b = info(x), info(y)
            if max(len(list(cells(g, 0))) for g in (x, y)) > 1:
                stats['unweakened, contracted'] += 1
            for c, r in CHOICES:
                z = annals(eliminate(x, 0, y, 0, copy=c, reverse=r))
                assert binary(z) and info(z).image.lkstar
                stats['unweakened results'] += 1
                stats['unweakened mix', a.lkstar_mixes + b.lkstar_mixes > 0,
                      info(z).lkstar_mixes > 0] += 1
                if a.lkstar_mixfree and b.lkstar_mixfree:
                    assert info(z).lkstar_mixfree


def examples(stats):
    """G8b, Examples A and B."""
    f = '&', 1, 2
    for x, y, one in (
            (fan(f), paired([dual(f), 1], [(0, 0), (1,)]), True),
            (paired([('&', 1, -1), -1, 1, 3, -3], [(0, 0), (1,), (0, 1), (2,), (3,), (4,)],
                    [(0, 2)]), paired([('|', -1, 1)], [(0, 0), (0, 1)]), False)):
        assert binary(x) and binary(y) != one
        for c, r in CHOICES:
            z = annals(eliminate(x, 0, y, 0, copy=c, reverse=r))
            assert binary(z) != one
            if one:
                assert info(z) == lost_coverage()
            else:
                assert info(x).lkstar_mixes == 1 == info(z).lkstar_mixes
                assert info(y).lkstar_mixfree
            stats['example A' if one else 'example B'] += 1


def trees():
    """Mix-free trees without weakening. Every pair of cuts comes in both orders."""
    two = paired([('&', -1, -1), 1], [(1,), (0, 0), (1,), (0, 1)], [(1, 3)])
    neg = paired([('&', 1, 1), -1], [(1,), (0, 0), (1,), (0, 1)], [(1, 3)])
    yield c8.Tree([two, neg, identity(('|', 1, 1))],
                  {'e': ((0, 1), (1, 1)), 'f': ((0, 0), (2, 0))})
    for f in (('&', 1, 2), ('|', ('&', 1, 1), 2), ('&', ('|', 1, 2), -1)):
        yield c8.Tree([identity(f), identity(f), identity(f)],
                      {'e': ((0, 1), (1, 0)), 'f': ((1, 1), (2, 0))})
        g = '&', dual(f), dual(f)
        yield c8.Tree([identity(('|', f, f)), identity(('|', f, f)), identity(g)],
                      {'e': ((0, 1), (1, 0)), 'f': ((1, 1), (2, 1))})
    yield c8.Tree([fan(('&', 1, 2)), identity(1), two, identity(2)],
                  {'e': ((0, 1), (1, 0)), 'f': ((1, 1), (2, 1)), 'g': ((0, 2), (3, 0))})


def tree_states(stats):
    for t in trees():
        stats['trees'] += 1
        assert all(binary(g) and info(g).lkstar_mixfree for g in t.proofs)
        for order in permutations(t.cuts):
            stats['tree orders'] += 1
            for choice in product(CHOICES, repeat=len(order)):
                blocks, pending = t.initial(), set(order)
                for e, c in zip(order, choice):
                    blocks, _ = t.step(blocks, pending, e, c, Counter())
                    pending.remove(e)
                    for b in blocks:
                        assert binary(b.proof) and info(b.proof).lkstar_mixfree
                        stats['tree states'] += 1
                stats['tree runs'] += 1


def suite():
    if not __debug__:
        raise RuntimeError('Run without -O so the checks are enabled')
    rng, stats = random.Random(SEED), Counter()
    named(rng, stats)
    sampled(rng, stats)
    literals(rng, stats)
    unweakened(stats)
    examples(stats)
    tree_states(stats)
    return stats


if __name__ == '__main__':
    print('Seed', SEED)
    print('Bounds', dict(depth=DEPTH, links=PAIRS, copies=COPIES, samples=SAMPLES, hughes_links=LIMIT,
                         loose_runs=WIDE, choices=len(CHOICES), tree_edges=3))
    for k, v in sorted(suite().items(), key=str):
        print(' '.join(map(str, k)) if isinstance(k, tuple) else k, v)
    print('Not explored: other orders of the smaller cuts inside one G8b result, deeper formulas,')
    print('larger inputs, and residual roots that are not identities or fans before `coarsen`.')
