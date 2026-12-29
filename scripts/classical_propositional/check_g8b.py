"""Reproducible bounded tests of compound cuts. Run without -O."""
from collections import Counter
from itertools import product
import random

if __package__:
    from .check_g8a import paired, recognize
    from .compound_cut import dual, eliminate, disjoint, route
    from .check_g8b_pilot import lost_coverage, lost_mixfree, linked_witnesses
else:
    from check_g8a import paired, recognize
    from compound_cut import dual, eliminate, disjoint, route
    from check_g8b_pilot import lost_coverage, lost_mixfree, linked_witnesses


def fan(f):
    """One couple per leaf, the dual ends all on separate literal roots."""
    if isinstance(f, int):
        return paired([f, -f], [(0,), (1,)])
    l, r = fan(f[1]), fan(f[2])
    p = disjoint(l, r)
    g = route(p, (f,) + l.seq[1:] + r.seq[1:],
              [(0, 0)] + [(k,) for k in range(1, len(l.seq))] +
              [(0, 1)] + [(k+len(l.seq)-1,) for k in range(1, len(r.seq))])
    if f[0] == '&':
        return g._replace(edges=g.edges | frozenset(frozenset(((0, u), (1, v)))
            for u, v in product(l.fibre(0), r.fibre(0))))
    return g


def identity(f):
    l, r = fan(f), fan(dual(f))
    def positions(p):
        return {tuple(s[1:]): u for u, s in p.site.items() if s[0] == 0}
    a, b = positions(l), positions(r)
    assert a.keys() == b.keys()
    tags = {b[path]: l.mate[u] for path, u in a.items()}
    return l._replace(seq=(f, dual(f)),
                      site={v: (k, *path) for path, u in a.items()
                            for k, v in [(0, u), (1, l.mate[u])]},
                      edges=l.edges | frozenset(frozenset(tags[v] for v in e) for e in r.edges))


def copies(p, m):
    out = p
    for _ in range(m-1):
        out = route(disjoint(out, p), p.seq, [(i,) for i in range(len(p.seq))]*2)
    return out


def empty(f):
    return paired([f, 3, -3], [(1,), (2,)])


def controls():
    p, q, a = 1, 2, 3
    f = ('&', p, q)
    yield fan(f), paired([dual(f), p], [(0, 0), (1,)]), lost_coverage()
    yield fan(f), paired([dual(f), q], [(0, 1), (1,)]), lost_coverage()
    yield (paired([('&', p, -p), -p, p, a, -a],
                  [(0, 0), (1,), (0, 1), (2,), (3,), (4,)], [(0, 2)]),
           paired([('|', -p, p)], [(0, 0), (0, 1)]), lost_mixfree())
    yield (paired([f, ('&', -p, -p), -q, -q],
                  [(0, 0), (1, 0), (0, 1), (2,), (0, 0), (1, 1), (0, 1), (3,)],
                  [(0, 2), (4, 6), (1, 5)]), fan(dual(f)), linked_witnesses())
    # The default loses a root used by a context tensor. Cleanup must
    # remove its opposite input and the mate of that input as well.
    yield (paired([f, -p, ('&', -q, a), -a],
                  [(0, 0), (1,), (0, 1), (2, 0), (2, 1), (3,)], [(0, 2), (3, 4)]),
           paired([dual(f), p], [(0, 0), (1,)]), None)


def cases():
    yield from controls()
    for f in [('&', 1, 2), ('&', 1, 1), ('&', ('|', 1, -2), 1),
              ('&', 2, ('&', 1, -1)), ('|', ('&', -1, 1), 2),
              ('&', ('|', ('&', 1, 1), -1), 2)]:
        yield identity(f), identity(dual(f)), None
        for m, n in [(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (1, 2), (2, 2), (3, 1)]:
            if m*n > 2 and f not in [('&', 1, 2), ('&', 1, 1)]:
                continue
            x = copies(fan(f), m) if m else empty(f)
            y = copies(fan(dual(f)), n) if n else empty(dual(f))
            yield x, y, None


def binary(g):
    """Every root is hit and every disjunction is binary in each witness."""
    def visit(f, vertices, depth):
        if not vertices:
            return False
        if isinstance(f, int):
            return True
        def children(group):
            return all(visit(f[1+i], {v for v in group if g.site[v][depth] == i},
                             depth+1) for i in (0, 1))
        if f[0] == '|':
            return children(vertices)
        # At a tensor use connected components *within* this subtree.
        unseen = vertices.copy()
        while unseen:
            group = {unseen.pop()}
            frontier = set(group)
            while frontier:
                u = frontier.pop()
                for edge in g.edges:
                    if u in edge:
                        new = unseen.intersection(edge)
                        group.update(new)
                        frontier.update(new)
                        unseen.difference_update(new)
            if not children(group):
                return False
        return True
    return all(visit(f, set(g.fibre(i)), 1) for i, f in enumerate(g.seq))


def port_last(g):
    """Move the cut to the end without changing the residual order."""
    return route(g, g.seq[1:] + g.seq[:1],
                 [((i-1) % len(g.seq),) for i in range(len(g.seq))])


def same_over_target(x, y):
    """Search for an exact vertex bijection, including repeated sites."""
    if x.seq != y.seq or len(x.site) != len(y.site) or len(x.edges) != len(y.edges):
        return False

    def neighbourhood(g):
        nb = {u: set() for u in g.site}
        for u, v in g.edges:
            nb[u].add(v)
            nb[v].add(u)
        return nb

    a, b = neighbourhood(x), neighbourhood(y)
    possible = {u: [v for v in y.site if x.site[u] == y.site[v]
                    and x.site[x.mate[u]] == y.site[y.mate[v]]
                    and len(a[u]) == len(b[v])] for u in x.site}
    order = sorted(possible, key=lambda u: len(possible[u]))

    def search(mapping):
        if len(mapping) == len(order):
            return x.rename(mapping) == y
        u = next(t for t in order if t not in mapping)
        for v in possible[u]:
            if v in mapping.values() or y.mate[v] in mapping.values():
                continue
            if all((q in a[u]) == (w in b[v]) and
                   (q in a[x.mate[u]]) == (w in b[y.mate[v]])
                   for q, w in mapping.items()):
                if search(mapping | {u: v, x.mate[u]: y.mate[v]}):
                    return True
        return False
    return search({})


def suite():
    stats = Counter()
    rng = random.Random(803)

    def shuffled(g):
        return g.rename(dict(zip(g.site, rng.sample(list(g.site), len(g.site)))))

    def check(g):
        assert recognize(g).image.join_ok
        stats['checked_results'] += 1
        stats['max_pairs'] = max(stats['max_pairs'], len(g.site)//2)

    for l, r, want in cases():
        stats['fixtures'] += 1
        for x, y in [(l, r), (r, l)]:
            a, b = recognize(x), recognize(y)
            assert a.image.join_ok and b.image.join_ok
            for c, rev in product((0, 1), repeat=2):
                z = eliminate(x, 0, y, 0, copy=c, reverse=rev, check=check)
                zz = eliminate(shuffled(x), 0, shuffled(y), 0, copy=c, reverse=rev, check=check)
                assert z.seq == x.seq[1:] + y.seq[1:]
                assert z == zz.rename(dict(zip(zz.site, z.site)))
                last = eliminate(port_last(x), len(x.seq)-1, port_last(y), len(y.seq)-1,
                                 copy=c, reverse=rev, check=check)
                assert same_over_target(z, last), (stats['fixtures'], x.seq, y.seq, c, rev)
                if want is not None:
                    assert recognize(z) == want
                if stats['fixtures'] == 5:
                    assert len(z.site) == 2
                if stats['fixtures'] > 5 and a.image.covers and b.image.covers:
                    assert recognize(z).image.covers
                    assert binary(x) and binary(y)
                if binary(x) and binary(y):
                    assert binary(z) and recognize(z).image.covers
                    stats['binary'] += 1
                    if a.lkstar_mixfree and b.lkstar_mixfree:
                        assert recognize(z).lkstar_mixfree
                        stats['binary_zero'] += 1
                stats['runs'] += 1
    return stats


if __name__ == '__main__':
    print('Seed 803', dict(suite()), 'mismatches 0')
