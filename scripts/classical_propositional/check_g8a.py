"""Independent bounded Annals checks for both orientations of atomic cut."""
import random
from collections import Counter
from itertools import combinations, product

if __package__:
    from .atomic_cut import Proof, cut
    from .g6_image import recognize_mix
else:
    from atomic_cut import Proof, cut
    from g6_image import recognize_mix


def target(seq):
    labels, edges = {}, set()

    def visit(f, path):
        if isinstance(f, int):
            assert f != 0
            labels[path] = f
            return [path]
        op, l, r = f
        a, b = visit(l, path+(0,)), visit(r, path+(1,))
        if op == '&':
            edges.update(frozenset(e) for e in product(a, b))
        else:
            assert op == '|'
        return a+b

    for i, f in enumerate(seq):
        visit(f, (i,))
    return labels, edges


def validate(p):
    """Return the first forbidden union of pairs, or None if Annals."""
    labels, edges = target(p.seq)
    assert p.site and p.mate.keys() == p.site.keys()
    nb = {u: set() for u in p.site}
    for e in p.edges:
        u, v = e
        assert frozenset((p.site[u], p.site[v])) in edges
        nb[u].add(v)
        nb[v].add(u)
    pairs = []
    visited = set()
    for x, path in p.site.items():
        y = p.mate[x]
        assert p.mate[y] == x and labels[path] == -labels[p.site[y]]
        assert x != y and y not in nb[x]
        if x not in visited:
            pairs.append({x, y})
            visited.update((x, y))
        for z in labels:
            if frozenset((path, z)) in edges:
                assert any(frozenset((p.site[u], z)) not in edges for u in nb[x])
    for xs in combinations([x for x in nb if nb[x]], 4):
        assert sorted(len(nb[x].intersection(xs)) for x in xs) != [1, 1, 2, 2]
    for k in range(1, len(pairs)+1):
        for group in combinations(pairs, k):
            u = set.union(*group)
            if all(len(nb[x] & u) == 1 for x in u):
                return u
    return None


def recognize(p):
    assert validate(p) is None
    ids = {u: i for i, u in enumerate(p.site)}
    return recognize_mix(p.seq, list(p.site.values()),
                         [(ids[u], ids[v]) for u, v in p.edges])


def paired(seq, sites, edges=()):
    return Proof(tuple(seq), dict(enumerate(sites)), {i: i ^ 1 for i in range(len(sites))},
                 frozenset(frozenset(e) for e in edges))


def fixtures(p):
    # The cut root need not be first. The returned pair includes its index.
    yield paired([p, -p], [(0,), (1,)]), 0
    yield paired([2, p, -2], [(0,), (2,)]), 1
    yield paired([p, ('|', 3, -p)], [(0,), (1, 1)]), 0
    yield paired([p, ('&', -p, 2), -2],
                 [(0,), (1, 0), (1, 1), (2,)], [(1, 2)]), 0
    yield paired([p, ('&', -p, -p), 2, -2],
                 [(0,), (1, 0), (0,), (1, 1), (2,), (3,)], [(1, 3)]), 0
    for n in (1, 2, 3):
        yield paired([-p, p], [(1,), (0,)] * n), 1
        yield paired([p] + [-p]*n, [w for i in range(n) for w in ((0,), (i+1,))]), 0
    # A genuine Annals proof outside JoinOK. One isolated dual is the cut.
    yield paired([p, ('&', -p, ('&', 2, 3)), -2, -3],
                 [(0,), (1, 0)]*2 + [(2,), (1, 1, 0)]*2 + [(3,), (1, 1, 1)],
                 [(1, 5), (3, 7), (1, 9), (3, 9), (5, 9), (7, 9)]), 0


def double(p):
    return paired([('&', -p, -p), p], [(1,), (0, 0), (1,), (0, 1)], [(1, 3)])


def contraction():
    x, y = double(1), double(-1)
    for s in (0, 1):
        z = cut(x, 1, y, 1, copy=s)
        r = recognize(z)
        assert (r.vertices, r.joins, r.lkstar_mixes) == (8, 3, 0)
        assert [sum(all(z.site[v][0] == i for v in e) for e in z.edges)
                for i in range(2)] == ([4, 2] if s else [2, 4])
    z = cut(x, 1, y, 1, symmetric=True)
    assert validate(z) == set(z.site)


def grid():
    rng = random.Random(802)
    stats = Counter()
    for (x, a), (y, b) in product(fixtures(1), fixtures(-1)):
        if len(x.site) > 6 and len(y.site) > 6:
            continue
        rx, ry = recognize(x), recognize(y)
        for s in (0, 1):
            m, n = len(x.fibre(a)), len(y.fibre(b))
            if s == 0:
                m, n = n, m
            l, r = (rx, ry) if s == 1 else (ry, rx)
            z = cut(x, a, y, b, copy=s)
            t = recognize(z)
            stats['cuts'] += 1
            stats['max_pairs'] = max(stats['max_pairs'], len(z.site)//2)
            stats['outside_G6'] += not (l.image.join_ok and r.image.join_ok)
            assert z.seq == tuple(f for proof, root in ((x, a), (y, b))
                                  for i, f in enumerate(proof.seq) if i != root)
            for (side, u, _), path in z.site.items():
                old, idx = ((x, a), (y, b))[side]
                source = old.site[u]
                assert path[1:] == source[1:] and source[0] != idx
                roots = [(k, i) for k, (p, j) in enumerate(((x, a), (y, b)))
                         for i in range(len(p.seq)) if i != j]
                assert roots[path[0]] == (side, source[0])
            if m*n:
                assert t.vertices+2*m == l.vertices + m*r.vertices
                if l.image.join_ok and r.image.join_ok:
                    assert t.joins == l.joins + m*r.joins and t.image.join_ok
                if l.image.lkstar and r.image.lkstar:
                    assert t.lkstar_mixes == l.lkstar_mixes + m*r.lkstar_mixes
                if m > 1 and n > 1:
                    stats['both_contracted'] += 1
            else:
                stats['erased'] += 1
                stats['both_unused'] += not (m or n)
                retained = r if m else l
                assert (t.vertices, t.joins, t.image.join_ok) == (
                    retained.vertices, retained.joins, retained.image.join_ok)
            if l.weak_and_full_mixfree and r.weak_and_full_mixfree:
                assert t.weak_and_full_mixfree
            if len(x.seq) == 2 and a == 0 and x.seq[1] == -1:
                assert z.rename({u: u[1] if u[0] else u[2] for u in z.site}) == y._replace(
                    seq=z.seq, site={u: (0 if v[0] == b else 1+v[0]-int(v[0] > b), *v[1:])
                                     for u, v in y.site.items()})
            if len(y.seq) == 2 and b == 0 and y.seq[1] == 1:
                assert z.rename({u: u[1] if not u[0] else u[2] for u in z.site}) == x._replace(
                    seq=z.seq, site={u: (len(z.seq)-1 if v[0] == a else v[0]-int(v[0] > a),
                                        *v[1:]) for u, v in x.site.items()})
            f, g = (dict(zip(p.site, rng.sample(list(p.site), len(p.site)))) for p in (x, y))
            h = {(k, u, i): (k, (f, g)[k][u], (g, f)[k].get(i)) for k, u, i in z.site}
            assert z.rename(h) == cut(x.rename(f), a, y.rename(g), b, copy=s)
    return stats


if __name__ == '__main__':
    contraction()
    print('Double contraction and symmetric negative control passed.')
    print('Seed 802', dict(grid()), 'mismatches 0')
