"""Regression tests for G8h. The full samples run in check_g8h."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path
import unittest

if __package__:
    from . import check_g8h as c, export_g8h, hughes_cut as h
    from .atomic_cut import cut
    from .check_g8a import double, paired, validate
    from .check_g8b import identity
    from .compound_cut import dual, hub, route
    from .unit_cut import isomorphic
else:
    import check_g8h as c
    import export_g8h
    import hughes_cut as h
    from atomic_cut import cut
    from check_g8a import double, paired, validate
    from check_g8b import identity
    from compound_cut import dual, hub, route
    from unit_cut import isomorphic


def mirror(f):
    return -f if h.literal(f) else (f[0], mirror(f[1]), mirror(f[2]))


class HughesTests(unittest.TestCase):
    def setUp(self):
        self.stats = Counter()

    def test_worked_example(self):
        """The coupling f of page 54, with g, h, g[h/y], g[h] and h[g]."""
        c.figure(self.stats)

    def test_named_examples(self):
        for name, args, want in c.examples():
            out = [*c.strategies(h.encode(*args), self.stats), c.earlier(*args)]
            self.assertEqual(tuple(sorted(map(c.links, gs)) for gs in out), want, name)

    def test_leaves_used_once(self):
        """Among the Mix-free examples only `twice` uses a leaf of the cut twice."""
        for name, (x, a, y, b), _ in c.examples():
            if name in c.MIXES:
                self.assertEqual(c.once(x, a) and c.once(y, b), name != 'twice', name)

    def test_hub(self):
        """The paper's example with garbage, and a proof that is its own hub."""
        g = paired([1, ('&', -1, 2), 3, -3], [(0,), (1, 0), (2,), (3,)])
        self.assertEqual(len(h.failing(g)), 1)
        self.assertEqual(c.links(hub(g)), 1)
        self.assertIsNone(validate(hub(g)))
        self.assertFalse(h.lax(paired([1, ('&', -1, 2)], [(0,), (1, 0)])))
        x = double(1)
        self.assertEqual(hub(x), x)

    def test_projection_creates_garbage(self):
        """p, -p & q, r, -r & -q projects to a coupling that is only lax."""
        g = paired([1, ('&', -1, 2), 3, ('&', -3, -2)],
                   [(0,), (1, 0), (1, 1), (3, 1), (2,), (3, 0)], [(1, 2), (5, 3)])
        self.assertIsNone(validate(g))
        f = h.coupling(h.project(g, 3, 0))
        self.assertEqual((c.links(f), c.links(hub(f))), (2, 1))

    def test_encoding(self):
        used, unused = paired([1, -1], [(0,), (1,)]), paired([1, 2, -2], [(1,), (2,)])
        back = paired([-1, 1], [(1,), (0,)])
        self.assertFalse(h.failing(h.encode(used, 0, back, 0).graph))
        s = h.encode(unused, 0, back, 0)
        self.assertEqual({frozenset(g) for g in h.failing(s.graph)},
                         {frozenset({(1, 0), (1, 1)})})
        self.assertTrue(h.lax(s.graph))

    def test_measure_and_twist(self):
        """Both orders of a compound cut, also when it is not the last root."""
        f = ('&', ('|', 1, 2), -3)
        for g in (f, dual(f)):
            x, y = identity(g), identity(dual(g))
            s = h.encode(x, 0, y, 0)
            z = len(s.graph.seq)-1
            first = s.graph._replace(
                seq=s.graph.seq[z:] + s.graph.seq[:z],
                site={u: ((p[0]+1) % (z+1), *p[1:]) for u, p in s.graph.site.items()})
            for t in (s, h.State(first, (0,))):
                self.assertEqual(h.rank(t.graph.seq[t.cuts[0]]), 5)
                for _, _, u in h.reductions(t):
                    self.assertEqual(h.measure(u), h.measure(t)-1)
                    self.assertEqual(len(u.cuts), 2)
                    self.assertTrue(h.lax(h.coupling(u.graph)))
                    for k in u.cuts:
                        a = u.graph.seq[k]
                        self.assertEqual(a, ('&', a[1], dual(a[1])))
        # An outermost disjunction does not count, one below a conjunction does.
        self.assertEqual([h.rank(g) for g in (1, ('|', 1, 2), ('&', ('|', 1, 2), 3))], [0, 0, 2])

    def test_insertion_orders(self):
        x, y = paired([1, -1, 2, -2], [(0,), (1,), (0,), (1,), (2,), (3,)]), double(-1)
        s = h.encode(x, 0, y, 1)
        for side in (0, 1):
            out = h.literal_cut(s.graph, s.cuts[0], side)
            for order in (sorted, lambda ys: ys[::-1]):
                self.assertTrue(isomorphic(
                    out, h.literal_cut(s.graph, s.cuts[0], side, order)))

    def test_separated_variant(self):
        x, y = double(1), double(-1)
        out = [h.separated(x, 1, y, 1, side) for side in (0, 1)]
        self.assertFalse(isomorphic(*out))
        for side in (0, 1):
            self.assertTrue(isomorphic(out[side], cut(x, 1, y, 1, copy=1-side)))

    def test_agreement_on_a_sample(self):
        """Part of the exhaustive comparison, with every case of the theorem."""
        c.pairs(self.stats, 0, 60)
        for k in ('pairs with both ports used', 'pairs with one port used',
                  'pairs with no port used', 'pairs without a spare part',
                  'pairs with equal orientations of G8a', 'crossed agreements'):
            self.assertGreater(self.stats[k], 0, k)

    def test_checks_reject_bad_couplings(self):
        good = double(1)
        h.coupling(good)
        for bad in (
                good._replace(edges=good.edges | {frozenset((0, 1))}),       # inside a couple
                good._replace(edges=frozenset({frozenset((0, 3))})),         # not over an edge
                good._replace(site={**good.site, 0: (0, 0)}),                # literals not dual
                paired([('&', 1, -1)], [(0, 0), (0, 1)], [(0, 1)]),
                paired([('&', 1, 1), ('&', -1, -1)],                         # an induced matching
                       [(0, 0), (1, 0), (0, 1), (1, 1)], [(0, 2), (1, 3)])):
            with self.assertRaises(AssertionError):
                h.coupling(bad)

    def test_mixfree_proofs(self):
        """The list has every proof once, up to isomorphism and the order of the roots. It is
        closed under an exchange of p and -p. It has the proofs in which two copies of a
        conjunction use different disjuncts."""
        found = {}
        for g in c.proofs(3, 2):
            found.setdefault(g.seq, []).append(g)
        self.assertEqual(Counter(c.links(g) for gs in found.values() for g in gs),
                         {1: 3, 2: 62, 3: 1858})
        for seq, gs in found.items():
            minus = [mirror(f) for f in seq]
            order = sorted(range(len(seq)), key=lambda i: repr(minus[i]))
            other = tuple(minus[i] for i in order)
            for g in gs:
                x = route(g, other, [(order.index(i),) for i in range(len(seq))])
                for y, ys in ((g, gs), (x, found[other])):
                    same = [z for _, z in c.exchanges(y)]
                    self.assertEqual(sum(c.among(z, same) for z in ys), 1)
        f = ('&', ('|', 1, 1), -1)
        self.assertTrue(any(
            sorted(Counter(g.site[u] for u in g.fibre(0)).values()) == [1, 1, 2]
            for g in found[f, -1, 1]))

    def test_lean_sample(self):
        """The Lean file is the current output of the export."""
        path = Path(__file__).resolve().parents[2] / 'Logics/Classical/Propositional/ProofsWithoutSyntax'/'LKStarHughesSample.lean'
        self.assertEqual(path.read_text(encoding='utf-8'), export_g8h.text())

    def test_trace(self):
        for name in ('identity', 'mix-pair'):
            out = StringIO()
            with redirect_stdout(out):
                c.trace(name)
            self.assertIn('garbage collected last', out.getvalue())


if __name__ == '__main__':
    unittest.main()
