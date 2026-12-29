"""Graph tests and occurrence-level Mix elimination for G6-MF."""
from itertools import combinations
import unittest

from scripts.classical_propositional import lk_weak as w
from scripts.classical_propositional.g6_image import _components, recognize_mix
from scripts.classical_propositional.check_g6mf import eliminate, recognize_hub


class MixImageTests(unittest.TestCase):
    def test_literal_bound(self):
        r = recognize_mix((1, -1, 2, -2), [(i,) for i in range(4)], [])
        self.assertEqual(r.lkstar_mixes, 1)
        self.assertFalse(r.weak_and_full_mixfree)
        r = recognize_mix((('|', 1, 2), -1), [(0, 0), (1,)], [])
        self.assertTrue(r.weak_and_full_mixfree and r.lkstar_mixfree)

    def test_added_root(self):
        sites = [(i,) for i in range(4)]
        seq = (1, -1, 2, -2, ('&', 3, 4))
        r = recognize_mix(seq, sites, [])
        self.assertEqual((r.vertices, r.joins), (4, 0))
        self.assertIsNone(r.lkstar_mixes)
        self.assertTrue(r.weak_and_full_mixfree)

    def test_component_scan(self):
        # Independent partitions, including empty and isolated preimages.
        # Vertex relabelling lets each left side be an initial segment.
        class Row(list):
            def __getitem__(self, i):
                nonlocal reads
                reads += 1
                return super().__getitem__(i)

        for n in range(6):
            xs = list(range(n))
            pairs = list(combinations(xs, 2))
            for mask in range(1 << len(pairs)):
                adj = [Row([0] * n) for _ in xs]
                groups = [{x} for x in xs]
                for bit, (x, y) in enumerate(pairs):
                    if mask & (1 << bit):
                        adj[x][y] = adj[y][x] = 1
                        a, b = groups[x], groups[y]
                        for z in a | b:
                            groups[z] = a | b
                blocks = set(map(frozenset, groups))
                for cut in range(n + 1):
                    left, right = xs[:cut], xs[cut:]
                    expected = True
                    for block in blocks:
                        a, b = block.intersection(left), block.intersection(right)
                        if not a or not b or any(not adj[x][y] for x in a for y in b):
                            expected = False
                    reads = 0
                    self.assertEqual(_components(left, right, adj), (len(blocks), expected))
                    self.assertLessEqual(reads, n * n + len(left) * len(right))

    def test_five_nodes(self):
        p = ('ax', 'p', 'n', w.lit(1))
        q = ('ax', 'q', 'm', w.lit(2))
        t = ('and', 'x', 'a', ('W', 'a', w.lit(3), p),
             'b', ('W', 'b', w.lit(3), q))
        self.assertEqual(w.nodes(t), 5)
        self.assertEqual(w.count_rule(w.gc(t), 'mix'), 1)
        r = recognize_hub(t)
        self.assertTrue(r.weak_and_full_mixfree)
        self.assertIsNone(r.lkstar_mixes)
        self.assertEqual(r.joins, 0)

    def test_one_unhit_disjunct_many_mixes(self):
        d = ('ax', 'p', 'n', w.lit(1))
        for i in range(2, 6):
            d = ('mix', d, ('ax', i, -i, w.lit(i)))
        d = ('or0', 'root', 'p', ('and', w.lit(6), w.lit(7)), d)
        r = recognize_hub(d)
        self.assertTrue(r.weak_and_full_mixfree)
        self.assertEqual(r.lkstar_mixes, 4)
        full = eliminate(d)
        weak, _ = w.normalise(full)
        for t in (full, weak):
            self.assertTrue(w.cp_iso(d, t))
            self.assertEqual(w.count_rule(t, 'mix'), 0)
        self.assertEqual(w.conclusion(weak, any_c=False), w.conclusion(d))

    def test_contracted_and(self):
        sites = [(0, 0), (0, 1), (0, 0), (0, 1), (1,), (2,), (1,), (2,)]
        r = recognize_mix((('&', 1, 2), -1, -2), sites, [(0, 1), (2, 3)])
        self.assertEqual((r.joins, r.lkstar_mixes), (2, 1))
        self.assertTrue(r.weak_and_full_mixfree)

    def test_failed_join(self):
        sites = [(0, 0)] * 2 + [(0, 1, 0)] * 2 + [(0, 1, 1)]
        sites += [(1,), (1,), (2,), (2,), (3,)]
        r = recognize_mix((('&', 1, ('&', 2, 3)), -1, -2, -3), sites,
                          [(0, 2), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4)])
        self.assertTrue(r.has_conj)
        self.assertFalse(r.weak_and_full_mixfree)
        self.assertIsNone(r.lkstar_mixes)
