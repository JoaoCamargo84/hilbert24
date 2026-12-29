"""Regression tests for G12. The full experiments run in check_g12."""
import unittest

if __package__:
    from . import check_g12 as g, check_g8h as c, hughes_cut as h
    from .atomic_cut import Proof
    from .check_g8a import paired
else:
    import check_g12 as g
    import check_g8h as c
    import hughes_cut as h
    from atomic_cut import Proof
    from check_g8a import paired


def unused_leaf():
    """A Mix-free cut whose formula has a leaf that X does not use. Its early result and the
    result of G8b both need no Mix, and they differ."""
    x = Proof(seq=(('|', -2, ('&', 2, -2)), ('&', ('|', 2, -2), ('|', -1, -2)), ('|', 1, ('|', 1, 2))),
              site={0: (0, 1, 0), 1: (1, 0, 1), 2: (1, 0, 0), 3: (0, 1, 1), 4: (2, 1, 1), 5: (1, 1, 1)},
              mate={0: 1, 1: 0, 2: 3, 3: 2, 4: 5, 5: 4},
              edges=frozenset({frozenset({1, 5}), frozenset({2, 5}), frozenset({0, 3})}))
    y = Proof(seq=(2, ('&', ('|', -2, -2), -2), ('&', 2, ('|', -2, 2))),
              site={0: (0,), 1: (1, 0, 0), 2: (2, 0), 3: (1, 1), 4: (2, 1, 1), 5: (2, 1, 0)},
              mate={0: 1, 1: 0, 2: 3, 3: 2, 4: 5, 5: 4},
              edges=frozenset({frozenset({2, 4}), frozenset({1, 3}), frozenset({2, 5})}))
    return x, 0, y, 2


class RunTests(unittest.TestCase):
    def test_timing_on_input_paths(self):
        samples = dict(g.timing_samples())
        self.assertEqual(set(samples), {'C', 'delay'})
        self.assertTrue(samples['C'][0])
        self.assertEqual(samples['C'][1], samples['C'][2])
        self.assertFalse(samples['delay'][0])
        self.assertEqual(samples['delay'][1], {1: 8, 2: 8})
        self.assertEqual(samples['delay'][2], {1: 8})

    def test_probes(self):
        if __package__:
            from .g12_probes import named
        else:
            from g12_probes import named
        results = dict(named())
        self.assertEqual({n for n, x in results.items() if x.agreement}, {'identity'})
        self.assertEqual({n for n, x in results.items() if x.contact}, {'identity', 'twice', 'Gap.cut'})
        self.assertEqual(sorted(results['Gap.cut'].weights), [2, 16])
        self.assertEqual(results['Gap.lost'].weights, (3,)*1280)
        self.assertTrue(all(x.targets == 1 for x in results.values()))

    def test_identity(self):
        stats = g.Counter()
        g.identity(stats)
        self.assertEqual(stats['identity: runs, (late, early) links 3 and 2'], 4)

    def test_one_sided(self):
        stats = g.Counter()
        g.one_sided(stats)
        self.assertEqual((stats['one sided: runs'], stats['one sided: tight runs']), (8, 4))

    def test_apply_is_a_reduction(self):
        x = paired([('&', -1, -2), ('|', 1, 2)], [(0, 0), (1, 0), (0, 1), (1, 1)], [(0, 2)])
        y = paired([('|', 1, 2), ('&', -1, -2)], [(0, 0), (1, 0), (0, 1), (1, 1)], [(1, 3)])
        s = h.encode(x, 1, y, 1)
        for z, side, t in h.reductions(s):
            self.assertEqual(g.apply(s, z, side), t)
        t = g.apply(s, *g.moves(s)[0])
        self.assertEqual(len(g.moves(t)), 4)
        for z, side, u in h.reductions(t):
            self.assertEqual(g.apply(t, z, side), u)

    def test_two_sided(self):
        x, i, y, j = unused_leaf()
        self.assertFalse(g.two_sided(x, i, y, j))
        self.assertEqual(g.touched(x, i), {(1, 0), (1, 1)})


class ContractedTests(unittest.TestCase):
    def test_mix_number(self):
        self.assertEqual(g.mix_number(paired([1, -1, 2, -2], [(0,), (1,), (2,), (3,)])), 1)
        self.assertEqual(g.mix_number(paired([('&', 1, 2), -1, -2], [(0, 0), (1,), (0, 1), (2,)],
                                             [(0, 2)])), 0)

    def test_unused_leaf(self):
        cut = unused_leaf()
        old, new = c.earlier(*cut), h.results(h.encode(*cut), early=True)
        self.assertEqual([(c.links(z), g.mix_number(z)) for z in old], [(2, 0)])
        self.assertEqual([(c.links(z), g.mix_number(z)) for z in new], [(3, 0)])
        self.assertFalse(c.among(new[0], old))


if __name__ == '__main__':
    unittest.main()
