"""Regression tests for G8j. The full samples run in check_g8j."""
from collections import Counter
import random
import unittest

if __package__:
    from . import check_g8j as c
    from .check_g8b import fan, identity
    from .compound_cut import dual
    from .unit_cut import isomorphic
else:
    import check_g8j as c
    from check_g8b import fan, identity
    from compound_cut import dual
    from unit_cut import isomorphic


class OutsideTests(unittest.TestCase):
    def setUp(self):
        self.stats, self.rng = Counter(), random.Random(c.SEED)

    def test_the_two_pairs(self):
        c.named(self.rng, self.stats)
        self.assertEqual(self.stats['context pair', 'shallow'], 2)
        self.assertEqual(self.stats['port pair', 'shallow'], 0)
        self.assertEqual(self.stats['port pair', 'total'], 2)

    def test_literals(self):
        c.literals(self.rng, self.stats)
        self.assertEqual(self.stats['literal cuts'], 44)

    def test_repair(self):
        """One repair removes the failing root of the figure and keeps the other roots."""
        g = c.figure()
        h = c.repair(g, self.rng, self.stats)
        self.assertEqual((c.bad(g), c.bad(h), self.stats['repairs']), ([2], [], 1))
        self.assertIs(c.repair(h, self.rng, self.stats), h)

    def test_rebuilding_a_good_root_is_not_neutral(self):
        """So the condition on a repair is needed for the agreement with G8b."""
        g = identity(('&', 1, ('|', 2, 3)))
        x = c.copies(g, 2)
        self.assertEqual(c.bad(x), [])
        self.assertFalse(isomorphic(c.hub(c.invert(x, 0)), x))

    def test_linearize(self):
        """Only the port keeps its formula, and the push gives the graph back."""
        g, back = c.linearize(c.figure(), 0)
        self.assertEqual((g.seq[0], c.bad(g)), (c.figure().seq[0], []))
        self.assertEqual({(z, *s) for z, *s in g.site.values() if z}, back.keys())

    def test_sample(self):
        for kind in ('context', 'port'):
            source = c.pairs(self.rng, kind)
            for _ in range(6):
                c.compare(*next(source), self.rng, self.stats, kind)


class UnweakenedTests(unittest.TestCase):
    def test_results(self):
        stats = Counter()
        c.unweakened(stats)
        self.assertEqual(stats['unweakened results'], 256)

    def test_examples(self):
        c.examples(Counter())

    def test_binary_inputs(self):
        f = '|', ('&', 1, 2), -1
        self.assertTrue(c.binary(fan(f)) and c.binary(identity(dual(f))))


if __name__ == '__main__':
    unittest.main()
