"""Regression tests for G8k. The full samples run in check_g8k."""
from collections import Counter
import random
import unittest

if __package__:
    from . import check_g8k as c
else:
    import check_g8k as c


class CriteriaTests(unittest.TestCase):
    def setUp(self):
        self.stats, self.rng = Counter(), random.Random(c.SEED)

    def test_named(self):
        c.named(self.stats)
        self.assertEqual(self.stats['Gap.lost: 0 of 80 random runs reach the result of G8b'], 1)

    def test_the_three_conditions_differ(self):
        """Clean implies an order, and in thin contexts an order implies that no bridge exists."""
        tests = c.clean, c.orderly, lambda *cut: not c.bridged(*cut)
        self.assertEqual([t(*c.gap()) for t in tests], [False, True, True])
        self.assertEqual([t(*c.lost()) for t in tests], [False, False, True])

    def test_first_step_decides_at_the_gap(self):
        """After the root the second connective has to come before the first one."""
        cut = c.gap()
        f = dict(c.connectives(cut[0].seq[0]))
        self.assertTrue(c.apart_at(cut, set(), (), f[()]))
        self.assertFalse(c.apart_at(cut, {()}, (0,), f[(0,)]))
        self.assertTrue(c.apart_at(cut, {()}, (1,), f[(1,)]))
        self.assertTrue(c.apart_at(cut, {(), (1,)}, (0,), f[(0,)]))

    def test_small(self):
        """Every tenth of the 308 cuts."""
        for cut in c.small_cuts()[::10]:
            new = c.h.results(c.h.encode(*cut), early=True)
            c.verdict(self.stats, 'small', self.rng, cut, c.c.earlier(*cut), new)
        self.assertEqual(sum(self.stats.values()), 31)

    def test_apart(self):
        c.apart(self.stats)


class LimitTests(unittest.TestCase):
    def test_repairs(self):
        stats = Counter()
        c.repairs(stats)
        self.assertEqual(stats['repairs: two copies of the ten-token proof, 2 results'], 1)
        self.assertEqual(stats['repairs: one failing root, 1 result'], 24)

    def test_controls(self):
        c.controls(Counter())


if __name__ == '__main__':
    unittest.main()
