"""Regression tests for G10. The full samples run in check_g10."""
from collections import Counter
import unittest

if __package__:
    from . import check_g10 as c, check_g7 as g7
else:
    import check_g10 as c
    import check_g7 as g7


class IntegrationTests(unittest.TestCase):
    def setUp(self):
        self.stats = Counter()

    def test_quotient(self):
        for leaves in (1, 2):
            for seq in g7.sequents(leaves):
                c.quotient(seq, 4, 1, self.stats)
        self.assertGreater(self.stats['accepted'], 0)
        self.assertGreater(self.stats['rejected'], 0)

    def test_validity(self):
        for leaves in (1, 2):
            c.units(leaves, 4, self.stats)
            c.searched(leaves, self.stats)
        self.assertGreater(self.stats['valid, no LK* proof found'], 0)

    def test_truth_tables(self):
        self.assertTrue(c.valid((g7.T, g7.F)))
        self.assertFalse(c.valid(()))
        self.assertFalse(c.valid((g7.F,)))
        self.assertTrue(c.valid((('|', ('&', ('|', -1, 2), -1), 1),)))

    def test_swap(self):
        c.swap(self.stats)
        self.assertEqual(self.stats, Counter(changed=4, fixed=1))

    def test_separations(self):
        c.separations()

    def test_orders(self):
        self.assertEqual(c.orders(), {('e', 'f'): 4, ('f', 'e'): 2})


if __name__ == '__main__':
    unittest.main()
