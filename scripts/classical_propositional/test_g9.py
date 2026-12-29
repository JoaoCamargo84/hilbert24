"""Regression tests for G9. The full samples run in check_g9."""
from collections import Counter
import unittest

if __package__:
    from . import check_g9 as c
    from . import lk_weak as w
else:
    import check_g9 as c
    import lk_weak as w


class LocalityTests(unittest.TestCase):
    def setUp(self):
        self.stats, self.logs = Counter(), {}

    def test_linear_rules(self):
        c.linear_rules(self.stats, draws=15)
        self.assertGreater(self.stats['negative control rejected', 'm6'], 0)

    def test_star_free_paths(self):
        c.star_free_paths(self.logs)
        self.assertEqual({k: n for k, (n, _) in self.logs.items()},
                         {'star-free path, dead axiom': 18,
                          'star-free path, killing conjunction': 21})

    def test_raw_moves(self):
        c.raw_widths(self.stats)
        c.raw_exchange(self.stats, draws=60)
        c.raw_deletion(self.stats, draws=40)
        self.assertGreater(self.stats['raw exchange', 'drawing of the hole changed'], 0)

    def test_directed_collection(self):
        c.directed_collection(self.stats, self.logs, size=3)
        found = {k: n is not None for k, (n, _) in self.logs.items()}
        self.assertEqual(found, {
            'directed without M3': False, 'directed with M3': True,
            'control, reverse M1': False, 'control, reverse M2': False,
            'control, reverse M4': True, 'control, reverse M1 and M2': True})

    def test_directed_rules_are_model_rules(self):
        """Every directed step is a step of the undirected model."""
        fresh, names = w.Fresh('t'), {'O1', 'O2', 'O3', 'O4', 'M1', 'M2', 'M4', 'M5'}
        d = c.lean_tree()
        keep = frozenset(w.conclusion(d))
        for e in [d] + [e for _, e in c.directed_moves(False)(d, fresh)]:
            model = {w.canon(g, keep) for _, g in w.neighbours(e, names, fresh)}
            for _, g in c.directed_moves(False)(e, fresh):
                self.assertIn(w.canon(g, keep), model)


if __name__ == '__main__':
    unittest.main()
