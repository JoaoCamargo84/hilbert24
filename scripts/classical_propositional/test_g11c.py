"""Regression tests for G8k. The full samples run in check_g11c."""
from collections import Counter
import unittest
from pathlib import Path

if __package__:
    from . import check_g8h as h8, check_g11c as c, export_g11c
    from .check_g8b import identity
else:
    import check_g8h as h8
    import check_g11c as c
    import export_g11c
    from check_g8b import identity


class AgreementTests(unittest.TestCase):
    def test_named_cuts(self):
        stats = Counter()
        c.named(stats)
        self.assertEqual(stats['named examples', 'context', 'no result of G8b'], 1)
        self.assertEqual(stats['named examples', 'twice', 'some result of G8b'], 1)
        self.assertEqual(stats['the pair of mixed_separates', 'no result of G8b'], 1)

    def test_balance_ignores_names_and_order(self):
        x, a, y, b = next(v for n, v, _ in h8.examples() if n == 'context')
        self.assertEqual((c.balance(x, a), c.balance(y, b)), (0, -1))
        self.assertEqual(c.balance(h8.h.number(y), b), c.balance(y, b))

    def test_identity(self):
        # At a formula with both connectives the edges of the other root join too much.
        self.assertEqual([c.balance(identity(('&', 1, 2)), z) for z in (0, 1)], [0, 0])
        self.assertEqual([c.balance(identity(('&', ('|', 1, 2), 3)), z) for z in (0, 1)], [0, -1])

    def test_small_proofs_with_two_links(self):
        forms = [-1, 1]
        for _ in range(2):
            forms = [(o, a, b) for o in '&|' for a in forms for b in forms]+[-1, 1]
        found = []
        for fs in c.contexts([f for f in forms if len(list(c.leaves(f))) <= 4], 4):
            here = []
            for t in c.tables(fs, 2):
                if not any(c.alike(fs, t, k) for k in here):
                    here.append(t)
            found += here
        self.assertEqual(len(found), 62)

    def test_mckinley(self):
        stats = Counter()
        c.mckinley(stats)
        self.assertEqual(sum(v for k, v in stats.items() if k[:3] == ('Example', 'C', 'early')), 8)

    def test_repairs_diverge(self):
        g = c.j8.figure()
        k = len(g.seq)
        two = h8.route(c.disjoint(g, g), g.seq+g.seq, [(i,) for i in range(2*k)])
        self.assertEqual(len(c.orders(c.h.number(two))), 2)


class ExportTests(unittest.TestCase):
    def test_small_module_is_the_export(self):
        path = Path(__file__).resolve().parents[2] / 'Logics/Classical/Propositional/ProofsWithoutSyntax'/'LKStarG11CutSmall.lean'
        self.assertEqual(export_g11c.text(), path.read_text(encoding='utf-8'))


if __name__ == '__main__':
    unittest.main()
