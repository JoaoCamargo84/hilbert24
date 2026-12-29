"""Regression tests for the experiments of G13."""
from collections import Counter
import unittest

if __package__:
    from . import check_g13 as g
else:
    import check_g13 as g


class G13(unittest.TestCase):
    def run_job(self, job, *args):
        stats = Counter()
        job(stats, *args)
        return stats

    def test_families(self):
        self.assertEqual([len(g.SETTINGS[n][0]) for n in ('L1', 'L2', 'L3', 'L4')], [21, 21, 22, 22])
        self.assertEqual([len(set(g.SETTINGS[n][1])) for n in ('L1', 'L2', 'L3', 'L4')], [40, 43, 43, 47])

    def test_loops(self):
        self.assertEqual(self.run_job(g.loops)['loops: two exchanges of weakenings'], 1)

    def test_conjecture_1(self):
        cut = x, i, y, j = g.crossed()
        self.assertEqual((g.c11.balance(x, i), g.c11.balance(y, j)), (0, 0))
        self.assertFalse(g.k.clean(*cut))

    def test_invariants(self):
        self.assertEqual(self.run_job(g.tokens), Counter({
            'tokens: levels with the value n-k+1 on πₙ and 0 on its collected form': 20}))
        self.assertEqual(sum(self.run_job(g.widths).values()), 15)

    def test_unused(self):
        e = g.e7
        top = e.disjoin(e.weaken(e.truth(), e.Q, 1), 0, 1)
        self.assertFalse(g.unused(e.hollow, top))
        self.assertTrue(g.unused(g.never, e.axiom(e.P)))

    def test_constants(self):
        stats = self.run_job(g.constants, 0)
        self.assertTrue(any(k.endswith('True') for k in stats) and any(k.endswith('False') for k in stats))


if __name__ == '__main__':
    unittest.main()
