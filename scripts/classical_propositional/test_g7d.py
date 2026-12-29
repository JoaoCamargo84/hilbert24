"""Regression tests for G7d. Bounds are fixed in check_g7d."""
import unittest

if __package__:
    from . import check_g7d as d
else:
    import check_g7d as d

m, T, F, TT = d.m, d.T, d.F, d.TT


class UnitWeakTests(unittest.TestCase):
    def test_named_traces(self):
        _, counts = d.examples()
        self.assertEqual(counts, {'proofs': 22, 'forced sets': 84, 'zero Mix': 15, 'decisions': 88})

    def test_paths_in_context(self):
        proofs = {name: p for name, p, *_ in d.cases()}
        counts = d.paths(proofs)
        self.assertEqual(counts, {'E': 1862, 'D': 2, 'O2': 4, 'O4': 3, 'M1': 1,
                                  'M3': 1, 'truth': 1, 'M5': 1, 'O3': 1, 'wun': 1,
                                  'formulas': 548, 'forced sets': 2192})

    def test_graphs(self):
        self.assertEqual(d.compare(), {'candidates': 200, 'Annals': 54, 'classes': 51,
                                       'proofs': 109, 'weak-Mix': 12, 'weak+Mix': 13,
                                       'full-Mix': 33, 'full+Mix': 51})

    def test_identity_absorption_is_unsound(self):
        identity = ('mark', 'y', ('ax', 'x', 'y', T))
        old = ('W', 'x', T, ('W', 'y', F, ('star',)))
        a, b = [m.trace(('mix', ('one', 'z'), p), marked=True) for p in (identity, old)]
        self.assertEqual(a.ctx, b.ctx)
        self.assertNotEqual(d.key(a.hub()), d.key(b.hub()))
        seq, _ = m.target(a.ctx)
        for t in (a, b):
            m.validate(m.graph_of(seq), t.hub())

    def test_annals_controls(self):
        for seq, raw in [((F,), d.singletons([(0,)])),
                         ((TT,), d.singletons([(0, 0)])),
                         ((T, T), d.singletons([(0,), (1,)], [(0, 1)]))]:
            with self.assertRaises(AssertionError):
                m.image(seq, raw, full=True, mix=True)

    def test_endpoint_requirements(self):
        for p in [('mix', ('one', 'x'), ('one', 'x')), ('star',),
                  ('mark', 'x', ('one', 'x')), ('W', 'a', F, ('one', 'a')),
                  ('and', 'x', 'a', ('one', 'b'), 'b', ('one', 'a')),
                  ('C', 'x', 'a', 'b', ('W', 'a', F, ('one', 'b')))]:
            with self.assertRaises(AssertionError):
                m.trace(p)
        with self.assertRaisesRegex(AssertionError, 'Mix'):
            m.step(d.blank('x', ('one', 'a'), ('one', 'b')), (), 'O4',
                   m.w.Fresh(), full=False, mix=False)


if __name__ == '__main__':
    unittest.main()
