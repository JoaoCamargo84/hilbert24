"""Regression tests for G8g. The full samples run in check_g8g."""
import random
import unittest

if __package__:
    from . import check_g8g as c, derivation_cut as d, lk_weak as lk, unit_cut as u
    from .check_g8e import translate
else:
    import check_g8g as c
    import derivation_cut as d
    import lk_weak as lk
    import unit_cut as u
    from check_g8e import translate

EXAMPLES = {name: d.label(p) for name, p in c.examples()}


class DerivationTests(unittest.TestCase):
    def setUp(self):
        d.forget()
        self.checks = c.Checks()

    def test_named_derivations(self):
        """The examples that finish quickly, with all schedules and choices."""
        want = {'base': 1, 'both branches': 4, 'overlap': 4, 'blank port': 1, 'damage': 1,
                'returned': 2, 'returned and cut': 4, 'first bracketing': 4,
                'second bracketing': 2}
        for name, n in want.items():
            p = EXAMPLES[name]
            orders = c.agree(p, self.checks)
            c.single(p, orders, self.checks, True)
            self.assertEqual(len(d.classes(p)), n, name)
        self.assertEqual(d.extensions(d.places(EXAMPLES['base'])), [()])
        self.assertEqual(len(d.extensions(d.places(EXAMPLES['overlap']))), 2)

    def test_every_constructor_has_a_cut_above_it(self):
        for p in EXAMPLES.values():
            c.coverage(p, self.checks.stats)
        sides = [f'{op} {side}' for op in d.BINARY for side in ('left', 'right')]
        for op in ['ex', 'wk', 'par', 'ctr', *sides]:
            self.assertGreater(self.checks.stats[f'cut above {op}'], 0, op)
        for key in ('cuts in both premises of a tensor', 'the same cut at two places',
                    'a contraction of two returned occurrences', 'a live port that goes blank'):
            self.assertGreater(self.checks.stats[key], 0, key)
        self.assertEqual(self.checks.stats['most_nested cuts'], 3)

    def test_limits(self):
        c.limits(self.checks)
        self.assertEqual(self.checks.stats['rejected'], 8)

    def test_laws(self):
        """Laws of cuts on random premises, and conversions that fail."""
        for units, slim in ((False, False), (True, False), (True, True)):
            c.laws(self.checks, 20, units, slim)
        stats = self.checks.stats
        for name in ('ordinary equation, premises with cuts', 'turn a cut',
                     'exchange side formulas', 'cut a live formula against a weakened one'):
            self.assertGreater(stats[f'law: {name}'], 20, name)
        for name in ('Mix in a premise', 'tensor in a premise'):
            self.assertGreater(stats[f'no law: {name}, other classes'], 0, name)
        # The two sides of a law are different derivations.
        p, q = c.ax(1), d.cut(c.ax(1), c.front(1, c.ax(1)))
        for x, y in c.permuted(p, q, c.ax(2)):
            self.assertNotEqual(x, y)
            self.assertEqual(d.judge(x), d.judge(y))

    def test_small_derivations(self):
        self.assertEqual([len(c.small(n)) for n in (1, 2, 3, 4)], [1, 5, 34, 282])
        c.exhaustive(self.checks, 4, 0, 1)
        self.assertEqual(self.checks.stats['derivations with 1 cuts'], 22)
        self.assertEqual(self.checks.stats['searches beyond the bound'], 0)

    def test_generator(self):
        rng = random.Random(3)
        for units in (False, True):
            maker = c.Maker(rng, units)
            for _ in range(200):
                f, n = rng.choice(maker.pool), rng.randrange(4)
                p = d.label(maker.prove(f, n, 2))
                self.assertEqual(d.judge(p)[0], f)
                self.assertEqual(len(d.places(p)), n)

    def test_units(self):
        c.constants(self.checks, 4, 0)
        # A cut of truth against falsehood drops one premise.
        p = d.cut(('one',), ('wk', c.F, ('ax', 1)))
        g, = d.classes(p)
        self.assertTrue(u.isomorphic(g, d.classes(('ax', 1))[0]))

    def test_compound_identities_and_defaults(self):
        """The derived codes agree with the rules of ordinary full LK."""
        for f in c.PLAIN:
            code = c.identity(f)
            self.assertEqual(d.judge(code), (f, d.dual(f)))
            whole = translate(('ax', 0, 1, d.formula(f)), (0, 1))
            self.assertTrue(u.isomorphic(d.annals(code), whole))
            a, b = d.formula(1), d.formula(f)
            left = 'or0', 9, 0, b, ('ax', 0, 1, a)
            code = 'par', c.front(1, ('wk', f, c.ax(1)))
            self.assertTrue(lk.well_formed(left))
            self.assertTrue(u.isomorphic(d.annals(code), translate(left, (9, 1))))
            right = 'or1', 9, b, 0, ('ax', 0, 1, a)
            code = 'par', ('wk', f, c.ax(1))
            self.assertTrue(u.isomorphic(d.annals(code), translate(right, (9, 1))))

    def test_bracketings(self):
        c.orders(self.checks, 4)
        self.assertEqual(self.checks.stats['trees of proofs'], 20)
        # A path of four proofs has three cuts, and the middle one can be last.
        edges = {0: (0, 1), 1: (1, 2), 2: (2, 3)}
        self.assertEqual(c.supported(c.build(edges, (0, 2, 1))), {(0, 2, 1), (2, 0, 1)})
        self.assertEqual(c.supported(c.build(edges, (0, 1, 2))), {(0, 1, 2)})


if __name__ == '__main__':
    unittest.main()
