"""Regression tests for G7e. The full samples run in check_g7e."""
from itertools import combinations, product
import random
import unittest

if __package__:
    from . import check_g7e as c
    from . import check_g7e_program as stored
    from .atomic_cut import cut
    from .check_g8a import double
else:
    import check_g7e as c
    import check_g7e_program as stored
    from atomic_cut import cut
    from check_g8a import double

u, T, F, P, Q, proof = c.u, c.T, c.F, c.P, c.Q, c.proof
CASES = {name: rest for name, *rest in c.named()}


class UnitCutTests(unittest.TestCase):
    def rejected(self, g):
        for exhaustive in (99, 0):
            with self.assertRaises((AssertionError, TypeError)):
                u.validate(g, exhaustive)

    def test_named_families(self):
        self.assertEqual(c.families(), {'families': 11, 'full classes': 15, 'weak classes': 14,
                                        'fewer weak classes': 1,
                                        'weak inputs, output outside': 2})

    def test_identity_fails_at_truth(self):
        c.identity()

    def test_hollow_formulas(self):
        self.assertEqual(c.hollows(), {'formulas': 548, 'hollow': 137})

    def test_both_orders(self):
        c.orders()

    def test_seeded_samples(self):
        self.assertEqual(c.strategies(20)['cuts'], 80)
        self.assertEqual(c.exhaustive(15)['cuts'], 15)
        self.assertEqual(c.trees(1)['steps'], 301)

    def test_a_live_port_is_not_erased(self):
        x, y = CASES['lone truth'][:2]
        with self.assertRaisesRegex(AssertionError, 'live port'):
            u.erase(x, 0, y, 0, 0)
        # The premise holding the live port has no vertex left without it.
        self.rejected(u.restrict(x, set()))

    def test_no_vertex_over_falsehood(self):
        self.rejected(proof((F,), [(0,)]))
        self.rejected(proof((c.dual(c.GUARD), P), [(0, 0), (1,)], [(0, 1)]))
        u.validate(proof((c.dual(c.GUARD), P), [(0, 1), (1,)], [(0, 1)]))

    def test_equal_sites_are_not_twins(self):
        g = CASES['guard copies'][0]
        ones = [v for v in g.site if v not in g.mate]
        self.assertEqual(len({g.site[v] for v in ones}), 1)
        self.assertEqual(sorted(map(len, u.twins(g))), [1, 1])
        self.assertEqual(u.collapse(g), g)
        # Removing one of them breaks a tensor.
        h = u.restrict(g, g.site.keys() - {ones[0]})
        self.rejected(h)
        self.assertFalse(u.image(h).join_ok)

    def test_the_weak_calculus_needs_its_move(self):
        x, y = CASES['copied singleton'][:2]
        z = u.eliminate(x, 0, y, 0)
        self.assertTrue(u.decide(z, full=True))
        self.assertFalse(u.decide(z, full=False))
        self.assertTrue(u.decide(u.collapse(z), full=False))
        self.assertEqual(sorted(map(len, u.twins(z))), [2])

    def test_symmetric_copies(self):
        """The unit calculus gives both orientations of G8a. Copying on both
        sides at once is not nice."""
        x, y = double(1), double(-1)
        full, weak = c.every(x, y, 1, 1)
        for zs in (full, weak):
            self.assertTrue(c.same_classes(zs, [cut(x, 1, y, 1, copy=s) for s in (0, 1)]))
        self.rejected(cut(x, 1, y, 1, symmetric=True))

    def test_mutations(self):
        """Both validators accept the outputs and agree on damaged ones."""
        rng, seen = random.Random(c.SEED), {True: 0, False: 0}

        def accepts(g, exhaustive):
            try:
                u.validate(g, exhaustive)
            except (AssertionError, TypeError):
                return False
            return True

        while min(seen.values()) < 40:
            x, y = c.sample(rng, 6, .1)
            z = u.eliminate(x, 0, y, 0, copy=rng.randrange(2))
            if len(z.site) > 10:
                continue
            self.assertTrue(accepts(z, 99) and accepts(z, 0))
            vs = list(z.site)
            for e in list(combinations(vs, 2))[:8]:
                site = z.site | {e[0]: z.site[e[1]]}
                for g in (z._replace(edges=z.edges ^ {frozenset(e)}), z._replace(site=site)):
                    a = accepts(g, 99)
                    self.assertEqual(a, accepts(g, 0))
                    seen[a] += 1

    def test_later_twins_change_no_strategy(self):
        """Without the later twins each strategy has the same weak result, in
        every storage order. The generator asserts this for every run."""
        stats = [s for *_, s in stored.runs(40)][-1]
        self.assertEqual(stats['runs'], 8*stats['cuts'])
        self.assertGreater(stats['cuts with twins'], 10)

    def test_later_twins_along_trees(self):
        """The same along random trees, if the later twins are removed at the
        start and after every cut. The generator asserts this too."""
        stats = [s for *_, s in stored.trees(40)][-1]
        self.assertEqual(stats['trees'], 40)
        self.assertGreater(stats['trees with duplicates at the end'], 5)

    def test_the_first_stored_twin(self):
        """Without the twin which is stored first, every strategy gives another
        weak result. The set of all weak results is the same."""
        x, y = stored.DOUBLED, stored.PARTNER
        first, last = u.collapse(x), u.collapse(x, pick=stored.last)
        for g in (x, y):
            c.full_ok(g)
        self.assertFalse(u.decide(x, full=False))
        self.assertTrue(u.decide(first, full=False))
        # The same proof of LK*W in two storage orders, without any twins.
        self.assertTrue(u.isomorphic(first, last))
        self.assertEqual((set(x.site) - set(first.site), set(x.site) - set(last.site)), ({6}, {0}))
        for copy, reverse in product((0, 1), repeat=2):
            def roots(g, h):
                z = u.collapse(u.eliminate(g, 0, h, 0, copy=copy, reverse=reverse))
                c.weak_ok(z)
                return {s[0] for s in z.site.values()}
            self.assertEqual([roots(g, y) for g in (x, first, last)],
                             [{copy, 2}, {copy, 2}, {1-copy, 2}])
            self.assertEqual([roots(y, g) for g in (x, first, last)],
                             [{0, 1+copy}, {0, 1+copy}, {0, 2-copy}])
        weak = c.every(x, y)[1]
        self.assertEqual(len(weak), 3)
        for g in (first, last):
            self.assertTrue(c.same_classes(weak, c.every(g, y)[1]))

    def test_isomorphism_is_exact(self):
        """Equal sites and degrees do not suffice."""
        site = [(0, 0), (0, 1)] * 2
        a = proof((('&', T, T),), site, [], [(0, 1), (2, 3)])
        b = proof((('&', T, T),), site, [], [(0, 3), (2, 1)])
        d = proof((('&', T, T),), site, [], [(0, 1), (0, 3)])
        self.assertTrue(u.isomorphic(a, b))
        self.assertFalse(u.isomorphic(a, d))
        self.assertEqual(len(u.distinct([a, b, d])), 2)


if __name__ == '__main__':
    unittest.main()
