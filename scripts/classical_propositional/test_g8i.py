"""Regression tests for G8i. The full samples run in check_g8i."""
from collections import Counter
import unittest

if __package__:
    from . import check_g8i as c, mckinley_cut as m
    from .check_g8a import paired, validate
    from .check_g8h import links
else:
    import check_g8i as c
    import mckinley_cut as m
    from check_g8a import paired, validate
    from check_g8h import links


class McKinleyTests(unittest.TestCase):
    def setUp(self):
        self.stats = Counter()

    def test_ten_token_proof(self):
        c.token(self.stats)

    def test_partial_copies(self):
        c.partial(self.stats)

    def test_separating_cuts_and_example_15(self):
        c.named(self.stats)

    def test_cut_tree(self):
        c.tree(self.stats)

    def test_subnets(self):
        c.subnets(self.stats)

    def test_extraction(self):
        """The trees of a proof give it back."""
        for g in (c.side(1, 3), c.grid(1), *c.example_15()):
            self.assertTrue(c.same([m.proof(m.forest(g))], [g]))

    def test_weakening(self):
        """The cut against an unused disjunct deletes the link of the other conjunct."""
        x = paired([('&', -1, -2), 1, 2], [(1,), (0, 0), (2,), (0, 1)], [(1, 3)])
        y = paired([('|', 1, 2), -1], [(0, 0), (1,)])
        out, = c.strategy(x, y)
        self.assertEqual((links(out), out.fibre(1)), (1, []))
        self.assertIsNone(validate(out))

    def test_incorrect_net(self):
        """Two links that two conjunctions join form a cycle."""
        s = m.State((('&', 1, 1), ('&', -1, -1)), (
            ('C', ((('L', (0,)), ('L', (1,))),)), ('C', ((('L', (0,)), ('L', (1,))),))))
        self.assertFalse(m.Graph(s).acyclic())
        apart = m.State((1, 1, ('&', -1, -1)), (
            ('L', (0,)), ('L', (1,)), ('C', ((('L', (0,)), ('L', (1,))),))))
        self.assertTrue(m.Graph(apart).acyclic())


if __name__ == '__main__':
    unittest.main()
