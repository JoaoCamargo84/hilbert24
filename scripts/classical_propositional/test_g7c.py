"""Fixed-target G7c controls. Run with python -B -m unittest scripts.classical_propositional.test_g7c."""
import unittest

from scripts.classical_propositional.check_g7 import T, F, TT, fresh
from scripts.classical_propositional.check_g7c import singletons, verify
from scripts.classical_propositional.g7c_image import Result


class UnitImageTests(unittest.TestCase):
    def assert_profile(self, seq, data, expected, mixes):
        for graph in (data, fresh(data)):
            actual, _ = verify(seq, graph)
            self.assertEqual(actual, expected)
            self.assertEqual(actual.mixes, mixes)
            self.assertFalse(actual.realizes(-1))

    def test_distinct_roots(self):
        self.assert_profile((T,), singletons([(0,), (0,)]),
                            Result(True, True, False, 0, 2, 0), None)
        self.assert_profile((T, T), singletons([(0,), (1,)]),
                            Result(True, True, True, 0, 2, 0), 1)

    def test_root_or_disjunct(self):
        self.assert_profile((T, F), singletons([(0,)]),
                            Result(False, True, True, 0, 1, 0), None)
        self.assert_profile((("|", T, F),), singletons([(0, 0)]),
                            Result(True, True, True, 0, 1, 0), 0)
        self.assert_profile((("|", TT, T),), singletons([(0, 1)]),
                            Result(True, True, True, 0, 1, 0), 0)

    def test_copies(self):
        l, r = (0, 0), (0, 1)
        self.assert_profile((TT,), singletons([l, r, r], [(0, 1), (0, 2)]),
                            Result(True, True, False, 0, 3, 1), None)
        self.assert_profile((TT,), singletons([l, r, l, r], [(0, 1), (2, 3)]),
                            Result(True, True, True, 0, 4, 2), 1)

    def test_join_independent_of_units(self):
        # The two matchings to p and q become one component through top.
        # Both bracketings satisfy skew lifting. Only one has all required joins.
        colours = ((0, 5), (1, 6), (2, 7), (3, 8), (4,))
        edges = set(map(frozenset, [(0, 2), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4)]))
        neg = [(1,), (1,), (2,), (2,)]
        l = [(0, 0, 0)] * 2 + [(0, 0, 1)] * 2 + [(0, 1)] + neg
        r = [(0, 0)] * 2 + [(0, 1, 0)] * 2 + [(0, 1, 1)] + neg
        self.assert_profile((("&", ("&", 1, 2), T), -1, -2),
                            (dict(enumerate(l)), colours, edges),
                            Result(True, True, True, 4, 1, 3), 1)
        self.assert_profile((("&", 1, ("&", 2, T)), -1, -2),
                            (dict(enumerate(r)), colours, edges),
                            Result(True, False, True, 4, 1, 2), None)


if __name__ == "__main__":
    unittest.main()
