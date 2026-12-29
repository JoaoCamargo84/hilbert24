"""Run with python -B -m unittest scripts.classical_propositional.test_g6_image."""
import unittest

from scripts.classical_propositional import lkstar
from scripts.classical_propositional.g6_image import Recognition, from_cp_key, recognize


class ImageTests(unittest.TestCase):
    def test_association(self):
        edges = [(0, 2), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4)]
        neg = [(1,), (1,), (2,), (2,), (3,)]
        left = (('&', ('&', 1, 2), 3), -1, -2, -3)
        right = (('&', 1, ('&', 2, 3)), -1, -2, -3)
        l = [(0, 0, 0)] * 2 + [(0, 0, 1)] * 2 + [(0, 1)] + neg
        r = [(0, 0)] * 2 + [(0, 1, 0)] * 2 + [(0, 1, 1)] + neg
        self.assertEqual(recognize(left, l, edges), Recognition(True, True))
        self.assertEqual(recognize(right, r, edges), Recognition(True, False))
        completed = edges + [(0, 3), (1, 2)]
        self.assertTrue(recognize(right, r, completed).lkstar)

    def test_weakening(self):
        w = recognize((1, -1, 1), [(0,), (1,)], [])
        self.assertFalse(w.lkstar)
        self.assertTrue(w.weak_and_full)
        self.assertTrue(recognize((('|', 1, 1), -1), [(0, 1), (1,)], []).lkstar)

    def test_below_disjunction(self):
        seq = (('|', 4, ('&', 1, ('&', 2, 3))), -1, -2, -3)
        paths = [(0, 1, 0)] * 2 + [(0, 1, 1, 0)] * 2 + [(0, 1, 1, 1)]
        paths += [(1,), (1,), (2,), (2,), (3,)]
        edges = [(0, 2), (1, 3), (0, 4), (1, 4), (2, 4), (3, 4)]
        self.assertFalse(recognize(seq, paths, edges).weak_and_full)

    def test_lkstar_proofs(self):
        for seq, k in [(lkstar.PEIRCE, 1), (lkstar.REMARK4, 2),
                       (lkstar.SECTION511, 1), ((1, 1, -1, -1), 0), ((1, -1), 2)]:
            ps = lkstar.proofs(seq, k)
            self.assertTrue(ps)
            for p in ps:
                self.assertTrue(from_cp_key(seq, lkstar.cp_key(p)).lkstar)

    def test_component_edges(self):
        # Check the component routine even on data outside the input promise.
        seq = (('&', ('&', 1, 2), 3),)
        paths = [(0, 0, 0), (0, 0, 1), (0, 1), (0, 1)]
        self.assertFalse(recognize(seq, paths, [(0, 2), (1, 3), (0, 1)]).join_ok)
        self.assertFalse(recognize(seq, paths, [(0, 2), (1, 2), (0, 1)]).join_ok)
        with self.assertRaises(ValueError):
            recognize((1,), [(0, 1)], [])


if __name__ == "__main__":
    unittest.main()
