"""Small regression tests. Run from the project root with python -m unittest scripts.classical_propositional.test_lkstar."""

import unittest
from collections import Counter
from unittest.mock import patch

from scripts.classical_propositional import lkstar as lk


class LKStarTests(unittest.TestCase):
    def test_pruning(self):
        # Replay these searches with the necessary-condition filter disabled.
        cases = [(s, 1) for n in range(1, 4) for s in lk.sequents(n, 1)]
        cases.extend((s, 2) for s in lk.sequents(2, 1))
        cases.extend([(lk.REMARK4, 2), (lk.PEIRCE, 1), (lk.SECTION511, 1)])
        for s, k in cases:
            expected = lk.proofs(s, k)
            with patch.object(lk, "profiles", lambda fs, budget: {((), 2)}):
                self.assertEqual(lk.proofs(s, k), expected, (s, k))

    def test_distinct_slots_and_parallel_links(self):
        # Two matchings, each with two orders of Mix. Repeated literals at
        # different slots cannot be silently identified.
        stats = lk.check((1, 1, -1, -1), 0)
        self.assertEqual((stats["derivations"], stats["I"], stats["G4"]), (4, 2, 2))
        # Contract both ends. The one-link and two-link nets still differ.
        ps = lk.proofs((1, -1), 2)
        self.assertEqual({len(lk.cp_key(p)[0]) for p in ps}, {1, 2})
        self.assertEqual(len({lk.net_key(p) for p in ps}), 2)

    def test_peirce(self):
        self.assertEqual(lk.proofs(lk.PEIRCE, 0), [])
        ps = lk.proofs(lk.PEIRCE, 1)
        self.assertEqual(len(ps), 2)
        for p in ps:
            links, edges = lk.cp_key(p)
            self.assertEqual(links, (((0, 1), (0, 0, 0, 0)), ((0, 1), (0, 0, 1))))
            self.assertEqual(edges, ((-2, -1),))

    def test_remark4(self):
        stats = lk.check(lk.REMARK4, 2)
        self.assertEqual(stats["derivations"], 16)
        self.assertEqual([stats[c] for c in ("EN", "I", "G4", "rebuild")], [1, 1, 1, 0])
        self.assertGreater(stats["extra", "C comm"], 0)
        self.assertGreater(stats["extra", "C assoc"], 0)

    def test_section511(self):
        ps = lk.proofs(lk.SECTION511, 1)
        self.assertEqual(len(ps), 4)
        cp = {lk.cp_key(p) for p in ps}
        self.assertEqual(len({labels for labels, _ in cp}), 1)
        self.assertEqual({sum(x < 0 and y < 0 for x, y in edges) for _, edges in cp}, {2, 4})
        self.assertEqual(len({lk.net_key(p) for p in ps}), 2)
        for p in ps:
            self.assertEqual(lk.reconstruct(lk.SECTION511, lk.cp_key(p)), lk.net_key(p))

    def test_mismatch_detection(self):
        # Equal numbers and sizes of blocks can mask different partitions.
        count, pair = lk.disagreements("aabb", "xyxy")
        self.assertEqual(count, 4)
        self.assertIsNotNone(pair)
        self.assertEqual(lk.disagreements("aabb", "yyxx"), (0, None))

    def test_default_suite(self):
        total = Counter()
        seen = set()
        for _, cases, k in lk.suite(None):
            for s in cases:
                self.assertNotIn(s, seen)
                seen.add(s)
                total.update(lk.check(s, k))
        self.assertEqual([total[c] for c in ("sequents", "provable", "derivations")],
                         [30231, 7248, 75788])
        self.assertEqual([total[c] for c in ("I", "EN", "G4")], [21621] * 3)
        self.assertEqual([total[c] for c in ("I/EN", "EN/G4", "rebuild")], [0] * 3)
        unary = ["C", "V", "V0", "V1"]
        families = {"C comm", "C assoc", "Mix comm", "Mix assoc", "&/&", "&/Mix"}
        for u in unary:
            for r in unary + ["&", "Mix"]:
                families.add("/".join(sorted((u, r))))
        observed = {key[1] for key in total if isinstance(key, tuple) and key[0] == "moves"}
        self.assertEqual(observed, families)
        self.assertEqual(sum(total["moves", f] for f in families), 94886)
        for family in families:
            self.assertGreater(total["extra", family], 0, family)


if __name__ == "__main__":
    unittest.main()
