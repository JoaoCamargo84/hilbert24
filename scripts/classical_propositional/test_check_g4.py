"""Tests for the G4 lemma checks. Run from the project root:
python -m unittest discover scripts (or python -m unittest scripts.classical_propositional.test_check_g4)."""

import unittest
from unittest.mock import patch

from scripts.classical_propositional import check_g4 as g4
from scripts.classical_propositional import lkstar as lk

HARD = g4.G4_CASES[0][1]          # a∧b, ā, b̄, c, c̄
CHAIN = (("&", 1, 2), -1, ("&", -2, 3), -3)   # a∧b, ā, b̄∧c, c̄: two linked conjunctions


def evaluate(s, k, **kwargs):
    """Evaluate every class of one sequent with exactly k contractions."""
    ps = g4.derivations(s, [k])
    graph = lk.move_graph(ps)
    nets = [lk.expansion(p) for p in ps]
    shapes = [g4.exposed(p, *net) for p, net in zip(ps, nets)]
    stats, _ = g4.evaluate(s, ps, nets, shapes, graph, **kwargs)
    return stats


def problems(stats):
    return sum(stats[lemma, kind] for lemma in g4.LEMMAS for kind in ("missing", "unexpected"))


class G4LemmaTests(unittest.TestCase):
    def test_hard_and_case_holds_and_is_exercised(self):
        stats = evaluate(HARD, 0)
        self.assertEqual(problems(stats), 0)
        self.assertGreater(stats["AND", "hard"], 0)
        self.assertGreater(stats["MIX", "moved"], 0)

    def test_control_without_wire_hypothesis_fails(self):
        # Splitting a,ā | b,b̄ ... arbitrarily cannot respect the axiom links.
        stats = evaluate(HARD, 0, wires=False)
        self.assertGreater(stats["MIX", "missing"], 0)
        self.assertGreater(stats["AND", "missing"], 0)

    def test_control_without_rotations_fails(self):
        # ∧/∧ is needed only when the two conjunctions are linked by a wire.
        self.assertEqual(problems(evaluate(CHAIN, 0)), 0)
        self.assertGreater(evaluate(CHAIN, 0, omit=frozenset({"&/&"}))["AND", "missing"], 0)
        self.assertGreater(evaluate(HARD, 0, omit=frozenset({"&/Mix"}))["MIX", "missing"], 0)

    def test_control_without_contraction_equations_fails(self):
        # Remark 4: three witnesses on ā, so both comm and assoc are needed.
        for family in ("C comm", "C assoc"):
            stats = evaluate(lk.REMARK4, 2, omit=frozenset({family}))
            self.assertGreater(stats["FC", "missing"], 0, family)
        self.assertEqual(problems(evaluate(lk.REMARK4, 2)), 0)

    def test_exactness_detects_unpromised_last_rules(self):
        # If FC promised nothing, the contractions that do occur must be reported.
        def no_fc(*args, **kwargs):
            return (r for r in original(*args, **kwargs) if r[0] != "FC")
        original = g4.requests
        with patch.object(g4, "requests", no_fc):
            stats = evaluate(lk.REMARK4, 2)
        self.assertGreater(stats["FC", "unexpected"], 0)

    def test_canonical_sequents(self):
        a_and_b = ("&", 1, 2)
        self.assertEqual(g4.canonical((a_and_b, -1, -2)), g4.canonical((-2, ("&", 2, 1), -1)))
        self.assertEqual(g4.canonical((1, -1)), g4.canonical((-3, 3)))
        self.assertNotEqual(g4.canonical((a_and_b, -1, -2)), g4.canonical((("|", 1, 2), -1, -2)))

    def test_premise_keys(self):
        # ⊢ a, ā from two axioms, Mix and two contractions passes through ⊢ a, a, ā, ā.
        keys = g4.premise_keys((1, -1), g4.derivations((1, -1), [2]))
        self.assertIn(((1, 1, -1), 1), keys)
        self.assertIn(((1, 1, -1, -1), 0), keys)
        self.assertIn(((1, -1), 0), keys)

    def test_default_sample(self):
        result = g4.run(g4.default_groups(), distances=False)
        total = result["total"]
        self.assertEqual(result["failures"], [])
        self.assertEqual(result["added"], 82)
        self.assertEqual(sum(result["skipped"].values()), 0)
        self.assertEqual([total[lemma, "instances"] for lemma in g4.LEMMAS],
                         [81720, 39544, 16704, 10543])
        self.assertEqual(total["AND", "hard"], 1488)
        for name, _, _ in g4.CONTROLS:
            self.assertGreater(sum(total["control", name, lemma] for lemma in g4.LEMMAS), 0,
                               name)


if __name__ == "__main__":
    unittest.main()
