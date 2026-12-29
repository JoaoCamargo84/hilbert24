# Intuitionistic logic

[All developments](../README.md) · [Open questions](../../OPEN_QUESTIONS.md#intuitionistic-logic)

**Future investigation.** Neither branch has a calculus or a theorem in Lean. The starting reference is Heijltjes, Hughes and Straßburger, [*Intuitionistic proofs without syntax*](https://doi.org/10.1109/LICS.2019.8785827). Check the source definitions before transferring the classical terminology.

## Propositional case first

Choose a presentation with an explicit conclusion convention. Document assumptions about the empty succedent, exchange, weakening and contraction. Identify which occurrences are on the left and which are on the right. Define the proof object and explain how a derivation determines its map to the end judgment.

Work through $A\to A$ and $A\to(B\to A)$ to isolate identity and a discarded assumption. Then use $A\to(A\land A)$ to test copying. Count occurrence positions before comparing any underlying graphs. These examples probe different structural operations even though they are all short.

The [propositional source plan](../../Hilbert24/Intuitionistic/Propositional/README.md) records how to investigate moves that affect an entire subproof. A classification would need a proof of soundness of every move and a converse connecting any two derivations with the same invariant.

## First-order extension later

Reuse a [first-order syntax](../classical/first-order/foundations.md) only if it represents the required connectives and polarities. In particular, a classical encoding of implication by disjunction and negation needs independent justification here. Specify introduction and elimination of quantified formulas in the chosen calculus. Check eigenparameter scope when a subproof is copied into different contexts.

The [quantified source plan](../../Hilbert24/Intuitionistic/FirstOrder/README.md) gives early tests. A comparison with a classical calculus belongs in [Comparisons](../../Hilbert24/Comparisons/README.md) after the translation is fixed.
