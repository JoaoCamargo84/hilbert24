# Classical first-order logic

[All logics](../../README.md) · [Lean entry point](../../../Logics/Classical/FirstOrder.lean) · [Source plan](../../../Logics/Classical/FirstOrder/README.md) · [Open questions](../../../OPEN_QUESTIONS.md#classical-first-order-logic) · [Proposed article](../../../articles/classical-first-order/README.md)

**Design stage.** The Lean files contain imports and module notes. There are no first-order definitions, proved examples or theorems here yet. The papers below supply mathematical targets. Their correctness, scope and correspondence with any future Lean definitions must be checked separately.

The first goal is a language in which two occurrences of the same literal can have different binders. The main research goal is to explain when two sequent derivations give the same first-order proof, particularly when they choose different terms.

## Order of work

| Stage | Deliverable | What would count as completion |
|---|---|---|
| 1. [Language and interpretation](foundations.md) | Signatures, terms, formulas, occurrences, substitution, models and validity | Lean checks binding, substitution laws, satisfaction under substitution and the agreed examples. |
| 2. [Graphs](combinatorial-proofs.md) | Formula graph, binding relation, links, dualizers, dependencies, first-order nets and maps | Every condition has a definition and small positive and negative examples. Record how the definitions correspond to the chosen source. |
| 3. [Validity](combinatorial-proofs.md#validity-in-both-directions) | Soundness and completeness for a precisely stated language | Separate checked implications and their combined statement. Publish the exact hypotheses, including any restrictions. |
| 4. [Propositional fragment](../../../Logics/Comparisons/README.md) | Nullary predicates and an occurrence-preserving translation | Prove semantics and graph compatibility separately. Derivation-level comparisons wait for the relevant calculus. |
| 5. [Sequent calculus and image](identity.md#translation-and-image) | A fixed cut-free calculus, a translation and an image predicate | Prove that the translation lands in the stated class and reconstruct a representative from every graph in that class. |
| 6. [Identity](identity.md) | A witness policy, examples separating policies and a proposed move relation | For each claimed classification, prove both implications for the same equality, calculus and intermediate proofs. |
| 7. [Composition and size](composition.md) | A cut comparison and a minimum-length question | Prove the relevant invariance or give a checked counterexample. For an exact minimum require attainment and a lower bound. |

## First implementation decision

Start by comparing a small scoped syntax against Mathlib’s first-order syntax. Require a direct account of signed atoms, occurrences under binders and simultaneous substitution. Record which representation will be used before building graph machinery. [Foundations](foundations.md#first-implementation-slice) describes the smallest useful test.

The [experiment plan](../../../scripts/classical_first_order/README.md) supplies examples and failure cases. Start the nullary examples alongside syntax. Wait for the graph definitions before interpreting a match as evidence about proof identity.

## Closely related fragments

- [Monadic predicate logic](../../../Logics/Classical/FirstOrder/Monadic/README.md) and [S5](../../../Logics/Modal/Classical/S5/README.md) give smaller settings for studying binding and the effect of forgetting names.
- [First-order multiplicatives](../../../Logics/Linear/MLL1/README.md) and [first-order additives](../../../Logics/Linear/ALL1/README.md) supply two comparisons for existential witnesses. [First-order MALL](../../../Logics/Linear/MALL1/README.md) combines branching and term constraints.

## Reading order

1. Hughes, [*First-order proofs without syntax*](https://arxiv.org/abs/1906.11236v1), §§2–6. Read the definitions through the soundness and completeness statements before following their proofs.
2. Hughes, Straßburger and Wu, [*Combinatorial Proofs and Decomposition Theorems for First-order Logic*](https://arxiv.org/abs/2104.13124v1). Compare the syntax, notion of map and decomposed derivations carefully, especially Theorem 19.
3. The existing [propositional classification](../propositional/proof-identity.md). Identify where its proofs use finite literal addresses, the policy on contraction and the absence of binders.

The [source notes](combinatorial-proofs.md#reading-the-two-presentations) list the differences to check before transferring a result. The [verification guide](../../shared/verification.md) explains how to report each stage.
