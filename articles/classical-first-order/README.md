# Proposed article · Which witness choices matter?

**Outline only.** No manuscript, PDF or first-order Lean results have been produced. The proposed contribution is a comparison of derivations over one fixed quantified conclusion. The [research plan](../../docs/classical/first-order/README.md) lists the prerequisites and the [source guide](../../docs/classical/first-order/combinatorial-proofs.md) distinguishes existing work from the proposed investigation.

## Opening example

Use two derivations of $\exists x\,(P(x)\lor\neg P(x))$ choosing different constants. Show what the calculus records, what a candidate translation retains and how an isomorphism is tested. Return to the same pair after each definition. Include a second pair in which a universal parameter is forced.

## Evidence required for each section

| Section | Material to prepare before writing the claim |
|---|---|
| Language and proof objects | Conventions for free variables, constants, rectification and occurrences. A worked graph with two binders. |
| Soundness and completeness | Source locators, exact formal scope and Lean declarations for both implications. |
| The propositional fragment | A commuting comparison on formulas and graphs, with a separate discussion of proof classes. |
| From derivations to graphs | A rule-by-rule translation and a proof that it lands in the stated class. |
| Recognition and proof identity | A reconstruction result or a precise limitation. Separate preservation by moves from the converse. |
| Cuts and length | Include only statements supported by the specified witness policy, cost and reduction relation. Defer them if the prerequisites remain open. |
| Reproducibility | Declaration index, axiom reports, example data and explicit bounds for searches. |

Keep the bibliography and declaration index local to this article. A first-order theorem already in the literature should be attributed even if its Lean proof is new. Compare the [propositional article](../classical-propositional/README.md) for the presentation of theorem names and scope.
