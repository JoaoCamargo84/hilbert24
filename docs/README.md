# A guide to Hilbert24

[Choose a logic](logics.md) · [Modal](modal/README.md) · [Substructural](substructural/README.md) · [Linear](linear/README.md) · [Related systems](related/README.md)

Start with a pair of derivations of one sequent. Specify which differences matter, describe an object that records those differences, and ask which changes of rules leave that object fixed. Use the same comparison throughout a calculation of length or composition.

| Question | Classical propositional results | Classical first-order plans |
|---|---|---|
| What does a proof conclude? | [Sequent calculi](classical/propositional/sequent-calculi.md) | [Syntax and semantics](classical/first-order/foundations.md) |
| What is its graph? | [Hughes’s theorem](classical/propositional/hughes-theorem.md) | [Source definitions and proof obligations](classical/first-order/combinatorial-proofs.md) |
| Which derivations agree? | [Classification](classical/propositional/proof-identity.md) and [moves](classical/propositional/local-moves.md) | [Witness comparison](classical/first-order/identity.md) |
| Which graphs occur? | [Image and recognition](classical/propositional/image.md) | [Translation and reconstruction](classical/first-order/identity.md#translation-and-image) |
| What survives composition? | [Cut elimination](classical/propositional/cut-elimination.md) | [Cuts and witness transport](classical/first-order/composition.md) |
| How short is a representative? | [Exact minima](classical/propositional/shortest.md) | [Cost models](classical/first-order/composition.md#length-and-term-size) |

## Developments

- The [classical propositional index](classical/propositional/README.md) leads to the full topic guides, source map, experiments and detailed arguments.
- The [classical first-order index](classical/first-order/README.md) gives the order of work, decisions still to make and the checks for each stage.
- The [intuitionistic outline](intuitionistic/README.md) separates the propositional investigation from its quantified extension.
- [Comparisons between logics](../Logics/Comparisons/README.md) explains the nullary fragment and the difference between preserving validity, identity and length.

## Working in the repository

[Architecture](shared/architecture.md) · [Verification](shared/verification.md) · [Article index](../articles/README.md) · [Experiments and audits](../scripts/README.md) · [Open questions](../OPEN_QUESTIONS.md)

A theorem in a cited paper, a checked Lean declaration, an example found by a program and a proposed theorem are four different kinds of evidence. The first-order pages describe work to do. For a formal claim, follow its Lean name to the declaration and check its hypotheses.
