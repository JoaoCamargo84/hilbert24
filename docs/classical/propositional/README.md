# Classical propositional logic

[All logics](../../README.md) · [Lean entry point](../../../Logics/Classical/Propositional.lean) · [Open questions](../../../OPEN_QUESTIONS.md#classical-propositional-logic)

The [article](../../../articles/classical-propositional/main.pdf) states the main results and compares them with the literature. These guides explain the definitions, give examples and point to the Lean declarations. Start with the [classification theorem](proof-identity.md) for the main result or with [Hughes’s theorem](hughes-theorem.md) for the definitions.

## Other presentations in the literature

Hughes also treats homogeneous proofs for simple propositions using dualizing graphs in [§7 of *First-order proofs without syntax*](https://arxiv.org/abs/1906.11236v1). Keep the restrictions of that construction explicit when comparing it with the formalized propositional theorem. For the [implication–negation fragment](../../../Logics/Classical/Propositional/ImplicationNegation/README.md), the comparison with [relevance and entailment](../../substructural/README.md) instead varies the structural rules.

## Proofs, graphs and identity

| Question | Guide |
|---|---|
| What is a combinatorial proof, and why does it characterize truth? | [Hughes’s theorem](hughes-theorem.md) |
| What do LK\*, LK\*W and LK allow? How are occurrences represented? | [Sequent calculi and expansion nets](sequent-calculi.md) |
| Which derivations have the same graph? | [The classification theorem](proof-identity.md) |
| How do permutations, marks and garbage collection work? | [Local moves](local-moves.md) |
| Which graphs have a sequent proof? How many Mix rules does its core need? | [Image and recognition](image.md) |
| What changes with truth and falsity? | [Constants and contraction](units.md) |
| How short can a representative of one graph be? | [Shortest representatives](shortest.md) |
| How many local rules suffice to present equality? | [Finite families](finite-families.md) |
| Which permutations preserve proof identity in G3p? | [Rotations and the converse](g3p.md) |

## Composition and cuts

| Question | Guide |
|---|---|
| How does a cut act on two graphs or on a tree of graphs? | [Cut elimination](cut-elimination.md) |
| What happens at an individual reduction, and inside a larger proof? | [Single steps, contexts and derivations](cut-steps-and-derivations.md) |
| Can we compose graphs that fail the image test? | [Cuts outside the image](cuts-outside-the-image.md) |
| Do other procedures produce the same results? | [Hughes, Carbone and McKinley](hughes-and-mckinley.md) |

## Proofs in detail

The following notes preserve longer arguments and calculations. The topic guides distinguish the formal theorems from supporting arguments on paper.

- [Witness recovery and the 24 permutations](proofs/LKSTAR.md) and [the last-rule proof](proofs/G4_PROOF.md)
- [Collection and the strict translation](proofs/G5_PROOF.md), [marked moves](proofs/G5_LOCAL.md) and [the five-node example without Mix](proofs/MIXFREE.md)
- [Compound identity and full LK](proofs/G5_FULL.md) and [the obstruction to finite presentations by transport](proofs/G5_OBSTRUCTION.md)

## Check or extend a result

- [Verification and source map](verification.md) locates the Lean code and axiom audits.
- [Experiments](experiments.md) explains how to reproduce bounded searches and what they establish.
- [Article guide](../../../articles/classical-propositional/README.md) gives the LaTeX commands and links to the reference review.
- [Open questions](../../../OPEN_QUESTIONS.md) collects the unresolved problems and the current evidence.
