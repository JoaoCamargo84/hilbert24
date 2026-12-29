# Hilbert24

**When do two derivations count as the same proof? How short can a proof in that class be?** Hilbert24 studies both questions in Lean 4, one calculus at a time.

[Read the propositional article](articles/classical-propositional/main.pdf) · [Browse the guides](docs/README.md) · [Open questions](OPEN_QUESTIONS.md) · [Check the project](docs/shared/verification.md) · [Verification record](verification/README.md)

## Choose a logic

Browse the [Lean sources](Logics/README.md) by logic. The [logic directory](docs/logics.md) maps Hughes’s combinatorial proofs, work by his collaborators and related proof-net systems to their sources. Each new folder gives a first example to investigate. Classical first-order logic remains the next development.

| Logic | What you can read or run today | Lean |
|---|---|---|
| [Classical propositional](docs/classical/propositional/README.md) | Formal theorems on proof identity, recognition, cuts and shortest representatives. A [paper](articles/classical-propositional/README.md) and [experiments](docs/classical/propositional/experiments.md) accompany the proofs. | [Full development](Logics/Classical/Propositional.lean) |
| [Classical first-order](docs/classical/first-order/README.md) | Proposed foundations, a reading guide and a research plan for comparing witnesses. | [Imports and design notes only](Logics/Classical/FirstOrder.lean) |
| [Intuitionistic](docs/intuitionistic/README.md) | Future work on propositional proofs and a later first-order extension. | No formal development yet. |

## Other logics in the literature

| Guide | Systems covered |
|---|---|
| [Modal logic](docs/modal/README.md) | The S4 tesseract, S5, and constructive CK and CD |
| [Structural restrictions](docs/substructural/README.md) | Affine logic, relevance with and without mingle, and entailment |
| [Linear logic](docs/linear/README.md) | Multiplicative, additive, exponential, first-order and intuitionistic fragments |
| [Related systems](docs/related/README.md) | Pomset logic, BV, PiL, graph calculi, simply typed terms and System F |

These guides describe work in the literature and possible comparisons. No Lean results for these systems are claimed here.

## A result you can check

Fix a sequent, including the positions of repeated formulas. For the calculi in the [classification theorem](docs/classical/propositional/proof-identity.md), two cut-free derivations have isomorphic combinatorial proofs exactly when the specified moves connect them. A [recognition test](docs/classical/propositional/image.md) tells which graphs occur. The development includes a vibeproven Lean 4 + Mathlib formalization of Hughes’s *Proofs without syntax*.

For example, start with two independent axiom links over $p,\neg p,q,\neg q$. With Mix the two axioms and one Mix give a shortest proof. In the unit-free calculus with weakening and without Mix, this graph has no proof.

Add an unused formula $A\land B$. Weaken one axiom by $A$ and the other by $B$, then introduce the conjunction. The two links survive. The new root carries no vertex. The resulting proof takes five steps without Mix. With Mix the minimum is four. See [shortest representatives](docs/classical/propositional/shortest.md).

## The next question

For $\exists x\,(P(x)\lor\neg P(x))$, one derivation can choose $a$ and another $b$. Both conclude the same formula. Which features of that choice should a proof remember? The [first-order plan](docs/classical/first-order/identity.md) separates explicit witnesses from the dependencies required by the graph.

## Build

With [Lean and Lake](https://lean-lang.org/) installed, run from the repository root.

```sh
lake exe cache get
lake build
```

The project pins Lean and Mathlib to 4.36.0. The default [Hilbert24](compat/Hilbert24.lean) target imports [Logics](Logics.lean). The [propositional sources](Logics/Classical/Propositional/README.md) live together under `Logics/Classical/Propositional/`. Both `import Hilbert24` and `import ProofsWithoutSyntax` still work, with the same `PWS` declaration names. Python is optional. The build needs no local copies of the cited papers.

See the [repository layout](docs/shared/architecture.md) for narrower imports, [articles](articles/README.md) for the manuscripts and [contributor guide](AGENTS.md) for verification rules.
