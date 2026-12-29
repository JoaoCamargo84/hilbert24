# Hilbert24

**When do two derivations count as the same proof? How short can a proof in that class be?** Hilbert24 studies both questions in Lean 4, one calculus at a time.

[Read the propositional article](articles/classical-propositional/main.pdf) · [Browse the guides](docs/README.md) · [Open questions](OPEN_QUESTIONS.md) · [Check the project](docs/shared/verification.md)

## Choose a logic

| Logic | What you can read or run today | Lean |
|---|---|---|
| [Classical propositional](docs/classical/propositional/README.md) | Formal theorems on proof identity, recognition, cuts and shortest representatives. A [paper](articles/classical-propositional/README.md) and [experiments](docs/classical/propositional/experiments.md) accompany the proofs. | [Full development](Hilbert24/Classical/Propositional.lean) |
| [Classical first-order](docs/classical/first-order/README.md) | Proposed foundations, a reading guide and a research plan for comparing witnesses. | [Imports and design notes only](Hilbert24/Classical/FirstOrder.lean) |
| [Intuitionistic](docs/intuitionistic/README.md) | Future work on propositional proofs and a later first-order extension. | No formal development yet. |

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

The project pins Lean and Mathlib to 4.36.0. The default [Hilbert24](Hilbert24.lean) target imports both classical branches. Existing `import ProofsWithoutSyntax` statements and `PWS` names remain valid. Python is optional. The build needs no local copies of the cited papers.

See the [repository layout](docs/shared/architecture.md) for narrower imports, [articles](articles/README.md) for the manuscripts and [contributor guide](AGENTS.md) for verification rules.
