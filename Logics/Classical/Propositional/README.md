# Classical propositional Lean sources

[Guide to the mathematics](../../../docs/classical/propositional/README.md) · [Article](../../../articles/classical-propositional/README.md) · [Other logics](../../README.md)

[Propositional.lean](../Propositional.lean) imports the whole development. [Hughes.lean](Hughes.lean) and [SequentCalculi.lean](SequentCalculi.lean) are smaller starting points. The full [ProofsWithoutSyntax](ProofsWithoutSyntax.lean) import and its [source directory](ProofsWithoutSyntax/) live together here. The module names below work directly in Lean.

| Start here | Module under `ProofsWithoutSyntax` |
|---|---|
| [Soundness and completeness](ProofsWithoutSyntax/Main.lean) | `Main` |
| [Unified proof identity](ProofsWithoutSyntax/LKStarG10Entry.lean) | `LKStarG10Entry` |
| [Recognition](ProofsWithoutSyntax/LKStarG6Image.lean) | `LKStarG6Image` |
| [Compound cuts](ProofsWithoutSyntax/LKStarCompoundImage.lean) | `LKStarCompoundImage` |
| [Local schemes](ProofsWithoutSyntax/LKStarG13TinyFamily.lean) | `LKStarG13TinyFamily` |
| [Shortest representatives](ProofsWithoutSyntax/LKStarShortestAnswer.lean) | `LKStarShortestAnswer` |

For example, a file using only Hughes’s theorem can begin with the following import.

```lean
import ProofsWithoutSyntax.Main

#check PWS.soundness_and_completeness
```

See the [reference statements](../../../verification/Challenge.lean) for the precise hypotheses of selected results.
