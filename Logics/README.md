# Lean sources by logic

[Project](../README.md) · [Logic directory and papers](../docs/logics.md) · [Import rules](../docs/shared/architecture.md)

Start with the smallest import that contains your subject.

| Subject | Source | Lean import |
|---|---|---|
| Classical propositional logic | [Source map](Classical/Propositional/README.md) | `Logics.Classical.Propositional` |
| Classical first-order logic | [Syntax plan](Classical/FirstOrder.lean) | `Logics.Classical.FirstOrder` |
| All current entry points | [Logics.lean](../Logics.lean) | `Logics` |

The first-order modules currently carry design notes. The [logic directory](../docs/logics.md) lists the other systems, their papers and reserved source locations. A folder containing only a README has no Lean target.

Use [Shared](Shared/README.md) for definitions used by more than one logic and [Comparisons](Comparisons/README.md) for maps between them. Existing clients can continue to use `import Hilbert24`.
