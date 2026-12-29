# Repository architecture

One Lake package pins the toolchain for all logics. The package keeps the historical name `ProofsWithoutSyntax` so existing package references continue to resolve. [lakefile.toml](../../lakefile.toml) declares two Lean libraries. The default library is [Hilbert24](../../Hilbert24.lean).

## Import only what the task needs

| Import | Contents |
|---|---|
| `Hilbert24` | All current public entry points |
| `Hilbert24.Classical.Propositional` | Complete existing development, with the original `PWS` namespaces |
| `Hilbert24.Classical.Propositional.Hughes` | [Graph semantics and the main theorem](../../Hilbert24/Classical/Propositional/Hughes.lean) |
| `Hilbert24.Classical.Propositional.SequentCalculi` | [Selected sequent calculi](../../Hilbert24/Classical/Propositional/SequentCalculi.lean) and their dependencies |
| `Hilbert24.Classical.FirstOrder` | [First-order design](../../Hilbert24/Classical/FirstOrder.lean), currently a documentation-only syntax import tree |
| `ProofsWithoutSyntax` | The [original umbrella module](../../ProofsWithoutSyntax.lean) |

For example, a file about propositional validity can import just the Hughes entry point.

```lean
import Hilbert24.Classical.Propositional.Hughes

#check PWS.soundness_and_completeness
```

## Dependency boundaries

1. A logic owns its formulas, inference rules, occurrence convention, graph translation and proof equality. A first-order syntax file can build without the propositional classification.
2. Put an embedding or a comparison in [Comparisons](../../Hilbert24/Comparisons/README.md). That file can import both languages. Neither language should need to import the comparison.
3. Extract a [shared definition](../../Hilbert24/Shared/README.md) once two developments require the same hypotheses. Keep its statement independent of the two applications. Test both clients before replacing the original imports.
4. The public root imports completed entry points and the first-order design. A successful build of a planning module checks its dependencies only.

## Where to put a change

| Material | Classical propositional | Classical first-order |
|---|---|---|
| Lean | [Existing sources](../../ProofsWithoutSyntax/) and [new entry points](../../Hilbert24/Classical/Propositional/) | [First-order sources](../../Hilbert24/Classical/FirstOrder/) |
| Guides | [Current results](../classical/propositional/README.md) | [Plan](../classical/first-order/README.md) |
| Article | [Paper and index](../../articles/classical-propositional/README.md) | [Article outline](../../articles/classical-first-order/README.md) |
| Programs | [Reproduction guide](../classical/propositional/experiments.md) | [Experiment design](../../scripts/classical_first_order/README.md) |

The [shared verification guide](verification.md) covers all logics. Record unresolved mathematics once in [OPEN_QUESTIONS.md](../../OPEN_QUESTIONS.md). Local drafts and past worktrees belong in the ignored `unfinished/` directory.

## Moving from the earlier layout

The propositional baseline is commit `3c36008`. All original Lean module paths, declaration names and theorem statements remain in place. Some source comments and generated file headers preserve historical program paths. Translate them with the table below.

| Earlier location | Current location |
|---|---|
| `article/` | [articles/classical-propositional/](../../articles/classical-propositional/) |
| `docs/` topic pages, including `proofs/` | [docs/classical/propositional/](../classical/propositional/) |
| `scripts/` propositional programs and audits | [scripts/classical_propositional/](../../scripts/classical_propositional/) |
| `scripts/check_docs.py` | [Unchanged](../../scripts/check_docs.py) |

For Python module invocations, change `scripts.check_g4` to `scripts.classical_propositional.check_g4`, for example. Code that generates a checked-in Lean example must reproduce the original text, including its provenance comment.

A future physical migration of a Lean module should preserve the old import through a small forwarding module. Test all dependants and the article index before moving another group.
