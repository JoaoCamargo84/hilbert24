# Repository architecture

One Lake package pins the toolchain for all logics. The package keeps the historical name `ProofsWithoutSyntax` so existing package references continue to resolve. [lakefile.toml](../../lakefile.toml) assigns each library a source root. The [Logics tree](../../Logics/README.md) holds the mathematics. [Hilbert24](../../compat/Hilbert24.lean) is the default build target and imports [Logics](../../Logics.lean).

The propositional library has `srcDir = "Logics/Classical/Propositional"`. For example, `import ProofsWithoutSyntax.Main` loads [Main.lean](../../Logics/Classical/Propositional/ProofsWithoutSyntax/Main.lean). Keep the short module name inside this library. Prefixing it with the physical path would give the same file a second Lean module name.

The [compatibility modules](../../compat/Hilbert24/) forward older `Hilbert24.Classical.…` imports to their `Logics.Classical.…` equivalents. Put new mathematics in `Logics/`. The optional [Challenge](../../verification/Challenge.lean) library checks reference statements separately from the default imports.

## Import only what the task needs

| Import | Contents |
|---|---|
| `Logics` or `Hilbert24` | All current public entry points |
| `Logics.Classical.Propositional` | Complete existing development, with the original `PWS` namespaces |
| `Logics.Classical.Propositional.Hughes` | [Graph semantics and the main theorem](../../Logics/Classical/Propositional/Hughes.lean) |
| `Logics.Classical.Propositional.SequentCalculi` | [Selected sequent calculi](../../Logics/Classical/Propositional/SequentCalculi.lean) and their dependencies |
| `Logics.Classical.FirstOrder` | [First-order design](../../Logics/Classical/FirstOrder.lean), currently a documentation-only syntax import tree |
| `ProofsWithoutSyntax` | The [original umbrella module](../../Logics/Classical/Propositional/ProofsWithoutSyntax.lean) |

For example, a file about propositional validity can import just the Hughes entry point.

```lean
import Logics.Classical.Propositional.Hughes

#check PWS.soundness_and_completeness
```

## Dependency boundaries

1. A logic owns its formulas, inference rules, occurrence convention, graph translation and proof equality. A first-order syntax file can build without the propositional classification.
2. Put an embedding or a comparison in [Comparisons](../../Logics/Comparisons/README.md). That file can import both languages. Neither language should need to import the comparison.
3. Extract a [shared definition](../../Logics/Shared/README.md) once two developments require the same hypotheses. Keep its statement independent of the two applications. Test both clients before replacing the original imports.
4. The public root imports completed entry points and the first-order design. A successful build of a planning module checks its dependencies only.

## Where to put a change

| Material | Classical propositional | Classical first-order |
|---|---|---|
| Lean | [Existing sources](../../Logics/Classical/Propositional/ProofsWithoutSyntax/) and [new entry points](../../Logics/Classical/Propositional/) | [First-order sources](../../Logics/Classical/FirstOrder/) |
| Guides | [Current results](../classical/propositional/README.md) | [Plan](../classical/first-order/README.md) |
| Article | [Paper and index](../../articles/classical-propositional/README.md) | [Article outline](../../articles/classical-first-order/README.md) |
| Programs | [Reproduction guide](../classical/propositional/experiments.md) | [Experiment design](../../scripts/classical_first_order/README.md) |

The [shared verification guide](verification.md) covers all logics. Record unresolved mathematics once in [OPEN_QUESTIONS.md](../../OPEN_QUESTIONS.md). Local drafts and past worktrees belong in the ignored `unfinished/` directory.

## Where to start a new logic

Use the [logic directory](../logics.md) to find the source note before adding a module. The family guides distinguish logics with similar names. For example, [classical CD](../../Logics/Modal/Classical/CD/README.md) and [constructive CD](../../Logics/Modal/Constructive/CD/README.md) have separate paths. KT4 and S4 name the same entry.

A directory with a README reserves a source location. It does not create a Lean target. The notes give the paper and a small comparison to test. When a development starts, use its actual rule set to decide which definitions can be shared. Add a buildable module when there is Lean work, a script directory for reproducible experiments and an article directory when a manuscript is planned.

## Moving from the earlier layout

The original Lean imports, declaration names and theorem statements remain usable. Some source comments and generated file headers preserve historical program paths. Translate them with the table below.

| Earlier location | Current location |
|---|---|
| `Hilbert24/` | [Logics/](../../Logics/README.md) |
| `ProofsWithoutSyntax/` | [Propositional implementation](../../Logics/Classical/Propositional/ProofsWithoutSyntax/) |
| `article/` | [articles/classical-propositional/](../../articles/classical-propositional/) |
| `docs/` topic pages, including `proofs/` | [docs/classical/propositional/](../classical/propositional/) |
| `scripts/` propositional programs and audits | [scripts/classical_propositional/](../../scripts/classical_propositional/) |
| `scripts/check_docs.py` | [Unchanged](../../scripts/check_docs.py) |

For Python module invocations, change `scripts.check_g4` to `scripts.classical_propositional.check_g4`, for example. Code that generates a checked-in Lean example must reproduce the original text, including its provenance comment.

A future physical migration of a Lean module should preserve the old import through a small forwarding module. Test all dependants and the article index before moving another group.
