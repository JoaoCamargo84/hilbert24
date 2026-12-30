# Verification record

[Project](../README.md) · [Build and subject audits](../docs/shared/verification.md) · [Challenge.lean](Challenge.lean) · [comparator.json](../comparator.json) · [Linux workflow](../.github/workflows/verify.yml)

A successful build checks the Lean development. Comparing a candidate with a reviewed revision asks a second question. Did the statement, including the definitions it uses, stay the same?

## Scope

The [reference file](Challenge.lean) spells out eleven signatures. Each is checked against an existing proof. The [configuration](../comparator.json) selects the original theorems by name. The solution module is [Logics.Classical.Propositional](../Logics/Classical/Propositional.lean). There are no definition holes. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Claim | Declaration |
|---|---|
| [Hughes’s theorem](../docs/classical/propositional/hughes-theorem.md) | `PWS.soundness_and_completeness` |
| [Full LK proof identity](../docs/classical/propositional/proof-identity.md) | `PWS.LKStar.Unified.full_identity` |
| [Identity with units](../docs/classical/propositional/units.md) | `PWS.LKStar.Units.Unified.full_identity` |
| [Recognition for ordinary full LK](../docs/classical/propositional/image.md) | `PWS.LKStar.Image.full_image_iff` |
| [Invariance of atomic composition](../docs/classical/propositional/cut-elimination.md) | `PWS.LKStar.Atomic.compose_congr` |
| [Existence of a compound cut result](../docs/classical/propositional/cut-elimination.md) | `PWS.LKStar.Compound.elimination` |
| [Mix-free agreement](../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG12A3.lean) | `PWS.LKStar.G12.a3` |
| [Mix-free contact](../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG12A4.lean) | `PWS.LKStar.G12.a4` |
| [Least presenting subfamily in the specified Mix-free family](../docs/classical/propositional/finite-families.md) | `PWS.LKStar.Syn.mixless_least` |
| [Exact Mix-free LK*W minimum](../docs/classical/propositional/shortest.md) | `PWS.LKStar.Shortest.DP.weak_mixfree_minimum` |
| [Exact full LK minimum for either Mix policy](../docs/classical/propositional/shortest.md) | `PWS.LKStar.Shortest.DP.full_minimum` |

Both minimum statements characterize when the solver returns `some n`. They do not assert that every input has a representative. The subfamily bound concerns the specified 43 schemes. For other results and remaining problems see the [propositional audits](../docs/classical/propositional/verification.md) and [open questions](../OPEN_QUESTIONS.md).

## Local checks

Run these commands from a trusted checkout with the pinned toolchain.

```sh
lake build
python -B verification/audit.py
```

[The audit](audit.py) builds `Challenge`, asks Lean for the axiom dependencies of every configured theorem and rejects missing results or additional axioms. It uses only the Python standard library. Building `Challenge` separately keeps the reference out of the public imports.

## Compare two revisions

Use a Linux host with Bubblewrap and the [pinned Lake version](https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/). Choose the reviewed commit independently of the candidate. The checkout containing that commit supplies the toolchain, configuration, reference statements, definitions and proofs. Use a fresh file outside both checkouts for the export.

From the reviewed checkout, with the proposed revision in a sibling directory named `candidate`, run the following commands.

```sh
reference="$(pwd)"
candidate="$(cd ../candidate && pwd)"
output="$(mktemp -d)"
git rev-parse HEAD
lake exe cache get
python3 -B verification/audit.py --export "$output/reference.ndjson"
lake_bin="$(elan which lake)"
cd "$candidate"
git rev-parse HEAD
"$lake_bin" comparator --config="$reference/comparator.json" \
  --challenge-from-export="$output/reference.ndjson"
```

The audit prints the SHA-256 digest of the reference file. Record both commits, the digest, toolchain and command outcome together. The export includes the kernel primitives required by Lean 4.36.0. Review the export list against Lake’s `compareIt` when upgrading Lean. Treat an export as trusted only when its provenance is known. A plain `lake comparator` in a single checkout uses that checkout for both sides, so changing a shared definition can go unnoticed.

## Automation and evidence

| Check | When it runs | What success establishes |
|---|---|---|
| `lake build` and the reference audit | Pushes to main or master, pull requests, manual runs and published releases | The public imports and the written signatures elaborate, and the selected names pass the axiom audit. |
| `lake check` | Ordinary runs | Lake replays the default targets and checks axiom use. |
| `lake comparator` with an external reference | Pushes to main or master, pull requests, manual runs and published releases | The 11 named theorems pass comparison with the PR base commit, a manually selected reference or the pinned reviewed baseline (`2dd9031`), and their proofs pass kernel checking. |
| `lake check --paranoid` | Published releases | Lake also requires the bundled external checkers to accept the export. |

The first revision containing this configuration needs a human review of the theorem statements and underlying definitions. A base revision without this configuration cannot supply the reference. The [Linux workflow](../.github/workflows/verify.yml) pins `2dd9031783f1a0ff33930c0a258c7c35d2dd35df8d776b81b2d3a30751bc4140` as the default reviewed baseline for pushes, published releases and manual runs, and uses the base commit on pull requests; supply another commit or tag in the manual workflow to compare against a different reviewed revision. A workflow definition alone supplies no evidence of a successful run.

### Local validation of the layout change

The Windows verification build completed all 5,422 jobs with Lean 4.36.0. It used a separate copy of the same Lean sources and Lake configuration, with the pinned dependency commits resolved from local caches. The import audit, all eleven axiom reports and 162 Python tests passed. All 24 public, legacy and challenge imports also loaded together in the working checkout.

The pre-move `ProofsWithoutSyntax` export, the `Challenge` export and the new `Logics.Classical.Propositional` export for these targets had the same SHA-256 digest. The three files were byte-identical. Lake’s `compareAt` and `checkAxioms` functions accepted the pre-move and post-move exports in a local Lean run. The local `leanchecker-paranoid --from-export` run accepted the same data.

```text
fea9d44e85863c4ce4872e6bd0f851c67447c6e83ceeb1a420192a76c4deaa77
```

This records a check of the move using local artifacts. Sandboxed `lake check`, `lake comparator` and release replay still require a Linux run.

## Adding a result

1. Before starting a proof, write down the exact quantified statement, definitions and conventions for the logic. For an open problem, link the proposal from [open questions](../OPEN_QUESTIONS.md).
2. Review the statement and its dependencies separately from the proof. Keep the original statement available for review if a correction becomes necessary.
3. Once the theorem is checked, add its signature to the reference module and its qualified name to the configuration and table. For a new logic, give the challenge a matching public solution module.
4. Run the local audit and review the baseline change. Update the pinned reference commit in the [Linux workflow](../.github/workflows/verify.yml) once the new baseline is reviewed so later comparisons use that revision. The comparison checks preservation of a formal statement. Its correspondence with the paper still requires mathematical review.
