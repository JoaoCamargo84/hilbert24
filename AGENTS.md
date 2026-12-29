# Working on proof identity

Begin with [the project overview](README.md) and the [subject index](docs/README.md). [Open questions](OPEN_QUESTIONS.md) records the current research problems, partial arguments and experiments. Read the relevant definitions and theorem signatures before proposing a change.

## Where work belongs

- Read the [layout and import rules](docs/shared/architecture.md). Put new mathematics under `Logics/`. The public imports are `Logics` and `Hilbert24`. Keep existing `ProofsWithoutSyntax` imports and `PWS` declarations usable.
- Use the [classical propositional guides](docs/classical/propositional/README.md) for the existing theorems. For new first-order work begin with the [scope and milestones](docs/classical/first-order/README.md). Keep calculations that compare two logics in `Logics/Comparisons/`.
- A plan, an import that builds and a theorem in the literature each give different information. Require a checked Lean declaration before labelling a result formalized.

## Mathematical conventions

- Compare proofs over the same conclusion. Preserve the map to individual literal occurrences, including repeated formulas. State the calculus, the policy for Mix and constants, and any restrictions on intermediate proofs.
- In the existing propositional development, Lean addresses grow by prepending digits. A connective at `x` takes inputs `0::x` and `1::x`. A contraction takes copies `2::x` and `3::x`. Python occurrence identifiers abstract away this transport.
- For first-order experiments record the signature, term language, free parameters, binder convention, witness data and the policy on renaming. State whether an equality fixes the same end occurrences. Separate logical truth and falsity from individual constants.
- Keep the complete drawing distinct from the graph after garbage collection. Check the hypotheses under which a comparison or normalization preserves the quantity being studied.
- State whether a result is a Lean theorem, an argument on paper or a bounded observation. Give the exact hypotheses of a counterexample and identify the claim it refutes.

## Change and check

1. Work from the directory containing `lakefile.toml`. Preserve other contributors’ changes. Use UTF-8 for Lean and Markdown.
2. During iteration run `lake build` followed by the module name, for example `lake build Logics.Classical.FirstOrder`. For an integrated result run `lake build` and the applicable [audits](docs/shared/verification.md).
3. Do not introduce `sorry`, `admit`, `native_decide` or new axioms. Check concrete decisions with `decide +kernel`. Audit new main theorems with `#print axioms`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Run at most two memory-intensive evaluation modules at once.
4. Keep the original mathematical statement and regression tests intact. Document a necessary correction explicitly. A failed strategy or an unsuccessful bounded search leaves the theorem undecided.
5. For Python work use the [experiment guide](docs/classical/propositional/experiments.md). Record the bounds and seed. Check the fixed conclusion, permitted rules and graph isomorphism of witnesses. For LK\*W use literal axioms and `any_c=False`. Full LK also permits compound identity and contraction on disjunctions.

For a new headline result, agree on the exact statement and its definitions before proving it. Follow the [reference procedure](verification/README.md) when adding a Comparator target. Use an independently reviewed revision for the challenge.

## Documentation

Update the relevant topic guide, with Lean names and source links. Link new guides from the relevant logic index and new logics from [docs/README.md](docs/README.md). Use the ignored `unfinished/` directory for local drafts and experiments. Keep outstanding questions in [OPEN_QUESTIONS.md](OPEN_QUESTIONS.md). When a question is settled, move its result, proof references and limitations to the topic guide. Keep each article, its Lean index and its PDF consistent when a claim changes. Run `python -B scripts/check_docs.py` after changes to documentation.
