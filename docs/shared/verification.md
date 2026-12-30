# Checking the repository

[Architecture](architecture.md) · [Propositional source map](../classical/propositional/verification.md) · [First-order plan](../classical/first-order/README.md)

Run from the directory containing [lakefile.toml](../../lakefile.toml). Lean and Mathlib are pinned to 4.36.0. Python checks use the standard library and require Python 3.10 or newer. Leave Python assertions enabled.

## Build and import

```sh
lake exe cache get
lake build
lake env lean scripts/shared/audit_imports.lean
```

The [import audit](../../scripts/shared/audit_imports.lean) checks representative names through `import Hilbert24`. For a narrower build use one of the following commands.

```sh
lake build Logics.Classical.Propositional
lake build Logics.Classical.FirstOrder
lake build ProofsWithoutSyntax
```

The first and last expose the existing propositional declarations. The first-order target currently checks only the dependency order of the design files. It supplies no evidence about a first-order theorem.

## Structure and tests

```sh
python -B scripts/check_docs.py
python -B scripts/shared/check_layout.py
python -B -m unittest discover scripts
```

The [documentation checker](../../scripts/check_docs.py) verifies links, headings, table widths and reachability from the main guides. The [layout checker](../../scripts/shared/check_layout.py) checks the direct project imports of new modules, including independence of the first-order branch. The Lean build checks the modules themselves. The Python tests include comparisons with generated Lean text.

## Reference theorems and independent replay

The [verification record](../../verification/README.md) gives the exact scope and commands for each check. To check the written signatures and fail on an unapproved axiom, run the following command on any supported platform.

```sh
python -B verification/audit.py
```

On Linux with Bubblewrap, `lake check` replays the default targets. For a comparison across revisions, export the challenge from a reviewed checkout and supply that file and its configuration to `lake comparator` in the candidate checkout. The [workflow](../../.github/workflows/verify.yml) runs this comparison against the base commit on pull requests and against the pinned reviewed baseline (or a manually specified reference) on pushes, releases and manual runs. Keep the reference outside the candidate checkout.

## Classical propositional results

```sh
lake env lean scripts/classical_propositional/audit_g12.lean
lake env lean scripts/classical_propositional/audit_g13.lean
lake env lean scripts/classical_propositional/audit_shortest.lean
python -B articles/classical-propositional/check_names.py
python -B scripts/classical_propositional/check_g12.py
python -B scripts/classical_propositional/check_g13.py
python -B scripts/classical_propositional/check_shortest.py
```

Check axiom reports for unexpected dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The [article checker](../../articles/classical-propositional/check_names.py) resolves the names printed in Appendix B. The [experiments](../classical/propositional/experiments.md) have stated bounds. Run large suites separately and limit memory-intensive Lean evaluation modules to two at a time.

## Recording future results

For a new theorem, record the logic, exact hypotheses, declaration, source module, build command and axiom report. Link any reference definition and identify changes of convention. If an experiment motivates the claim, retain the input, seed, limits and reproducible command. When a question is settled, put the result in its topic guide and update [open questions](../../OPEN_QUESTIONS.md).
