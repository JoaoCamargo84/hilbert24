# Experiments and audits

Run commands from the repository root with Python 3.10 or later. Use the pinned Lean toolchain for the audits. The existing programs are grouped by the logic they investigate.

| Area | Entry point |
|---|---|
| Classical propositional | [Programs and audits](classical_propositional/) · [Experiments](../docs/classical/propositional/experiments.md) · [Lean source map](../docs/classical/propositional/verification.md) |
| Classical first-order | [Proposed tests](classical_first_order/README.md). No first-order experiment has been run. |
| Shared | [Check documentation](check_docs.py) · [Check entry points](shared/check_layout.py) |

```sh
python -B scripts/check_docs.py
python -B scripts/shared/check_layout.py
python -B -m unittest discover scripts
```

Discovery runs the regression suite. The longer [collection experiments](classical_propositional/g12_lab/README.md) and [scheme experiments](classical_propositional/g13_lab/README.md) have separate instructions. Run the larger suites one at a time and keep assertions enabled.

See [verification](../docs/shared/verification.md) for the Lean and article checks. When adding a logic, provide examples with expected observations, document the bounds and keep the distinction between a search and a proof visible.
