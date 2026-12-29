# Models for the timing of garbage collection

These exploratory programs investigate [the timing question](../../../OPEN_QUESTIONS.md#1-does-the-time-of-garbage-collection-always-matter). The reproducible checks are in [check_g13.py](../check_g13.py) and [test_g13.py](../test_g13.py). A finite search can supply examples. The universal question needs a proof.

The C++ programs use the *piece model*: a projected proof is replaced by its minimal lifting parts, and a part is described by the leaves of the cut
formula that it touches. A tight run in this model need not be realizable by actual sequent proofs. The seven-leaf example below tests the model. It does not establish equality of the two result sets.

With GNU C++ installed, run from the repository root in PowerShell.

```powershell
g++ -std=c++17 -O2 -o "$env:TEMP/hilbert24-eval.exe" scripts/classical_propositional/g13_lab/eval.cpp
Get-Content scripts/classical_propositional/g13_lab/h7.txt | & "$env:TEMP/hilbert24-eval.exe" 1
```

The supplied input prints `families ok` on the first line and `energy 0.000000` on the last. The first checks the family in the model. The second means that this specified run is tight. Neither checks maximality.

| File | Contents |
|---|---|
| `core.h` | The test for tightness, exact in the model. `energy()` is 0 exactly when the run is tight |
| `eval.cpp` | `eval 1 < h7.txt` evaluates the run in the file. `eval 1 seed seconds < file` searches the runs of a family. With `SHARE=1` in the environment all parts over a leaf share one link |
| `h7.txt` | The seven-leaf family with a tight run |
| `ann.cpp` | `ann n seed seconds maxpieces period`: annealing over formulas, families and runs |
| `annm.cpp` | The same with two more arguments, `mode share`. Mode 1 opens all connectives before the first leaf, mode 2 allows one exposed connective at a leaf |
| `cf.cpp` | `cf m seed seconds maxpieces period`: necessary conditions only, for connectives-first runs with shared links. A line `ZERO` would be a candidate for `eval` |
| `sets2.cpp`, `glue3.cpp` | The counting route and the gluing of small cases. Both assume more about the links than is justified, see the [limits of the model](../../../OPEN_QUESTIONS.md#1-does-the-time-of-garbage-collection-always-matter) |
| `bounds.py` | Largest number of early runs against the growth of the copies, for 3 to 10 leaves |
| `real.py` | Builds real Mix-free proofs from derivations, for `scripts/classical_propositional/hughes_cut.py` |
| `two_leaves.py` | All eight runs of the smallest cut on 1 ∨ 2, with the real procedure |

A family is a text file. The first line is the formula in prefix notation, with numbers for the leaves. `X 4 5` is a part of P that touches the leaves 4
and 5, `X 1~2` is a link between two leaves, and `Y` stands for Q. The optional line `run` lists the steps, each written as the leaves below the cut.
