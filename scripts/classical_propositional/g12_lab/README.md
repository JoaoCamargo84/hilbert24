# Tests of agreement, overlap and collection time

These exploratory programs investigate [the timing question](../../../OPEN_QUESTIONS.md#1-does-the-time-of-garbage-collection-always-matter). The reproducible checks are in [check_g12.py](../check_g12.py) and [test_g12.py](../test_g12.py). A finite search can supply examples. The universal question needs a proof.

Run them from this folder, for example `python -B keep3.py 150`. Most take a number of
seconds or a number of cuts per worker and use 8 processes. The seeds are fixed, but runs that
stop after a number of seconds give counts that depend on the speed of the machine. `_paths.py`
puts `scripts/classical_propositional/` on the import path, for `hughes_cut`, `check_g8h`, `check_g8k` and `check_g12`.

## Libraries

| File | Contents |
|---|---|
| `fast.py` | A fast model of Hughes's states. Tokens `2i`, `2i+1` are mates; `loc` gives root and path, `adj` bit masks. `frm` converts a `hughes_cut.State`. `alive(s)` is the hub, `alive(s, cutsfree=s.cuts)` the free hub Φ, in which the top conjunctions of the pending cuts impose nothing. `literal`, `compound`, `step`, `moves`, `size` |
| `bis.py` | The late and the early state together: flags `e[i]` mark the links of the late state that lie in the early state. `lstep` is a late step that carries the flags, `early` takes the hub of the flagged part, `quotient` merges bisimilar links. `LASTREPS` gives the representatives of the last quotient |
| `gen.py` | Proof constructors `ax`, `tensor`, `par`, `weak`, `ctr`, `encode`, and `grow` |
| `gen2.py`, `real.py`, `ordind.py` | Random Mix-free proofs over a random formula, built from strategy trees (`gen2.formula`, `gen2.sample`). `ordind.usable` is the valuation description of the usable pieces of an abstract family |
| `chi.py`, `conn.py` | Links minus components at conjunctions of results |

## Strictness in a pair of runs

The comparison follows an early and a late run with the same choices. The free hub of the late state ignores the constraints at pending conjunctions. A pair is *strict* if that hub contains a link outside the early state. These scripts test three proposed implications. L1 asks whether a compound step preserves strictness. L2 asks the same about a literal step used by both sides. L3 asks whether the first such literal step creates strictness. The labels identify hypotheses under test.

| File | What it tests |
|---|---|
| `keep.py`, `keep2.py`, `keep3.py` | L1 and L2: compound steps and literal steps with both sides keep the pair strict. `keep2` splits literal steps by the sides present at the cut |
| `create.py` | L3: the first literal step with both sides makes the pair strict |
| `allboth.py` | Runs whose literal steps have both sides or neither end strict |
| `every.py` | Two-sided inputs are strict at every step after the first literal step |
| `last.py` | The last step: the free hub K of the late state against the early state |
| `kinds.py` | Strictness by a larger late hub, by a free link outside the late hub, or both |
| `pumped.py` | Pairs with a lifting part that has no edge to the early state |
| `witness.py`, `origin.py` | The links that witness strictness after a step, by origin |
| `split.py`, `split2.py` | Free hubs of B ∪ H and B ∪ G at a literal step |
| `margin.py`, `single.py` | Steps with a single class of witnesses, and the shape of that witness |
| `mixed.py` | Prints a step whose witness needs the mates of both a host and a guest |
| `nearmiss.py`, `nearmiss2.py` | How often witnesses lie on such cycles, and whether the input contracts a leaf |

## Size bounds, support and maximality

Run the following files with `python -B` from this directory. They fix the numbers of draws. The [status of the timing question](../../../OPEN_QUESTIONS.md#what-is-proved) separates the Lean results from the proposed arguments.

| File | Question |
|---|---|
| `outer.py` | Size bounds, maximality, disjoint copies and pumping without taking a quotient |
| `valued.py` | Can one keep a witness after choosing a side at each cut? Check the copy of an early part missing a literal. |
| `pure.py`, `pure_cases.py` | Can one use a constant side? Which literal steps require a different witness? |
| `disjoint.py`, `shared_support.py` | Can the witness be supported independently of the early links? |
| `first_gate.py` | Missing support on removing one polarity before the first active literal |
| `second.py`, `reserve.py` | A discrepancy at the first or second step, and the projection at the untouched child |
| `rigid.py` | Required port links in projections at the first step |
| `switches.py`, `resolve.py` | Simultaneous choices at all pending conjunctions, nonempty resolutions and compound splits |
| `host_only.py`, `last_host.py` | Literal steps with only early hosts and no extra support avoiding the cut |
| `blend.py` | Literal survival for each choice, by avoidance, fusion or copying |
| `all_siblings.py`, `prefix.py` | Resolutions at the untouched child and matched prefixes with a loss |
| `obstruction.py` | Search for the local conditions of `Block` and classify the resulting choices |
| `sizes.py`, `weight_check.py` | Multiplicity on the bisimulation quotient and agreement of counts with direct evaluation |
| `every_clause.py 200` | For which choices is a late-only witness present? |
| `pre_second.py`, `guard.py` | Which clauses force both sides and can a bypass be excluded at every observed block? |
| `arbitrary_cover.py`, `cover_shape.py` | Coverage with arbitrary transversals, and which assignments can lack an extra link |
| `paint.py`, `palette.py`, `fixed_paint.py`, `fixed_raw.py` | Marks on equivalent copies and support confined to fixed roots after a first active literal |
| `sieve.py` | Repeatedly delete marks and occurrences without an opposite at the same pending leaf or without context support |
| `bridge_support.py`, `bridge_cover.py`, `bridge_direct.py` | Test the sieve and coverage after two active literal steps on the seven-leaf example, including an uncompressed check |
| `solo.py` | Can a block fuse with a part supported on the context and a single literal? |
| `each_side.py`, `bridge_hosts.py` | Test whether each active side survives some simultaneous choice and where opposite links end in a block |
| `site_cover.py` | Does a single pending site force a discrepancy on every choice containing it? |
| `exchange.py` | Compare sizes when an unrelated compound move is moved before an adjacent literal |

## Testing the criterion for collection time

| File | Question |
|---|---|
| `leaf_shields.py` | Can independent support for a leaf compensate for an internal return? |
| `paths.py` | Do the unary and binary tests on input terms recover incidence for all sampled prefixes? |

The two exact examples are checked by `python -B scripts/classical_propositional/check_g12.py`
from the repository root. Its path functions are in `scripts/classical_propositional/g12_paths.py`.

## Tight runs and failed tests

| File | What it tests |
|---|---|
| `idcut.py` | The identity cut on 1 ∨ 2: all 8 runs, late and early sizes |
| `bistest0.py`, `bistest.py`, `bistest2.py` | The quotient of `bis.py` against direct simulation, and tight runs |
| `tsearch.py` | Guided search for tight runs of two-sided inputs |
| `firm.py`, `twins.py`, `esize.py` | Properties of single results that fail to separate early from late |
| `six3.py`, `realize.py`, `realize3.py`, `nest.py` | The 6-leaf family with an unusable component and real inputs that realize a family of pieces |
| `strict.py`, `strict2.py`, `loose.py`, `tight6.py` | Searches for runs without dead late hosts on these inputs |
| `tracer.py`, `trace2.py`, `ord1.py`, `tr2.py` | The history of dead hosts along one order |

## Agreement and overlap

| File | What it tests |
|---|---|
| `agree.py` | Agreement and contact for cut formulas that are contracted or have an unused leaf |
| `nocontact.py` | Which features the cuts without agreement have |
| `crit.py` | `Clean` and `Ordered` for single uses against agreement and contact on these cuts. Includes multiplicity and leaf-set comparisons. Completed on 16000 contracted or partly unused cuts |
| `rectangles.py` | Root labels and positive rectangles on 308 small cuts, three named examples and 60 cuts with repeated or unused leaves. The five named checks are in `check_g12.py`. |
