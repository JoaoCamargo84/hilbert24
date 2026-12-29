# Reproducing the experiments

The experiments compare independent translations, test witnesses and find counterexamples. A count describes the indicated sample. For general theorems and their hypotheses see [verification](verification.md) and the individual [topic guides](README.md).

Run from the repository root with Python 3.10 or later. The checks use the standard library. Keep assertions enabled. Use `-B` to avoid writing bytecode. Some programs start worker processes, so run the larger suites separately.

```sh
python -B scripts/classical_propositional/lkstar.py --grid 1 3 1
python -B scripts/classical_propositional/check_g6_proposal.py
python -B scripts/classical_propositional/check_shortest.py
```

The first command enumerates sequents over one name with at most three literal leaves and one contraction. The second tests a small graph whose representability depends on bracketing. The third checks minimum lengths and the resulting proof trees. For the Python unit tests run `python -B -m unittest discover -s scripts/classical_propositional -t .`. The current suite has 162 passing tests. Several longer searches have their own entry points.

## Permutations in LK\*

Run `python -B scripts/classical_propositional/lkstar.py` for the full default grid. For each fixed sequent, the program partitions the derivations by the graph (I), expansion forest (EN) and connectivity under the 24 permutation families. It compares actual partitions, since matching class counts alone could hide a disagreement. The grid below records the contraction bound K separately for each group.

| Conclusions | K | Sequents | Proved | Derivations | I | EN | G4 |
|---|---:|---:|---:|---:|---:|---:|---:|
| a,b with 1 leaf | 2 | 4 | 0 | 0 | 0 | 0 | 0 |
| a,b with 2 leaves | 2 | 48 | 8 | 72 | 16 | 16 | 16 |
| a,b with 3 leaves | 2 | 832 | 156 | 2,288 | 396 | 396 | 396 |
| a,b with 4 leaves, remaining cases | 1 | 17,148 | 3,545 | 33,737 | 7,852 | 7,852 | 7,852 |
| a with 5 leaves | 0 | 12,192 | 3,532 | 37,264 | 13,328 | 13,328 | 13,328 |
| Peirce | 1 | 1 | 1 | 2 | 1 | 1 | 1 |
| Remark 4 | 2 | 1 | 1 | 16 | 1 | 1 | 1 |
| §5.1.1 | 1 | 1 | 1 | 4 | 2 | 2 | 2 |
| a, ¬a, a, ¬a | 2 | 1 | 1 | 836 | 10 | 10 | 10 |
| a ∧ b, ¬a, ¬b | 3 | 1 | 1 | 905 | 4 | 4 | 4 |
| a, ¬a, a, ¬a, a, ¬a | 0 | 1 | 1 | 72 | 6 | 6 | 6 |
| a ∧ (b ∨ ¬b), ¬a ∧ (¬a ∧ ¬a) | 2 | 1 | 1 | 592 | 5 | 5 | 5 |
| **Total** | | **30,231** | **7,248** | **75,788** | **21,621** | **21,621** | **21,621** |

In the deletion test, removing the edges of any one family split a component in the sample. Across the grid the program found 94,886 undirected moves. The last column counts additional components after removal. The [permutation proof](proofs/G4_PROOF.md) establishes sufficiency of the whole family.

| Family | Moves | Extra classes if omitted |
|---|---:|---:|
| ∧/∧ | 2,536 | 279 |
| ∧/C | 436 | 16 |
| ∧/Mix | 1,344 | 85 |
| ∧/∨ | 704 | 48 |
| ∧/∨₀ | 704 | 624 |
| ∧/∨₁ | 704 | 624 |
| C associativity | 192 | 6 |
| C commutativity | 18,282 | 3,219 |
| C/C | 1,752 | 183 |
| C/Mix | 256 | 20 |
| C/∨ | 3,520 | 624 |
| C/∨₀ | 2,560 | 672 |
| C/∨₁ | 2,560 | 672 |
| Mix associativity | 324 | 24 |
| Mix commutativity | 27,780 | 6,846 |
| Mix/∨ | 7,296 | 2,048 |
| Mix/∨₀ | 6,288 | 1,944 |
| Mix/∨₁ | 6,288 | 1,944 |
| ∨/∨ | 2,656 | 488 |
| ∨/∨₀ | 3,168 | 1,120 |
| ∨/∨₁ | 3,168 | 1,120 |
| ∨₀/∨₀ | 560 | 548 |
| ∨₀/∨₁ | 1,248 | 1,128 |
| ∨₁/∨₁ | 560 | 548 |

The [last-rule tests](../../../scripts/classical_propositional/check_g4.py) compare the possible final rules in a class and check that the class of each resulting premise contains the required representatives. The [Mix-free checks](../../../scripts/classical_propositional/check_mixfree.py) restrict the intermediate proofs as well as the endpoints.

## Marked moves and garbage collection

```sh
python -B -m unittest scripts.classical_propositional.test_lk_weak
python -B scripts/classical_propositional/test_lk_weak.py --long
python -B scripts/classical_propositional/check_g5e.py
python -B scripts/classical_propositional/check_mixfree_marked.py
```

[lk_weak.py](../../../scripts/classical_propositional/lk_weak.py) represents formula occurrences by identifiers. Renaming a root transports the addresses above it. A raw exchange of stored names can change which rule supplies an input. The [obstruction proof](proofs/G5_OBSTRUCTION.md) explains why that distinction matters.

For LK\*W, check literal axioms and pass `any_c=False` when checking the conclusion. For full LK, allow compound identity and contraction on every formula. In a proposed path check every edge in context, the exact conclusion, the Mix restriction and the isomorphism over the target. A path found within a bound is a witness. Absence of such a path does not exclude a longer detour.

The tests exercise lifting and forced marks, moving weakenings, collection, normalization, clique preservation and the counterexample for raw exchange. The [eight kinds of indispensable moves](local-moves.md#6-the-moves-as-directed-rules) have separate Lean proofs. The search counts alone do not establish necessity.

## Recognition, cuts and identity

Run each linked Python file with `python -B`. For example, `python -B scripts/classical_propositional/check_g8c.py` checks trees of cuts. Each program lists its sample, seed or numerical limits in the source.

| Subject | Programs |
|---|---|
| Image and Mix | [Recognition](../../../scripts/classical_propositional/g6_image.py), [bracketings](../../../scripts/classical_propositional/check_g6_proposal.py), [Mix counts](../../../scripts/classical_propositional/check_g6mf.py) |
| Constants | [Proofs](../../../scripts/classical_propositional/check_g7.py), [graphs](../../../scripts/classical_propositional/check_g7c.py), [weakening](../../../scripts/classical_propositional/check_g7d.py), [cuts](../../../scripts/classical_propositional/check_g7e.py), [program comparison](../../../scripts/classical_propositional/check_g7e_program.py) |
| Graph composition | [Literal](../../../scripts/classical_propositional/check_g8a.py), [compound](../../../scripts/classical_propositional/check_g8b.py), [trees](../../../scripts/classical_propositional/check_g8c.py), [elementary reductions](../../../scripts/classical_propositional/check_g8d.py) |
| Sequent reductions | [Gentzen steps](../../../scripts/classical_propositional/check_g8e.py), [aligned steps](../../../scripts/classical_propositional/check_g8f.py), [contexts and derivations](../../../scripts/classical_propositional/check_g8g.py) |
| Other procedures | [Hughes](../../../scripts/classical_propositional/check_g8h.py), [objection](../../../scripts/classical_propositional/check_g8i.py), [subnets](../../../scripts/classical_propositional/check_g8j.py), [comparison](../../../scripts/classical_propositional/check_g8k.py), [refinements](../../../scripts/classical_propositional/check_g11c.py) |
| Proof identity | [Raw and marked moves](../../../scripts/classical_propositional/check_g9.py), [unified theorem](../../../scripts/classical_propositional/check_g10.py), [families](../../../scripts/classical_propositional/check_g11.py) |
| Length | [Independent solver](../../../scripts/classical_propositional/shortest.py), [witness checks](../../../scripts/classical_propositional/check_shortest.py), [input format and results](shortest.md#5-independent-computation) |

## Collection time and comparison of procedures

```sh
python -B scripts/classical_propositional/check_g12.py
python -B scripts/classical_propositional/check_g13.py
```

The [first suite](../../../scripts/classical_propositional/check_g12.py) uses seed 1207. One sample consists of 16,000 generated cuts with at most six links in the two inputs together. Each has contraction on the cut formula or an unused leaf. The tests cap early states at 48 links and late states at 32 links. The results were 15,698 agreements, 114 overlaps without equality and 188 disjoint pairs. These frequencies concern the generator. The [comparison theorems](hughes-and-mckinley.md) give criteria for arbitrary inputs.

The [second suite](../../../scripts/classical_propositional/check_g13.py) uses seed 1301. Its 24 jobs include paths for subfamilies of schemes, directed loops, contracted cuts, side rules and constants. A path search retains up to 1,200 states on each side and tests up to 900 steps. For timing, keep the “beyond the bound” counters separate. For example, 142 literal cases were compared by the path check and 18 exceeded its bound. A zero mismatch count applies to completed comparisons.

Two exploratory collections complement these tests. The [proof searches](../../../scripts/classical_propositional/g12_lab/README.md) operate on cuts and run choices. The [projected model](../../../scripts/classical_propositional/g13_lab/README.md) keeps sets of leaves touched by lifting parts. A run in that model need not come from actual proofs. The [timing question](../../../OPEN_QUESTIONS.md#1-does-the-time-of-garbage-collection-always-matter) records which implications are proved and where this distinction becomes essential.
