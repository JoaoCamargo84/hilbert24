# Open questions

[Classical propositional](#classical-propositional-logic) · [Classical first-order](#classical-first-order-logic) · [Intuitionistic](#intuitionistic-logic) · [Comparisons](#comparisons-between-logics)

The first section records unresolved problems in a formal development. The later sections propose research questions. They have no verdict here and make no claim of priority in the literature. The [subject index](docs/README.md) separates results from plans.

## Classical propositional logic

Three precise problems remain from the formal investigations. The first asks for a proof or counterexample. The next two ask for minima. [Further directions](#4-further-directions) collects broader questions, including the complexity of finding shortest representatives.

The first problem has two historical labels, `G12.Qa5` and G13 E3. They refer to **one** question. The second is G13 A3, the third is part 2 of G13 A4. The [verification guide](docs/classical/propositional/verification.md) explains how to locate the corresponding code.

A theorem below has a Lean name relative to `PWS.LKStar`. Arguments marked **on paper** have not been checked in Lean. **Evidence** reports a bounded experiment. The guides to [searches on proofs](scripts/classical_propositional/g12_lab/README.md) and [searches on projected parts](scripts/classical_propositional/g13_lab/README.md) describe the models and their limits.

| Question | State |
|---|---|
| [1. Does the time of garbage collection always matter?](#1-does-the-time-of-garbage-collection-always-matter) | Open. An exact criterion for each input is known |
| [2. How few linear schemes suffice if they may be large?](#2-how-few-linear-schemes-suffice-if-they-may-be-large) | Open. Proposed lower bounds of 5 to 7, verified upper bounds of 21 and 22 |
| [3. How small and how few can raw schemas be?](#3-how-small-and-how-few-can-raw-schemas-be) | Open. The least size is between 2 and 5 inclusive |

### 1. Does the time of garbage collection always matter?

**Setting.** Fix a compound cut between two proofs in LK\* without Mix and units, in which every root is hit. Hughes's procedure reduces the cut step by step and
may collect garbage at any time ([Cuts by Hughes, Carbone and McKinley](docs/classical/propositional/hughes-and-mckinley.md)). Let H be the set of all its results, E the set of
results if garbage is collected before every step, and L if it is collected only at the end. Results are compared up to isomorphism over the conclusion. Then E ⊆ H and L ⊆ H.

> **Question** (`G12.Qa5`). Is H ≠ E for **every** such cut?

A counterexample would be a pair of proofs for which every result can be obtained with early collection. None is known.

#### What is proved

* **A criterion for each input.** H = E iff `G12.Fibres.Timing` holds for the two inputs (`G13.e4`). The criterion is decidable (`G13.decideTiming`). So a counterexample could be verified in Lean.
* **All small cuts.** Collection time matters at all 308 cuts in the [classified sample](docs/classical/propositional/hughes-and-mckinley.md#5-all-small-cuts) (`Hughes.Sample.sample_timed`). This sample uses one name, every leaf, formulas of depth at most two and at most four links in total.
* **Related cases.** For literal cuts H = E, and with Mix there are compound cuts with H = E (`G12.Fibres.Linked.timing`, `G12.Fibres.Delay.timing`). In the broader setting with weakening, if only one input uses the cut
  formula then H ≠ E (`Hughes.time_one`).
* **Necessary conditions for a counterexample.** All are in `G12.Outer`.

| Condition | Theorem |
|---|---|
| The number of links of all results is bounded, and an early run attains the maximum. The late run with the same choices ends with the same number of links | `eliminate_bound`, `maximal` |
| After the second reduction the late state contains a link outside the early state that some choice of a branch at every pending conjunction supports | `initial_missing` |
| This link must be lost at a literal cut, while at least one other cut is pending | `insensitive_loss`, `loss_has_other` |
| Every choice that supports such a link allows a bypass on the opposite side of the literal | `loss_bypass` |
| At no time does every simultaneous choice support an extra link | `Permanent.not_peak`, `peak_choice` |

#### Reduction to tight runs (on paper)

Call a run *tight* if early and late collection give the same result for the same choices, and *maximal* if no result of the cut has more links. If H = E, take a result with the largest number of links. Some early run attains it.
Its late version contains it and is not larger, so the run is tight and maximal (this is `maximal`). Hence the answer is yes if

> **no maximal run at such a cut is tight.**

Consider a hypothetical tight maximal run on inputs P and Q. The proposed argument uses the following three properties.

1. The whole proof is the only nonempty set of links that lifts (`Hughes.mixfree_whole`), since P and Q have no Mix.
2. Every copy of a link that the late result contains is alive at each step.
3. No exchange of neighbouring steps and no other choice of a side gives a larger late result.

**Proposed argument on paper.** Name the side with a disjunction P. The proposed first step is to show that P must open a conjunction V and that its cut formula must have shape V ∨ G, up to exchanging the children. The argument would then need the following assertions.

* No leaf is cut before V is opened, all parts of P that stay alive touch V, and the parts that the result needs avoid G. So the answer is yes if P has no conjunction in the cut formula.
* Every link of P over a leaf of G has its other end in V, and P is the side that is copied from at each leaf of G. So the answer is yes if some link of P over G ends in the context or inside G.
* At each literal cut at most one connective is exposed. If none ever is, the run opens all connectives first, and the order of opening does not change the late result.

**Runs that open all connectives first (on paper, with two gaps).** The attempt requires a *clean* side at each relevant leaf w: its links over w are alive in all copies. Such a link, unless it joins two leaves, lies in a part {w} ∪ U,
where the leaves of U are cut after w. Start with a leaf of V that is linked to the last leaf of G, and glue parts of the clean sides to it in the order of the cuts. The intended contradiction is a complete part with a dead link, violating property 2. Two gaps remain.

1. *Critical leaves.* A leaf is critical if every minimal unsatisfiable set of parts uses it. Such a leaf needs no clean side, and two branches of the gluing may clash there.
2. *Shared links.* If a conjunction of the context is contracted, the parts of a projected proof can share links. Then nothing is known about the parts on the other side.

Runs in which a literal cut exposes a connective have not been treated.

#### Evidence

* In the *piece model* of [scripts/classical_propositional/g13_lab](scripts/classical_propositional/g13_lab/README.md), a projected proof is replaced by its minimal lifting parts. Annealing over formulas, families of parts and runs found no tight run with 3 to 6 leaves in some 30 million evaluations.
* At seven leaves the model **has** a tight run, the family [h7.txt](scripts/classical_propositional/g13_lab/h7.txt). The supplied run reproduces a score of zero in the [model checker](scripts/classical_propositional/g13_lab/README.md). The earlier search reported a larger result for another run, so tightness alone cannot establish maximality in this model. Two things remain unchecked:
  whether real proofs without Mix have these parts, and whether the real procedure is tight on them.
* With the real procedure no two-sided input had a tight run in 29,337 runs on 2,736 random inputs with 2 to 5 leaves. A leaf that only one side uses does allow tight runs, but none of maximal size.
* The smallest cut, on 1 ∨ 2, has eight runs. Each gives 2 links with early collection and 3 or 4 with late collection (`two_leaves.py`).

#### Shortcuts that fail

| Claim | Why it fails |
|---|---|
| Two active literal steps create a discrepancy that no later step can lose | False on a seven-leaf example with contraction (`bridge_direct.py`) |
| Every active side of a cut survives some simultaneous choice | Six failures in 63,676 checks (`each_side.py`) |
| A pending literal cut that both sides reach makes the late result strictly larger | False. Two disjoint parts with one cut each give equal results |
| A single result shows whether it was collected early | No tested property of a single result separates early from late results |
| In a tight run every leaf that is touched is needed | False if Mix is allowed, from five leaves on |
| A part that is alive in all copies is needed | False for the formula (1 ∨ (6 ∧ 4)) ∧ (5 ∨ (2 ∧ 3)) with the parts {4}, {2,5}, {3}, {1,6}, {1} and {6}, {4,5,6}, {3}, {1}, {1,2}, {5} |
| There is one link over each leaf, or a link lies in one minimal lifting part | False after a projection, if the proof contains a contraction |
| Partners at a pending leaf may lie in any copy | False. They must agree at every leaf that was cut after the pending leaf was exposed |

#### Where to continue

1. Try to realize the seven-leaf family by Mix-free proofs using [real.py](scripts/classical_propositional/g13_lab/real.py), then test those proofs with [hughes_cut.py](scripts/classical_propositional/hughes_cut.py). On paper seven parts and six ∧-rules suffice on each side. If the runs are tight, then maximality is essential for
   real proofs as well.
2. Close the two gaps for runs that open all connectives first, or find a tight run of this kind.
3. *Counting.* Dead hosts at the last leaf can be kept one by one, so a cut with D of them has D + 1 results of different size, while the number of early runs is bounded by the formula. This could settle all formulas with at least five leaves. A
   justified lower bound for D is missing.
4. In Lean, the first case to aim for is a cut formula in which P has no conjunction. It needs a notion of a *live* state: for each valuation of the leaves of the pending cuts some nonempty set of links lifts in the context and has its
   boundary at places that the valuation makes false. Two proofs start live by `G12.Outer.resolve`.

### 2. How few linear schemes suffice if they may be large?

**Setting.** A *linear scheme* is a local move that uses each hole once, and its *size* bounds the number of rules on each side and the number of explicit formulas of each hole ([Finite families of local moves](docs/classical/propositional/finite-families.md)).
A family *presents* if its moves, with marks but without the empty proof, generate exactly the pairs of proofs in LK\*W with the same combinatorial proof. The 24 rotation moves are allowed and not counted.

There are two different minima. The first row below minimizes the size bound over all admissible linear families. The second minimizes cardinality over subsets of a **fixed** family. Both are Lean theorems. In the two columns with constants, contraction of ⊤ is allowed. Without that rule no finite linear family of this kind suffices.

| | With Mix | Without Mix | With ⊤, ⊥ and Mix | With ⊤, ⊥, without Mix |
|---|---|---|---|---|
| Least size s₀ of a presenting family | 3 | 5 | 3 | 5 |
| Least number within the known family | 21 of 40 | 21 of 43 | 22 of 43 | 22 of 47 |

> **Question.** Let μ(s) be the least number of sound linear schemes of size at most s that present, among *all* such schemes. What is μ(s) for s ≥ s₀, and what is its final value?

* **Proposed lower bounds of 6, 5, 7 and 6 in table order (on paper).** A linear scheme changes the number of rules of each kind by a fixed vector. The vectors that occur between equal proofs have rank 6 with Mix and 5 without, and one more scheme is needed with ⊤ and ⊥. The vector
  counts ∧, axioms, Mix, marks, weakenings, contractions and the three kinds of ∨. Two relations always hold, Δax = Δ∧ + ΔMix and 2Δax + ΔW − ΔC − Δ∧ − Δ∨₂ = 0, where ∨₂ is the ∨-rule that uses both disjuncts.
  This also shows that schemes cannot always be merged into one.
* **Upper bounds.** The bounds 21, 21, 22, 22 already hold at s₀ and hence for every larger s. The same witnesses attain the least size bound and the minimum within each fixed family. See `Syn.trim_admissible`, `Syn.tiny_admissible` in [the unit-free proof](Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13SizeLeast.lean), and `trimT_admissible`, `tinyT_admissible` in [the proof with constants](Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13UnitSize.lean).
* **First steps.** Prove the lower bounds in Lean. Then decide whether six linear schemes suffice with Mix. The candidates merge all schemes whose vectors are linearly dependent.
* **What fails.** One could look for sequents with only two proofs of a class and count one scheme for each. There are none, since a contraction with a weakened copy can be inserted at every leaf. Every class is infinite.

### 3. How small and how few can raw schemas be?

**Setting.** A *raw schema* may exchange single stored addresses inside a hole. Then no marks are needed. Together with the usual moves of full LK (rotations, expansions of identities, distribution and O1 to O4 or O5), a finite family of raw schemas of size at
most five presents equality of combinatorial proofs ([Finite families of local moves](docs/classical/propositional/finite-families.md#5-exchange-of-stored-addresses)). The known families have 8 schemas with Mix, 10 without, and 12 with ⊤ and ⊥. If a scheme may have arbitrary Lean types as parameters, then all schemes can be merged into one,
and the least size is 2 (`Syn.raw_number`, `Syn.raw_size`). The question concerns finite syntax (`Syn.Schema`) satisfying `Schema.Raw`, `RawSound` and `Bounded s`. Use the fixed background moves `GenMove` without constants and `LocalMove` with constants.

> **Question.** What is the least size of a finite presenting family of raw schemas, and what is the least number at each size? The four settings are with and without Mix, and with and without ⊤ and ⊥.

* **Known.** The least size is at least 2 and at most 5.
* **Conjectured least size of four.**
  * *Upper bound.* The exchange without the contraction, `∧ₚ(W A ρ, ∧_q(W A′ ρ′, h))`, where h exchanges an address above 1p with one above 1q, has four rules on each side. The exchange of size five is an instance of it below a contraction. All other raw schemas have
    at most three rules. The missing step is a version of `Weak.Full.Raw.swap_sound` for two dead roots instead of one.
  * *Lower bound.* Take the sequent A ∧ ℓ, E, m ∨ m̄, where A is a deep conjunction of tautologies and E a deep conjunction of literals dual to ℓ. One proof has an ∧-rule whose left premise can make E live, the other weakens both formulas, and they have the same
    combinatorial proof. The fixed moves keep this property, and a step with at most three rules on each side should keep it as well. The argument is complete on paper for holes that keep their context. **Open lemma:** it also holds for schemas whose holes forget their context.
* **Conjectured least numbers.** An exchange and two deletions are needed on each side of a conjunction. Two deletions fit into one schema with four rules, and an exchange with one deletion into one with five. This suggests 4 schemas at size 4 and 3 at size 5. Neither bound is proved.

### 4. Further directions

**Shortest representatives.** A [finite recurrence](docs/classical/propositional/shortest.md) gives the exact minimum for a fixed graph in ordinary unit-free LK and LK\*W with either Mix policy. Can one recognize directly from the target and expansion forest when removing b > 0 uses of Mix from the core costs exactly b extra steps in LK\*W? An unused conjunction at a root and a live conjunction can give different costs. What is the complexity of the general minimization problem? A further goal is to prove that an executable implementation realizes the recurrence.

**Simpler tests for contracted cut formulas.** `G12.Probes.Exact` and `G12.Probes.Intersect` decide when Hughes's procedure agrees with the graph calculation. For cut formulas that are used once there are short tests (`G13.Separate`, `Hughes.Ordered`). For
contracted formulas the tests quantify over families of rectangles and are hard to apply by hand.

**The lax translation with weakening.** Hughes also has a translation that keeps useless links. Is its kernel generated by local moves without marks if weakening is allowed? For LK\* the answer is yes, since there every link is useful.

**Complexity.** How hard is it to decide whether two sequent proofs have the same combinatorial proof? It reduces to an isomorphism of graphs with additional structure. The cost of the recognition test is analysed in [image.md](docs/classical/propositional/image.md#5-the-cost-of-the-test).

**Derivations with cuts.** Each derivation with cuts has a finite set of cut-free results, and contexts preserve equality of these sets ([Single steps and derivations with cuts](docs/classical/propositional/cut-steps-and-derivations.md)). Is it reasonable to identify two derivations with the same set? This does not identify the two
bracketings of three proofs.

**Beyond the image.** Combinatorial proofs that do not come from sequent proofs arise from Hughes's calculus with a homomorphism rule and from deep inference. Is there an analogue of the [unified theorem](docs/classical/propositional/proof-identity.md) for these systems, and for calculi with sharing, substitution or extension?

### 5. What is not claimed

* **Finite families.** No finite family of the ordinary transport schemes suffices. Some finite families without marks allow exchanges of stored addresses at arbitrary depths. The two [proximity restrictions](docs/classical/propositional/finite-families.md#5-exchange-of-stored-addresses) have different hypotheses. These theorems concern the classes of schemes defined in Lean. They do not exclude other notions of a local move.
* **G3p.** The theorem that no finite family of local moves suffices (`G12.G3p.d1`) does not cover moves whose side condition says that a subderivation *does* use a formula.
* **Equality of derivations with cuts.** `Derivation.Same` is a sound equality. It is not claimed to be the finest one, or to be generated by the listed laws.
* **One orientation for each cut.** The graph calculation of a contracted cut chooses one orientation for all its copies. A calculus with a separate choice for each copy cannot answer all single steps of Gentzen's procedure (`Stepwise.no_unrestricted`).
* **Results without Mix.** Which results of a derivation without Mix are again without Mix is known only through the exact count of Mix rules. A simpler structural criterion remains to be found.
* **Algorithms.** The Lean reconstruction and length specifications use classical choice. The Python programs that recognize and reconstruct proofs are tested, but not verified. The cost of constructing the sequent proof is not
  formalized.
* **Bounded searches.** The counts in [experiments.md](docs/classical/propositional/experiments.md) hold within the stated bounds only.

## Classical first-order logic

These questions organize a proposed investigation. The [first-order plan](docs/classical/first-order/README.md) identifies the results in the literature to formalize first.

1. **Witnesses.** For a fixed end sequent, which changes to existential witnesses leave the combinatorial proof unchanged? Can one describe the information lost by forgetting an explicit witness record? Start with the [two choices of a constant](docs/classical/first-order/identity.md#one-conclusion-two-choices).
2. **Image and moves.** For one specified cut-free calculus, which first-order combinatorial proofs come from derivations? Can an independently described family of local moves generate exactly equality of their images? Check freshness and contraction on quantified formulas in every intermediate proof.
3. **Composition.** Does the set of graph results of a cut depend only on the two input proof classes? Which distinctions between witness choices survive substitution? See [cut cases](docs/classical/first-order/composition.md#cuts-and-witness-transport).
4. **Minima.** For a realizable graph, can one bound the witness terms that need to be considered in finding a shortest representative? How does the answer change if term size also contributes to cost?

## Intuitionistic logic

The [intuitionistic outline](docs/intuitionistic/README.md) begins with the propositional case. Can the operation that removes or copies a subproof be decomposed into bounded moves with marks? A first test must specify which intermediate objects remain legal and which end occurrences they retain. For a later quantified extension, investigate whether such a decomposition respects the scope of witnesses.

## Comparisons between logics

### The nullary fragment

Does embedding propositional letters as nullary predicates preserve and reflect proof identity? In particular, can a chain of first-order transformations outside the fragment identify two previously distinct propositional classes? Compare minimum costs only after specifying a simulation of each charged rule. See the [comparison criteria](Logics/Comparisons/README.md).

### Further comparisons suggested by the literature

These are project investigations. The [logic directory](docs/logics.md) points to the source results to review before making any novelty claim.

- **Witnesses.** Which parts of the [MLL1](Logics/Linear/MLL1/README.md) and [ALL1](Logics/Linear/ALL1/README.md) comparisons survive in a classical translation that also permits contraction and weakening?
- **Structural rules.** For the [implication–negation comparison](docs/substructural/README.md), when can a path between two classical representatives be chosen entirely within the more restrictive calculus?
- **Modalities.** For a fixed pair of systems in the [S4 table](docs/modal/README.md), which identifications of derivations survive the change of modal rules? Compare only after specifying the maps on both derivations and proof objects.
