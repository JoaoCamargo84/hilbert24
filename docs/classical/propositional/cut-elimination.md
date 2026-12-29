# Cut elimination

A cut joins a proof of Γ, A and a proof of Δ, Ā to a proof of Γ, Δ. This document defines a calculation on combinatorial proofs that removes a cut, and compares it with Gentzen's reductions on sequent proofs. The two sides have the same results.

Cut elimination in classical logic is not a function. The same two proofs can have several results that are not isomorphic. So everything here is a relation between the inputs and the possible results. Results are compared up to isomorphism over the fixed conclusion.

| Question | Answer |
|---|---|
| Is there always a result? | Yes, if both inputs pass the join test. At a literal, for all combinatorial proofs ([§1](#1-literal-cuts), [§2](#2-compound-cuts)) |
| Do the results come from sequent proofs? | Yes ([§2](#2-compound-cuts)) |
| Are they the results of Gentzen's reductions? | Yes, all of them and no others ([§3](#3-gentzens-reductions)) |
| Do several cuts terminate? | Yes, in every order. The order can change the results ([§4](#4-finite-trees-of-cuts)) |
| Can the calculation be done in small steps on graphs? | Yes. Finite maximal paths end in a result, but there are infinite paths ([§5](#5-small-steps-on-graphs)) |
| Does this work with ⊤ and ⊥? | Yes, with one additional step in LK\*W ([§6](#6-formulas-with--and-)) |

Further documents treat [single steps and derivations with cuts at any place](cut-steps-and-derivations.md), [inputs that fail the join test](cuts-outside-the-image.md) and [the procedures of Hughes and McKinley](hughes-and-mckinley.md).

Names are relative to `PWS.LKStar`. Formulas have no constants before §6. N(X) is the number of vertices of X and J(X) is `Image.joins X`, the number of components summed over all conjunctions, as in [the image](image.md).

**The interface of a cut.** `Compound.Frame Γ Δ Ω i j A` says that the formula i of Γ is A, the formula j of Δ is Ā, and that the conclusion Ω consists of the other formulas of Γ and Δ at their addresses. If addresses clash, the inputs are renamed first (`Compound.fresh_frame`). Unused formulas stay in Ω.

## 1. Literal cuts

Let the cut formula be a literal. Let L and R be the two inputs, in any order, and let m be the number of links of L that end at the cut formula.

**The result that copies R.** Remove these m links from L. For each of them add a copy of R. In the copy for a link ℓ, the vertices over the cut formula move to the other end of ℓ and get its edges. All other vertices of L and of the copies keep their places.

This is `Atomic.compose`. It is allowed if m = 0 or if R uses the cut formula too (`Atomic.Allowed`). So there are

* two results if both inputs use the cut formula, one for each input that can be copied. They may be isomorphic,
* one result if exactly one input uses it, namely the other input, with unused formulas added,
* two results if neither does, namely each input.

| Statement | Theorem |
|---|---|
| The result is a combinatorial proof, for arbitrary combinatorial proofs L and R | `Atomic.compose` |
| At least one of the two directions is allowed | `Atomic.atomic_total` |
| Isomorphic inputs have isomorphic results | `Atomic.compose_congr` |
| If both inputs pass the join test, so does the result | `Atomic.compose_joinOK` |
| N(Z) + 2m = N(L) + m·N(R) | `Atomic.compose_card` |
| J(Z) = J(L) + m·J(R) | `Atomic.compose_joins` |
| If L and R need k and l Mix rules, then the result needs k + m·l, for proofs in LK\* | `Atomic.compose_mixes_iff` |
| A cut with an axiom returns the other input | `Atomic.left_identity`, `Atomic.right_identity` |
| If L does not use the cut formula, the result is L. Nothing is required of R | `Atomic.erasure`, `Atomic.erasure_decodes` |
| On expansion nets the same step is the substitution of the witnesses of R for the names of the m links | `Atomic.substitute_iso` |

*Why the result is nicely coloured.* Suppose a nonempty union of links induces a perfect matching. The vertices of one copy that moved to the same place have the same neighbours, so at most one of them is matched. A parity argument then excludes the ends that moved, and the matching restricts to L or to a single copy of R (`LKStarCutNice.lean`).

**The smallest cut with two results.** Take p̄ ∧ p̄, p with two axioms and a contraction of p, and its mirror image p ∧ p, p̄. The two results on p̄ ∧ p̄, p ∧ p have eight vertices each and are not isomorphic (`Atomic.Grid.orientations_distinct`). In the first the left input is kept and the right one copied, so there is one component over p̄ ∧ p̄ and there are two over p ∧ p. In the second it is the other way round. A symmetric rule that copies both sides at once would give four disjoint edges on the eight vertices. The four links would then induce a perfect matching, so this graph is not nicely coloured (`Atomic.Grid.symmetric_not_nice`).

## 2. Compound cuts

Let the cut formula be compound. The calculation needs the join test on both inputs, since it has to take a graph apart at the conjunctions of the sequent.

**The calculation** (`Compound.Reduce`). Inputs are ordered lists of formulas with their part of the graph. A formula without vertices is kept as a *gap*.

1. If an input has no vertex over the cut formula, it is the result, and the formulas of the other context become gaps. If this holds for both inputs, there are two results.
2. Otherwise the input in which the cut formula is a conjunction *receives* the other one, called Q. The cut formula in the receiver is *marked*.
3. The graph of the receiver is taken apart in some order. A disjunction is opened. A graph with several components over a formula can be split there, as at a contraction. A graph that falls into two unlinked parts is split, as at Mix. A conjunction with a single component is split into its two sides, as at an ∧-rule. A mark on a formula that is split in two passes to both parts. This ends at single links.
4. A link without a mark stays. At a link with a marked end the whole input Q is inserted: its cut formula takes the place of the other end.
5. At a marked conjunction B ∧ C, the two sides are cut one after the other against the two parts of the disjunction in Q, in one of the two orders. The second of these smaller cuts uses the result of the first. In particular the formula in question may have lost its vertices or got several copies there.
6. The parts are put together again. The copies of the context of Q that arise in different parts are added, as in a contraction.
7. At a conjunction of the context, one side may have lost all its vertices in a smaller cut. Then the links that needed this conjunction have to go. The largest set of links that can stay is kept. It is unique (`Compound.survivor_greatest`).

The choices are the order in which the receiver is taken apart, the order of the two smaller cuts, and the direction at a literal. Hence a relation.

> **Theorem** (`Compound.elimination`). Let X and Y pass the join test. The cut has a result. Every result is a combinatorial proof of the conclusion, passes the join test, and is also computed by the same calculation on expansion nets.

| Statement | Theorem |
|---|---|
| There is a result | `Compound.reduce_total` |
| Every result passes the join test, so it comes from a proof in LK and from one in LK\*W | `Compound.Reduce.sound`, `Compound.Reduce.full`, `Compound.Reduce.weak` |
| Isomorphic inputs have the same results | `Compound.reduce_congr`, `Compound.output_classes` |
| The calculation on graphs and the one on expansion forests, with the same choices, agree | `Compound.graph_forest`, `Compound.forest_compatibility` |
| At a literal, this is the rule of §1 | `Compound.atomic_agreement` |
| A result comes from LK\* with k Mix rules iff every formula is used and N = 2(1 + J + k) | `Compound.Images.count` |
| It comes from a proof in LK or LK\*W without Mix iff the conclusion contains a conjunction or N = 2 | `Compound.Images.fullFree`, `Compound.Images.weakFree` |

The calculation terminates by induction on the cut formula, and for each cut formula by induction on the graph of the receiver.

**Three examples** (namespace `Compound.Examples`).

| | Inputs | Result | Theorem |
|---|---|---|---|
| A | p̄ ∨ q̄, p from the axiom on p by ∨₀, and p ∧ q, p̄, q̄. Both are in LK\* without Mix | Only the link on p. Over p̄, q̄, p no combinatorial proof uses q̄. So LK\* is not closed under cut elimination | `coverage_example`, `no_coverage` |
| B | The axiom on p, p̄ as p̄ ∨ p, and a proof of p ∧ p̄, p̄, q, q̄, p. Both come from proofs in LK without Mix | Two separate links on p̄, q, q̄, p. They need a Mix rule, since the only conjunction was in the cut formula | `mixfree_obstruction` |
| C | A proof of p ∧ q, p̄ ∧ p̄, q̄, q̄ that uses p ∧ q twice, and p̄ ∨ q̄, p, q | Eight vertices, one component, and two Mix rules in LK\* | `linked_example` |

In C the two uses of p ∧ q are linked by an edge over p̄ ∧ p̄. So the graph cannot be divided into two parts, one for each use, and one has to take the context apart as well (`no_independent_split`).

A result is not determined by the direction and the order of the two smaller cuts alone. The decomposition in step 3 matters too. If a link that is unrelated to the cut formula is put into a part that is erased later, it disappears.

LK\* without the rules ∨₀ and ∨₁ is closed under this calculation, and so is its part without Mix ([Cuts outside the image](cuts-outside-the-image.md)).

## 3. Gentzen's reductions

Now let the inputs be cut-free sequent proofs p and q in LK. `Gentzen.Paper Γ` is such a proof together with its conclusion.

**The strategy** (`LKStarGentzenStrategy.lean`).

1. *Equations.* The cut-free proofs above the cut may be changed by the [equations of the kernel](local-moves.md): permutations, D, E and garbage collection. They are used to bring a proof into a form in which the next step is possible, and in particular to show whether the cut formula is used.
2. *Weakening.* If the cut formula is introduced by a weakening in one proof, that proof with the context of the other one weakened is the result.
3. *Pushing the cut up.* Otherwise the cut moves upwards in the proof in which the cut formula is a literal or a conjunction. It passes the rules that do not act on the cut formula. At a contraction of the cut formula the other proof is copied and there are two cuts. At a Mix rule or an ∧-rule the cuts are distributed to the two premises, and the copies of the context are contracted. At an axiom the other proof takes the place of the axiom.
4. *Principal cuts.* At an ∧-rule that introduces the cut formula A ∧ B, the cut is replaced by a cut on A and a cut on B, in one of the two orders. The second one is applied to the result of the first.

Several cuts that come from one contraction move through a rule together (`Gentzen.Layer`). This is a convention about what counts as a step.

> **Theorem** (`Gentzen.reach_iff`, `Gentzen.reach_forest`). Let Z be a combinatorial proof of the conclusion. The strategy, applied to p and q, ends in some proof r with cp(r) ≅ Z iff Z is a result of the calculation of §2 on cp(p) and cp(q), and iff it is a result of the calculation on expansion nets.

| Statement | Theorem |
|---|---|
| There is a complete run, and each run contains at least one cut step | `Gentzen.elim_total`, `Gentzen.eliminate` |
| Every run is a path of typed steps in LK with cuts | `Gentzen.Elim.expands` |
| A given result on graphs is reached from the given proofs p and q | `Gentzen.lift_output` |
| Equal inputs have equal sets of results. "Equal" can mean the equations of the kernel or isomorphic combinatorial proofs | `Gentzen.elim_congr`, `Gentzen.reach_congr` |

The proofs that the strategy works on are the given ones. No step reads a proof off a graph. Graphs occur only in the proof of the theorem, to show that suitable choices exist.

**Termination.** Complete cuts are counted from outside. Within one cut, let ρ be the rank of a formula. A cut on A has the measure (2ρ(A) + 1, 0), and a visit to a proof p on the way up has the measure (2ρ(A), size of p). Equations may make p larger, but they are only used when a new cut begins. A contraction doubles the cuts and shortens p. The two cuts at an ∧-rule have a smaller formula. So the lexicographic order decreases (`Gentzen.call_termination`, `Gentzen.dispatch_termination`).

This theorem compares complete cuts. [Single steps and derivations](cut-steps-and-derivations.md) also compares the steps in between.

## 4. Finite trees of cuts

Several cut-free proofs can be joined by several cuts. The proofs are the vertices of a finite tree and the cuts are its edges. Each formula takes part in at most one cut. `CutTree.Diagram` describes the tree with the sequents at its vertices, and D.Ω is the conclusion, that is, all formulas that take part in no cut.

Any edge can be contracted at any time: replace its two ends by one vertex with a result of the cut. The other cuts stay attached to their formulas, even if the formula has lost its vertices or has been copied.

| Statement, for inputs that pass the join test | Theorem |
|---|---|
| Every edge can be contracted at every stage | `CutTree.contract` |
| Every order of the edges can be completed, and every begun order can be continued | `CutTree.normalization`, `CutTree.continue_run` |
| A run that cannot be continued has contracted each edge once and ends in one proof of D.Ω that passes the join test | `CutTree.maximal_from_input` |
| The results for a fixed order depend only on the classes of the inputs | `CutTree.fixed_order_classes` |
| The same runs exist on expansion nets | `CutTree.trace_forest` |
| The same results are reached by Gentzen's reductions from any proofs with these combinatorial proofs, for every order | `Gentzen.Schedule.graph_iff`, `Gentzen.Schedule.every_order` |

For a tree the order comes first, and the sequent derivation with cuts is built so that the reductions can follow this order. The last cut is the lowest rule. For a given derivation see [Single steps and derivations](cut-steps-and-derivations.md).

**The order matters.** Take three proofs.

```text
L  of  p̄, p̄, p       two axioms, Mix, contraction of p
M  of  p̄, p, a, ā    two axioms, Mix
R  of  p̄, p, b, b̄    two axioms, Mix
```

Let e be the cut of the p in L with the p̄ in M, and f the cut of the p in M with the p̄ in R.

| Order | Results up to isomorphism | (links on a, links on b) | Vertices |
|---|---:|---|---|
| e, then f | 4 | (1,1), (1,2), (2,1), (2,2) | 8, 10, 10, 12 |
| f, then e | 2 | (1,1), (2,2) | 8, 12 |

If e comes first, the result has one or two links on a, depending on the direction. In both cases p now has two links, so the cut f can copy R independently. If f comes first, the links on a and b belong to one proof before the cut e, and they are copied together. The theorems are `CutTree.Example.class_counts` (four and two classes), `CutTree.Example.proper_subset` and `CutTree.Example.order_dependence`. The same holds for sequent proofs (`Gentzen.Schedule.class_counts`). So cut is not associative as an operation on combinatorial proofs.

The examples A and C of §2 also occur with another cut that is still pending. Its formula loses its only vertex (`CutTree.Attached.lost_example`), or goes from one vertex to two (`CutTree.Attached.copied_example`).

## 5. Small steps on graphs

The calculation of §2 removes a cut in one go. It can be divided into small steps on graphs with additional marks, in the style of the paper *Normalization Without Syntax* by Heijltjes, Hughes and Straßburger (FSCD 2022).

**States.** A *stable* state is a tree as in §4, with a combinatorial proof at each vertex. Opening a cut puts a box around its two ends. Inside the box there are parts of the graphs with marked positions, copies that are still to be connected, postponed cuts, and requests for deletion. Closing the box gives a stable state again. Only one box is open at a time.

**Steps.** `Elementary.Redex` has 38 rules. Each rule can only see the part of the graph next to it.

| Group | What the rules do |
|---|---|
| Choice | Erase at a cut formula without vertices, or choose the receiver |
| Marks at a link | Keep the link, or insert the other side at its other end |
| Formulas of the context | Reorder, skip an unused formula, open and close a disjunction, split and add at a contraction |
| Two parts | Split at Mix, at a conjunction of the context, or at a marked conjunction |
| Return | Put two parts together, with separate names for the two copies of the context |
| Loss | If one side of a conjunction is empty, delete the links that need it, one at a time |
| Principal cuts | Start the first smaller cut, keep the second one waiting, start it with the result of the first |
| Addition | Add the copies of the context formula by formula |

At a literal, copies are made one link at a time. The Lean definition of the steps mentions no test for combinatorial proofs, no sequent proof and no result of §2.

| Statement | Theorem |
|---|---|
| A complete box, from opening to closing, has the same results as the cut in §2 | `Elementary.phase_iff` |
| The paths between two stable states are exactly the runs of §4 | `Elementary.path_iff` |
| Every order of the cuts can be completed | `Elementary.weak_normalization` |
| Every finite path from a stable state that cannot be continued ends in a cut-free combinatorial proof | `Elementary.finite_maximal` |
| Isomorphic states have the same steps | `Elementary.step_transport` |
| At every moment each part of a state is a well-formed drawing without repeated vertices | `Elementary.simple_cells` |

**Infinite paths.** The steps do not terminate. A marked position can be split into two parts of which one is empty, and the empty part keeps its mark. This can be repeated forever (`Elementary.linked_limits`, on example C).

> **Theorem** (`Elementary.send_returns_iff`). A cut on its way up can be completed iff each marked position has the type of the cut formula and at least one vertex.

One may add this as a condition on the steps. No result is lost (`Elementary.proper_phase_iff`). There are still infinite paths, since the formulas can be reordered again and again (`Stepwise.endless`).

## 6. Formulas with ⊤ and ⊥

Everything above carries over to formulas with constants, in LK and in LK\*W. The definitions are repeated for the larger syntax, and `U.` stands for `PWS.LKStar.Units.Structural.` See [Units](units.md) for the calculi.

| Statement | LK | LK\*W |
|---|---|---|
| One cut has a result in the calculus | `U.Compound.elimination` | `U.Compound.weak_elimination` |
| Results depend only on the classes of the inputs | `U.Compound.output_classes` | `U.Compound.weak_classes` |
| Agreement with expansion nets | `U.Compound.forest_compatibility` | `U.Compound.weak_forest` |
| Trees of cuts, every order | `U.CutTree.full_normalization` | `U.CutTree.weak_normalization` |
| Small steps | `U.Elementary.phase_iff`, `U.Elementary.finite_maximal` | the same, and `U.Elementary.weak_strategy` |
| Gentzen's reductions | `U.Gentzen.outcome_iff`, `U.Gentzen.Schedule.every_order` | the same, and `U.Gentzen.Schedule.weak_every_order` |

On inputs without constants the results are those of §§1–4 (`U.Compound.Free.reduce_free`, `U.CutTree.Free.outcomes_free`).

**Cuts on a constant.** No vertex lies over ⊥ (`U.Compound.falsehood_blank`). So a cut on ⊤ against ⊥ only erases.

* If ⊤ is used, the result is the input that contains ⊥ (`U.Compound.truth_live`).
* If ⊤ is not used, each of the two inputs is a result (`U.Compound.truth_blank`).

More generally, call ⊥ *hollow*, A ∧ B hollow if A or B is, and A ∨ B hollow if both are. These are the formulas that no proof can use (`U.Compound.hollow_blank`, `U.Compound.hollow_live`), and a cut on such a formula also only erases (`U.Compound.hollow_cut`).

**The additional step in LK\*W.** A copy of the context can put a second vertex over the same ⊤. In LK this is a contraction of ⊤. LK\*W does not have this contraction. Two vertices over the same ⊤ with the same neighbours are called *twins*. `U.Compound.WeakReduce` is the calculation of LK, followed by removing all twins but one.

* The result satisfies the unit test, even if the inputs only pass the join test (`U.Compound.WeakReduce.weak`). It is unique up to isomorphism (`Units.Image.Collapse.unique`).
* Twins may also be removed before the cut, or at the end of a whole tree of cuts. The results are the same (`U.Compound.collapse_first`, `U.CutTree.weak_iff_collapse`).
* On sequent proofs this step replaces the contraction of two axioms ⊤ by one axiom (`U.Gentzen.merge_iff`).

**A stored program.** `scripts/classical_propositional/unit_cut.py` calculates cuts on graphs that are stored as lists. `U.Program.run` is the same program as a function in Lean, for an arbitrary way to make the choices, and `U.Program.standard` gives its four strategies.

| Statement | Theorem |
|---|---|
| Whatever the program returns is a result of the calculation for LK | `G12.b4_sound` |
| The four standard strategies always return a result | `G12.b4_total` |
| In LK\*W, removing later twins at any time does not change what a standard strategy returns | `U.Program.standard_result`, `U.Program.Plan.result_same` |
| Removing the first twin and keeping a later one can change it, and so can the order in which one proof is stored | `U.Program.Examples.first_twin_matters`, `U.Program.Examples.order_matters` |

**Numbers of results.** The first two columns of numbers count classes, and the brackets contain the numbers of vertices. Names are in `U.Compound.Examples`.

| Cut | LK | LK\*W | Theorem |
|---|---|---|---|
| The axiom ⊤ against ⊤, ⊥ with ⊥ weakened | 1 [1] | 1 [1] | `lone_truth_cut` |
| Unused ⊤ and unused ⊥, beside p, p̄ and q, q̄ | 2 [2, 2] | 2 [2, 2] | `two_blank_ports` |
| ⊤ with two vertices against an unused ⊥ | 1 [2] | 1 [2] | `doubled_cut` |
| An unused ⊤ beside a ⊤ with two vertices, against an unused ⊥ | 2 [2, 2] | 2 [1, 2] | `doubled_context` |
| A literal cut that copies a ⊤ of the context | 2 [5, 6] | 1 [5] | `copied_counts` |
| ⊤ ∧ p against ⊥ ∨ p̄ | 1 [2] | 1 [2] | `guarded_cut`, `guarded_left` |
| The same with a separate axiom on q in the first proof | 2 [2, 4] | 2 [2, 4] | `guarded_mix_classes` |
| ⊤ ∧ p used twice, with a ⊤ in the context | 1 [6] | 1 [5] | `nested_copies_classes` |

**The order of cuts.** The example of §4 has four and two results here as well (`U.CutTree.Free.full_order`, `U.CutTree.Free.weak_order`). Constants give a second example. Join ⊥, p̄, p and ⊤, ⊤ ∧ p, p̄ by a cut e on ⊤, and the latter with ⊥ ∨ p̄, p by a cut f on ⊤ ∧ p. The middle proof consists of an axiom ⊤ and a proof of ⊤ ∧ p, p̄, combined by Mix. If e comes first, there is one result. If f comes first, there are two (`U.CutTree.Chain.constant_order`).

## 7. Statements that fail

| Statement | Counterexample |
|---|---|
| Every cut has a unique result | `Atomic.Grid.orientations_distinct` |
| A symmetric rule can copy both inputs of a literal cut at once | `Atomic.Grid.symmetric_not_nice` |
| LK\* is closed under cut elimination | `Compound.Examples.no_coverage` |
| LK and LK\*W without Mix are closed | `Compound.Examples.mixfree_obstruction` |
| The context can be divided between the uses of a contracted cut formula | `Compound.Examples.no_independent_split` |
| Cuts on different formulas can be made in any order with the same results | `CutTree.Example.order_dependence` |
| Every path of small steps ends | `Elementary.linked_limits` |
| A literal cut of two proofs in LK\*W, computed as in LK, stays in LK\*W with constants | `U.Compound.Examples.copied_singleton` |
| A cut with the axiom on ⊤, ⊥ returns the other input | `U.Gentzen.identity_fails` |

## 8. Modules

| Modules | Contents |
|---|---|
| `LKStarCut*.lean` | §1. `LKStarCutTarget.lean` has `compose`, `LKStarCutNice.lean` the proof that it is nicely coloured |
| `LKStarCompound*.lean` | §2. `LKStarCompoundSweep.lean` and `LKStarCompoundCalculate.lean` define the calculation, `LKStarCompoundReduce.lean` and `LKStarCompoundImage.lean` have the main theorems |
| `LKStarGentzen*.lean` | §3 and the comparison for trees. `LKStarGentzenStrategy.lean` defines the strategy, `LKStarGentzenSingle.lean` and `LKStarGentzenReplay.lean` have the main theorems |
| `LKStarTree*.lean` | §4 |
| `LKStarElementary*.lean` | §5. `LKStarElementaryRules.lean` defines the steps |
| `LKStarUnitE*.lean` | §6, without `LKStarUnitEmbed.lean`, `LKStarUnitExample.lean` and `LKStarUnitEStepwise*.lean` |
| `LKStarG12Sound.lean`, `LKStarG12Total.lean` | The program of §6 |

The Python programs that recompute the examples and test the calculation are listed in [Experiments](experiments.md).
