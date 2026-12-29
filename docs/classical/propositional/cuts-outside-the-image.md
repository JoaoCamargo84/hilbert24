# Cuts outside the image, and cuts without weakening

[Cut elimination](cut-elimination.md) at a compound formula needs inputs that pass the join test, that is, inputs that come from sequent proofs. This document answers two questions about the domain of the calculation.

1. Can one cut arbitrary combinatorial proofs? Yes, after repairing the formulas at which the join test fails ([§§1–4](#1-the-domain-of-the-calculation)).
2. Are proofs without weakening closed under cut elimination? Yes for the unit-free fragment in [§5](#5-proofs-without-weakening). With constants the answer depends on which weakenings are allowed.

Both have versions with ⊤ and ⊥ ([§6](#6-with--and-)).

Names are in `PWS.LKStar.Mend` in §§1–3, `CutTree.*` and `Opaque.*` are in `PWS.LKStar`, and names in §5 are in `PWS.LKStar.Unweakened`, unless another namespace is given.

## 1. The domain of the calculation

At a literal the calculation has a result for every pair of combinatorial proofs. At a compound formula this is different.

> **Theorem** (`reduce_defined`). Let the cut formula be compound. The calculation has a result for X and Y iff both pass the join test.

The calculation takes a graph apart at all conjunctions of the sequent, also at those of the context. So a failure in the context is enough. Two examples show the possible places. Both use the combinatorial proof with ten vertices from Hughes's paper, over p̄ ∧ p̄, q̄, (q ∨ q) ∧ ((p ∧ q) ∨ r). It fails the join test at the third formula only (`Pairs.fails_once`).

| Example | Cut formula | Calculation | Without looking at the context ([§3](#3-leaving-the-context-alone)) | With repairs ([§2](#2-repairing-a-formula)) |
|---|---|---|---|---|
| `Pairs.context_pair` | p̄ ∧ p̄ | no result | result | result |
| `Pairs.port_pair` | the third formula itself | no result | no result | result |

## 2. Repairing a formula

**One repair.** Suppose that the join test fails at a formula of the sequent. Rebuild the proof at this formula: a literal stays, a disjunction is opened, and at A ∧ B the proof is projected to A and to B, both projections are rebuilt, and they are joined by a conjunction again. The context occurs in both projections, and its two copies are contracted. At the end useless links are deleted (`invert`). These are the operations of [Hughes's procedure](hughes-and-mckinley.md#1-hughess-procedure).

`Repair X z X'` allows this step only at a formula z where the test fails. Afterwards the test holds at z, and it still holds wherever it did before (`Repair.passes`). So repairs end, and they end exactly at the proofs that pass the test (`repair_terminates`, `repair_normal`).

**The extended cut.** `Cut f X Y Z` says: at a literal, Z is a result of the calculation. At a compound formula, some repairs of X and of Y, in any order, lead to X₀ and Y₀, and Z is a result of the calculation for X₀ and Y₀.

> **Theorem** (`total_relation`). This relation
>
> * agrees with the calculation if both inputs pass the join test, and at literals,
> * has a result for every pair of combinatorial proofs,
> * respects isomorphism.

At a compound formula every result passes the join test (`cut_joinOK`).

**Properties of repairs.**

| Statement | Theorem |
|---|---|
| The condition "only where the test fails" is needed. For every conjunction there is a proof that passes the test everywhere and changes if the conjunction is rebuilt | `good_root_changes` |
| The order of repairs can change the result. There are two orders that end in different proofs, both passing the test | `repairs_diverge` |
| So the extended cut can have results that depend on the order of repairs | `repairs_differ` |

*Reason.* Put two combinatorial proofs side by side, each with one failing formula. Repairing the first formula copies the second proof. If the second one has not been repaired yet, both copies are repaired later.

**Other candidates.** The three properties do not determine the relation. For example, one could allow every proof as a result whenever the test fails. With constants it is proved that this extension is the only one with a local rule ([§6](#6-with--and-)). Hughes's reduction does not have the first property: for every compound formula there are two inputs that pass the test, without a common result of the two procedures (`Pairs.hughes_refuted`).

**Hughes's procedure on inputs that fail.** It is defined for all combinatorial proofs, but its results need not pass the join test.

* If the test holds at all formulas of the two contexts, every result passes (`hughes_context`). Nothing is needed at the cut formula.
* For every formula there is a cut whose left input fails the test at one formula of the context, and every result fails it (`hughes_refused`). A part of an input that is a combinatorial proof by itself, fails the test and does not touch the cut formula stays in every result (`Hughes.eliminate_fails`).

## 3. Leaving the context alone

One can also try to calculate without taking the context apart. `Opaque.Shallow` does this. A formula of the context may be replaced by any formula whose graph fits the vertices over it (`Opaque.Refine`), so that the join test holds there. After the calculation the result is read over the original context.

| Statement | Theorem |
|---|---|
| This has a result iff the join test holds at the two cut formulas | `Opaque.shallow_defined` |
| It contains all results of the calculation | `Opaque.shallow_of_reduce` |
| If every leaf of the cut formula is used exactly once in both inputs, it has no other results | `Opaque.shallow_once` |
| In general it has more, even for two proofs in LK\* without Mix | `Opaque.Shift.shallow_apart`, `Opaque.Shift.conjecture_false` |

In the counterexample the context contains (p ∧ p̄) ∧ p. The refinement may read this as p ∧ (p̄ ∧ p). The input passes the test under both readings. After the cut on p ∧ q the result passes only under the second one, so the additional result is not in the image.

## 4. Trees of cuts between arbitrary combinatorial proofs

The theorems on [finite trees of cuts](cut-elimination.md#4-finite-trees-of-cuts) can be separated by what they need. Let C be any relation used for a single cut.

| C is | Then for arbitrary combinatorial proofs | Theorem |
|---|---|---|
| arbitrary | every sequence of cuts ends, and each cut is made once | `CutTree.Free.termination` |
| total | every order of the cuts has a result | `CutTree.Free.normalize`, `CutTree.Free.cut_elimination` |
| invariant under isomorphism | the results of an order depend only on the classes of the inputs | `CutTree.Free.order_classes` |

The extended cut of §2 has all these properties. On inputs that pass the test it gives the results of the earlier theorems (`CutTree.Free.outcome_agrees`).

What is lost is the connection with sequent proofs. The result of a tree need not pass the test, for instance if there is no cut (`CutTree.Free.image_fails`). It does pass if the last cut is compound (`CutTree.Free.compound_last`).

## 5. Proofs without weakening

LK\* has no weakening rule, but the rules ∨₀ and ∨₁ contain a weakening. Consider LK\* with the binary rule for ∨ only.

**The test.** `Image.Unweakened X` says that every formula is used, and that in each component both sides of every disjunction are used.

| Statement | Theorem |
|---|---|
| X passes the join test and is unweakened iff X comes from a proof in LK\* without ∨₀ and ∨₁ | `Image.unweakened_iff` |
| Then every proof in LK\* of X is of this kind | `Image.unweakened_every` |
| The same with exactly k Mix rules | `Image.unweakened_mixes_iff` |

**Closure.** Let all inputs be unweakened.

| Statement | Theorem |
|---|---|
| Every result of a cut is unweakened | `reduce` |
| If the inputs have no Mix, the results have none | `reduce_mixfree` |
| Both hold for every state of a finite tree of cuts, in every order | `run_light`, `run_pure`, `cut_elimination`, `cut_elimination_mix` |
| On sequent proofs, after each complete cut there is a proof without weakening again | `phase`, `program` |

This does not depend on the choices in the calculation. If the cut formula is unweakened in both inputs, every formula of the context keeps the shape of its witness.

**Limits.**

* Both inputs have to be unweakened. In example A of [Cut elimination](cut-elimination.md#2-compound-cuts) only one of them is, and the result does not use all formulas (`one_side`).
* A cut does not remove a Mix rule. In example B both inputs are unweakened, one has a Mix rule, and so does the result (`mix_stays`).
* During a cut Gentzen's strategy does use weakening. If the cut formula does not occur in one premise of an ∧-rule or a Mix rule, this premise is weakened by the context of the other proof (`idle_branch`). The weakenings are contracted later.

## 6. With ⊤ and ⊥

Names are in `PWS.LKStar.Units.Structural.G13.Total` for the extended cut and in `PWS.LKStar.Units.Structural.G13.Whole` for proofs without weakening.

**The extended cut.** `Extends R S` says that R agrees with the calculation S where S is defined, always has a result, and respects isomorphism.

| Statement | Theorem |
|---|---|
| There is such a relation for LK and one for LK\*W | `total_relation`, `weak_total_relation` |
| Suppose in addition that an input that fails the test may be repaired first, at any one formula where it fails (`Local`). Then the relation is unique | `cut_only`, `weakCut_only` |
| Without the last condition it is not. The definition by cases, which allows every result where the calculation has none, is another extension, and it violates the condition | `cases_total`, `cases_not_local` |

`fork_result` is an example in which the first input fails the test. The calculation has no result, and the extended cut has one.

**Proofs without weakening.** ⊥ can only be introduced by weakening. So "without weakening" can have three meanings.

| Reading | Closed under cut? | Theorem |
|---|---|---|
| *Strict.* No weakening at all, so ⊥ cannot be used | **Yes**, in LK and LK\*W, also with Mix. Without Mix in the inputs there is none in the results | `strict_cut`, `strict_weak`, `strict_fair` |
| *Hollow.* Only formulas that no proof can use may be weakened, such as ⊥ and p ∧ ⊥ | **Without Mix yes. With Mix no** | `hollow_cut_fair`, `hollow_weak_fair`, `Mixed.not_closed` |
| *⊥-rule.* Only ⊥ itself may be weakened, and there are no rules ∨₀ and ∨₁ | **No**, with and without Mix | `Rule.not_closed` |

For the first two readings there is a test on the graph (`Unused`), and it characterizes the combinatorial proofs of these derivations (`strict_iff`, `image_iff`).

In `Mixed.not_closed` a cut on ⊤ joins ⊤, p, p̄ and ⊥, q, q̄. The first proof uses all its formulas, but ⊤ and the link on p are combined by Mix. The result is the second proof, and p is not used. In `Rule.not_closed` a cut on ⊤ joins ⊤, p, p̄, ⊥ ∧ ⊥ and ⊥, q, q̄, and both proofs are without Mix. In every result p and p̄ are unused.

## 7. Modules

| Module | Contents |
|---|---|
| `LKStarMendRoot.lean`, `LKStarMendInvert.lean`, `LKStarMendTotal.lean` | The join test at one formula, one repair, the extended cut |
| `LKStarOutsidePairs.lean` | The examples of §1 |
| `LKStarAgreementOrder.lean`, `LKStarAgreementGuest.lean`, `LKStarG11CutBeside.lean`, `LKStarG11CutDouble.lean`, `LKStarG11CutIsland.lean`, `LKStarG11CutRepair.lean` | Order of repairs, Hughes's procedure on inputs that fail |
| `LKStarSkewCompose.lean`, `LKStarRefine.lean`, `LKStarOpaque.lean` | Skew fibrations compose, changing the context, the calculation of §3 |
| `LKStarAgreementShallow.lean`, `LKStarOpaqueRun.lean`, `LKStarOpaqueApart.lean` | Agreement for single uses, the counterexample |
| `LKStarOutsideTree.lean` | Trees of arbitrary combinatorial proofs |
| `LKStarUnweakened*.lean` | §5 |
| `LKStarG13Fork.lean`, `LKStarG13TotalCut.lean` | The extended cut with constants |
| `LKStarG13Whole*.lean` | Proofs without weakening, with constants |
