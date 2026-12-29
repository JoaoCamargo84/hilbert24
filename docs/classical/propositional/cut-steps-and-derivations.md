# Single steps and derivations with cuts

[Cut elimination](cut-elimination.md) compares complete cuts between cut-free proofs. This document goes further in two directions.

* [§§1–4](#1-single-steps) compare Gentzen's reductions and the calculation on graphs after every single step, also in the middle of a cut.
* [§§5–10](#5-derivations-with-cuts) treat derivations of LK with cuts at arbitrary places, above and below other rules. They say which rearrangements of such a derivation keep its results.

Names are in `PWS.LKStar.Stepwise` in §§1–4 and in `PWS.LKStar.Derivation` in §§5–10, unless another namespace is given. Both parts hold with and without ⊤ and ⊥, in LK and in LK\*W. The versions with constants have the same names in `PWS.LKStar.Units.Structural.Stepwise` and `PWS.LKStar.Units.Structural.Derivation`. [§4](#4-with--and-) lists the differences.

## 1. Single steps

One step is one move of the [strategy](cut-elimination.md#3-gentzens-reductions). Several cuts that come from one contraction pass a rule together.

**The proof side.** A state (`Ctl`) is a proof with the rules that the strategy has opened. For example, `send` is a group of cuts on its way up, `ctr` or `tensor` is a rule that the group has passed and that waits for its premises, `fire` is an ∧-rule on the cut formula whose premises are still being computed, `wait` stores the input of the second smaller cut while the first one runs, and `done` is a finished cut-free proof.

**The graph side.** A state is a state of the [small steps on graphs](cut-elimination.md#5-small-steps-on-graphs).

**Labels.** Moves on both sides have names from a common list.

| Label | In the proof | In the graph |
|---|---|---|
| `silent` | An equation on a cut-free part | Bookkeeping, for example deleting a link that is no longer supported |
| `take` | Choose the proof that is copied | Choose the receiver |
| `drop` | Erase a proof against a weakening | Erase an input |
| `cross` | Pass a rule | Pass the corresponding part of the graph |
| `split` | Meet a contraction of the cut formula | Split a marked formula |
| `plug` | Reach an axiom | Insert a copy |
| `meet` | Reach the ∧-rule on the cut formula | Reach the marked conjunction |
| `main`, `resume` | Start the first and the second smaller cut | the same |
| `close` | Finish a rule that was waiting | Put two parts together |

At a literal cut only the start and `plug` are visible, since the graph copies one link at a time and has no other structure there.

**The relation.** `Match` (compound cuts) and `Cast` (literal cuts) relate a state of the proof to a state of the graph. They are defined by one clause for each shape of the current states. They mention no future run and no set of results. `Meets` extends them to a tree of cuts.

> **Theorem** (`forward_bounded`, `reflect`). Let a state of the proof and a state of the graph be related. If one side makes a move that passes the check of [§2](#2-two-checks-that-are-needed), the other side can answer with some silent moves and one move with the same label, and the new states are related.

| Statement | Compound cut | Literal cut | Tree of cuts |
|---|---|---|---|
| The start is related | `match_start` | `open_literal`, `answer_literal` | `meets_start` |
| Every admitted step of the proof is answered | `forward_bounded` | `Cast.forward` | `forward_tree` |
| Every admitted step of the graph is answered | `reflect` | `Cast.reach` | `reflect_tree` |
| If one side has finished, the other one finishes by silent moves, with the same result | `exit_left`, `exit_right` | `Cast.settle` | `Journal.each` |
| One side can still finish iff the other can | `returns_together` | | |

The number of silent moves is bounded by a number that can be read off the state (`debt`). A single move of the proof can need many moves of the graph. If an ∧-rule of the context loses one side, the proof drops a whole branch, and the graph deletes its links one at a time.

The theorem on complete cuts in [Cut elimination](cut-elimination.md) follows from these single steps, for every tree of cuts and every order (`recovered`).

**What the relation can tell apart.** Every pending cut belongs to exactly one part of the graph (`Match.owned`). If the same formula occurs twice, once with and once without vertices, exchanging the two is detected (`Match.wrong_socket`). Names of vertices do not matter, and different parts may be renamed independently (`Match.alpha`). In the middle of a deletion the graph need not be the graph of any proof (`Faded.empty_fragment`).

## 2. Two checks that are needed

| Side | Kind of cut | Check | Excluded moves |
|---|---|---|---|
| Graph | compound | Each part that is still being processed has a vertex (`Lively`) | A split as at Mix, where one part has no vertex at all |
| Proof | literal | Each marked formula still has a vertex (`Vital`) | A contraction where one of the two marked copies is weakened |

No complete run is lost by these checks (`kept_iff`, `fair_iff`). Without them there is no such relation:

* `no_exact_entry` gives a cut on a conjunction where no relation answers all moves of the graph,
* `no_level` gives a literal cut where no relation answers all moves of the proof.

## 3. Limits

**Steps of LK that the strategy does not make.** After a contraction of the cut formula there are two cuts. The strategy moves both upwards into the same proof. One could also turn only one of them around. This leads to further results. Take the proof of p, p̄ from two axioms, a Mix rule and two contractions, and cut it against a copy of itself. Then the strategy gives eight vertices in every run (`Turned.eight`), and turning one cut gives twelve (`Turned.twelve`). So no correspondence with the graph calculation of [Cut elimination](cut-elimination.md) covers all typed steps (`no_unrestricted`).

**The order of the cuts.** In a tree the graph can start with any cut. In a sequent derivation a cut can only be reduced if no other cut is above it. So the derivation has to be chosen for the order (`Supports`, `root_blocked`). For the example with four and two results, a fixed derivation does not reach all of them (`lost_class`).

**Termination.** Moves that reorder formulas can be repeated forever, even if all checks hold (`endless`).

## 4. With ⊤ and ⊥

The theorems of §§1–2 hold in LK and LK\*W with constants. A Boolean parameter selects the calculus. The differences are:

* An axiom ⊤ is passed by a cut without being marked. A cut on ⊤ or ⊥ only has the move `drop`.
* After the last step of a cut there is one more state, `settle`. In LK\*W two vertices over the same ⊤ with the same neighbours are merged there, one pair at a time, with the label `merge`.
* The results at the end of a cut are compared by a relation (`Shows`) and not by an equality of stored data.
* `Redex.proper` and `Beat.proper` need the hypothesis `Fit`, and `Quiet.proper` and `Answer.proper` need a `Match`.
* `Derivation.cutoff_iff_run`, `Derivation.supported_orders`, `Derivation.assembled_matches` and `Derivation.missed_order` have no version with constants.

## 5. Derivations with cuts

A derivation is a proof in LK in which the cut rule may occur anywhere (`Gentzen.Code` with the judgement `LK`). The conclusion is a list, and equal formulas at different positions are different. `Raw` is the version with axioms on compound formulas and with ∨₀ and ∨₁. Its derivations are translated into the first form with the same cuts (`unfolds`, `cuts_code`), and nothing is lost (`written`).

**Eliminating one cut.** A cut is *ready* if no cut is above it. `Act π p q` says that q arises from p by the complete reduction of the ready cut at the place π. Everything else stays unchanged. Exactly this cut disappears.

**Schedules.** A *schedule* is a list of all cuts in which every cut comes after the cuts above it.

| Statement | Theorem |
|---|---|
| If there is a cut, there is a ready one | `some_ready` |
| Complete runs exist exactly along the schedules | `schedules`, `legal_iff_extension` |
| Whatever results were chosen so far, the schedule can be completed | `Program.extend` |
| Two ready cuts can be exchanged, with the same chosen results | `Act.diamond` |
| All schedules reach the same cut-free proofs | `schedule_independence` |
| Every derivation can be made cut-free by a finite path of typed steps | `normalization` |

## 6. The results on graphs

`Value p L F` says that the graph F is a result of the derivation p of L. It is defined by recursion on the rules of p.

| Last rule | Result |
|---|---|
| Axiom | One link |
| Exchange, weakening, ∨ | The same graph over the new conclusion |
| Contraction | The same graph, where both copies of the formula become one |
| Mix | The two graphs side by side |
| ∧ | The two graphs side by side, with all edges between the two conjuncts. Then the largest part that is a combinatorial proof is kept |
| Cut | Each result of the calculation for one cut, for some results of the two premises |

The last clause for ∧ matters only if a cut above has removed all vertices over one conjunct. The largest part is unique (`safe_greatest`), and if both conjuncts are used, nothing is removed.

> **Theorem** (`correspondence`). Let p be a derivation of L with cuts, and σ a schedule. A combinatorial proof Z is a result of p in the sense of the table iff the reductions along σ can end in a cut-free proof q with cp(q) ≅ Z.

| Statement | Theorem |
|---|---|
| Every derivation has a result | `value_total` |
| Every result passes the join test | `Value.image` |
| For a cut-free derivation the only result is its combinatorial proof | `value_free` |
| Only the isomorphism classes of the premises' results matter | `Value.map` |
| The two sides agree after every cut of a schedule, not only at the end | `boundaries`, `scheduled_correspondence` |
| The results on graphs do not depend on the schedule | `follows_value` |
| The results of a tree of cuts are recovered | `tree_iff`, `program_iff` |

For LK\*W with constants the results are exactly those of LK, with vertices over the same ⊤ merged (`G12.b2`).

## 7. Contexts

Let C be a derivation with a hole. The results of C(p) are found by choosing **one** result of p and using it at every place where C copies it (`through`).

```text
Value (C p) L H  ↔  ∃ q, Norm p q ∧ Value (C q) L H
```

So it is not enough to know which results occur at each formula of p separately. In `Rebracket.correlated` two formulas each have one or two links, but only the combinations (1,1) and (2,2) occur.

**Equality.** `Same L p q` says that p and q are derivations of L with the same set of results. It is preserved by all contexts (`Same.nest`). For cut-free proofs it is the equality of the [kernel theorem](local-moves.md) (`same_free`). A single cut-free proof can stand for p iff p has only one result up to equality (`sole_iff`).

This is one possible notion of equality for proofs with cuts. It is not claimed to be the finest reasonable one, and no list of laws is proved to generate it.

## 8. Which rearrangements keep the results?

| Rearrangement | Results | Theorem |
|---|---|---|
| Replace a cut-free part by an equal one | kept | `replace` |
| Apply an equation of cut-free proofs in which each subproof occurs once on both sides, also to subproofs with cuts | kept | `schema` |
| Exchange the two premises of a cut | kept | `same_turn` |
| Move an exchange of side formulas past a cut | kept | `same_side` |
| Replace a cut by one of its premises, if this premise introduces the cut formula by weakening and the other one uses the cut formula in all its results | kept | `same_lost` |
| Move a **weakening** of a side formula from a premise of a cut to below the cut | kept | `G12.b1_weakening` |
| Move a **contraction** of a side formula | kept | `G12.b1_contraction` |
| Move an **∨-rule** on side formulas | kept | `G12.b1_or` |
| Move a **Mix rule** | can change, even without a common result | `Mixing.not_same`, `Mixing.no_common` |
| Move an **∧-rule** | can change, even without a common result | `Joining.not_same`, `Joining.no_common` |
| Exchange two adjacent cuts | can change | `Rebracket.no_exchange` |

The first five rows are combined in `laws_sound`. The three rows on weakening, contraction and ∨ hold for both premises of the cut, in LK and in LK\*W, with and without constants (`G13.f1_full`, `G13.f1_weak`, `Units.G13.f1_full`, `Units.G13.f1_weak`).

*Why Mix and ∧ are different.* Let the cut formula be weakened in one premise. Then the other premise is erased. If this premise ends with a Mix rule, everything above the Mix rule is erased. If the Mix rule is moved below the cut, one of its two parts survives.

*Proof for contraction and ∨.* The calculation for a compound cut takes the graph of one premise apart. After the side rule there are more ways to do so, and for each of them one has to find a calculation before the rule. A side rule is described as a relation between blocks of formulas. If it is compatible with sums, with restriction to sets of links and with the balance at conjunctions (`Compound.Side.Law`), it can be pushed through the whole calculation in both directions (`Compound.Side.Moves.calculate`, `Compound.Side.traverse`).

## 9. Two bracketings

Take the three proofs L, M, R of [the example in Cut elimination](cut-elimination.md#4-finite-trees-of-cuts), with the cut e between L and M and the cut f between M and R. There are two derivations.

| Derivation | Classes of results | (links on a, links on b) |
|---|---:|---|
| (L · M) · R, with e above f | 4 | (1,1), (1,2), (2,1), (2,2) |
| L · (M · R), with f above e | 2 | (1,1), (2,2) |

(`Rebracket.counts`, `Rebracket.lost`.) In the second derivation the outer cut copies one result of the inner cut, so the links on a and on b are copied together.

*Turning* a cut past an adjacent one is a typed conversion (`Turn`). Two trees of cuts with the same proofs and the same cuts are connected by such turns (`turns_iff`), so every order of the cuts can be made possible (`every_schedule`). But by the table above the turns do not preserve the results. So choosing an order means choosing a derivation.

With constants there is a second example, with a cut on ⊥ and 1 and 2 classes (`Rebracket.constant_example` in the namespace with constants). It works even if only derivations in LK\*W are considered.

## 10. Single steps in a derivation, and termination

The relation of §1 also works in the middle of a derivation, under arbitrary rules and beside other cuts (`Meet`). Both directions hold for every admitted step (`Meet.forward`, `Meet.reflect`), and complete runs give the results of §6 (`checkpoints`, `follows_steps`, `follows_moves`). The statement `G12.b3` summarizes this for LK and LK\*W with constants.

| Statement on termination | | Theorem |
|---|---|---|
| Sequences of complete cuts end, and a sequence that cannot be continued has reached a cut-free proof | true | `termination`, `stuck_free`, `maximal_phases` |
| Every schedule leads to a cut-free proof | true | `normalization` |
| A finite path of single steps on graphs that cannot be continued ends in a result of the derivation | true | `finite_maximal` |
| All paths of single steps are finite | **false** | `endless`, `diverges` |

A smallest example for the last row is a cut on p̄ ∨ p between the axiom and its dual.

## 11. Limits

* All results belong to the strategy of [Cut elimination](cut-elimination.md#3-gentzens-reductions). By §3 arbitrary steps of LK can reach more.
* A derivation without Mix can have results that need Mix. There is no simple criterion for which results do not.
* Rules with shared contexts have to be written with contractions.

## 12. Modules

| Modules | Contents |
|---|---|
| `LKStarStepwise*.lean` | §§1–3. `LKStarStepwiseCtl.lean` has the states of the proof, `LKStarStepwiseMatch.lean` and `LKStarStepwiseCast.lean` the relation, `LKStarStepwiseLimits.lean`, `LKStarStepwiseLevel.lean`, `LKStarStepwiseOrder.lean` and `LKStarStepwiseFiner.lean` the counterexamples |
| `LKStarUnitEStepwise*.lean` | §4 |
| `LKStarDerivation*.lean` | §§5–10. `LKStarDerivationValue.lean` defines the results on graphs, `LKStarDerivationFollow.lean` compares them with schedules, `LKStarDerivationLaws.lean` has the laws, `LKStarDerivationRotate.lean` the example of §9 |
| `LKStarDerivationUnit*.lean` | The same with constants and for LK\*W |
| `LKStarG12Slots.lean`, `LKStarG12Plan.lean`, `LKStarG12Traverse.lean`, `LKStarG12Kinds.lean`, `LKStarG12Side.lean` | Side rules in §8 |
| `LKStarG13SideSlots.lean`, `LKStarG13SidePlan.lean`, `LKStarG13SideTraverse.lean`, `LKStarG13SideKinds.lean`, `LKStarG13SidePass.lean`, `LKStarG13Side.lean` | The same for LK\*W and with constants |
| `LKStarG12Twins.lean` | LK\*W against LK, §6 |
