# Comparison with Hughes and McKinley

[Cut elimination](cut-elimination.md) defines a calculation on combinatorial proofs that gives exactly the results of Gentzen's
reductions. Two other procedures exist in the literature. Hughes reduces cuts on arbitrary combinatorial proofs
(*Towards Hilbert's 24th problem*, ENTCS 165, 2006, §6). McKinley reduces cuts on expansion nets (*Canonical proof nets for classical
logic*, APAL 164, 2013). This document says what is proved about both and when the results agree.

Names are in `PWS.LKStar.Hughes` in §§1–6 and in `PWS.LKStar.McKinley` in §§8–9, unless another namespace is given. Formulas have no ⊤ and ⊥
before [§10](#10-formulas-with--and-).

## Summary

For a cut between X and Y write

* **G** for the results of the graph calculation (`Compound.Reduce`),
* **H** for the results of Hughes's procedure when garbage may be collected at any time (`Eliminate`),
* **E** and **L** for the results of the same procedure when garbage is collected before every step (`EliminateEarly`), or only at the end (`EliminateLate`).

Results are compared up to isomorphism over the fixed conclusion.

| Question | Answer |
|---|---|
| Does Hughes's procedure terminate with combinatorial proofs? | Yes, in every order. The lemmas and theorems of §§5–6 of the paper are proved, with complete proofs in place of the sketches ([§1](#1-hughess-procedure)) |
| Literal cut: is H = G? | Exactly if neither input contains a combinatorial proof that avoids the cut formula ([§2](#2-literal-cuts)) |
| Compound cut without Mix: is E = G? Do E and G meet? | An exact criterion for each question ([§3](#3-compound-cuts)). For every compound formula there are inputs with no common result |
| Is H = E, that is, does the time of collection not matter? | An exact criterion for all inputs ([§4](#4-the-time-of-garbage-collection)). Whether it can hold at a compound cut without Mix that both inputs use is **open** |
| Does Hughes's procedure leave the image of the sequent calculus, as McKinley writes? | No with Mix, yes without Mix ([§6](#6-hughess-procedure-and-the-sequent-image)) |
| Does every separated combinatorial proof come from a sequent proof, as Carbone writes? | No ([§7](#7-carbones-separated-proofs)) |
| Are McKinley's reductions correct, and do they end? | Yes. Example 15 of the paper has two slips ([§8](#8-mckinleys-reductions)) |
| Do they give the results G? | Neither relation contains the other ([§8](#8-mckinleys-reductions)) |

## 1. Hughes's procedure

**Couplings.** A `Coupling` has the data of a combinatorial proof, but it may be empty and the lifting condition may fail. The proofs use the
equivalent form `Linking Γ`, in which the vertices are pairs of a link and a sign (`linking_iso`, `coupling_iso`). `Lifts K` says
that the lifting condition holds among the links in K. The *hub* is the union of all such sets, and `Lax` says that it is not empty.

**Encoding.** `encode` puts X and Y side by side and joins the cut formulas to a conjunction A ⩓ Ā at a fresh root, with all edges between its two sides. The
result is always lax (`start_lax`). It is a combinatorial proof iff both inputs use the cut formula or neither does (`encoding_proof`).

**Steps.** A state is a coupling with a set of cut roots.

* *Projection.* `project h b` deletes all links with an end over the other conjunct.
* *Compound cut.* `reduceOr` treats (A ∨ B) ⩓ (Ā ∧ B̄), and `reduceAnd` the other orientation. Both join three projections by `conjoin`. The context is
  copied into each projection.
* *Literal cut.* `literal h false` inserts one projection into the other, and `literal h true` does the reverse. A simultaneous insertion agrees with every order of
  single insertions (`insertion_iterates`).
* *Garbage collection.* `Collects` deletes one link at which lifting fails.

| Hughes 2006 | Statement | Theorem |
|---|---|---|
| Lemma 5.2 | Every maximal sequence of deletions ends in the hub | `hub_well_defined` |
| Lemma 5.4 | The hub is the union of all nonempty sets of links that lift | `hub_eq_factors` |
| Lemma 6.1 | Both projections of a lax coupling at a conjunction are lax | `project_lax` |
| Lemma 6.2 | Both results of a literal cut in a lax coupling are lax | `literal_lax`, and `reduceOr_lax`, `reduceAnd_lax` for compound cuts |
| Theorem 6.3 | There is no infinite sequence of reductions | `reduction_terminates` |
| Theorem 6.4 | The same with garbage collection in between | `terminates` |

Each reduction lowers Hughes's measure, the number of ∧ and of non-outermost ∨, by exactly one (`Cut.measure`). A cut on A contributes twice
the number of connectives of A and one more (`rank_cut`), so all complete runs have the same number of reductions. Every maximal run
ends in a combinatorial proof of the conclusion (`maximal_run`), and results always exist (`eliminate_total`). H, E and L respect isomorphism
and do not depend on the order of the two inputs (`eliminate_exchange`, `early_exchange`, `late_exchange`).

*Proof of Lemma 6.1.* The paper sketches an induction. The Lean proof is direct. Suppose the projection has an empty hub. Then its links can be deleted one after another. Take from each
of them the end at which it failed, and from every other link an end over the deleted conjunct. As the coupling is nicely coloured, these choices contain a maximal clique. The image of a
maximal clique under a skew fibration is maximal, so the clique does not lie over the deleted conjunct alone. Consider its vertex that was deleted first. It failed at some leaf. By
maximality another vertex of the clique avoids this leaf, and it had to be deleted before, a contradiction.

The formalization requires that no link has an edge inside, which Hughes does not. This holds after every step. No counterexample to a
statement of the paper was found. The paper does not discuss that the results depend on the time of collection.

## 2. Literal cuts

Let the cut formula be a literal, and let m and n be the numbers of links of X and Y at it. The *spare part* of an input is the hub of the links that avoid the cut formula. `Spare P i` says that it is not empty, so
P contains a combinatorial proof that avoids the root i.

```text
hub of f¹[f²]  =  Y inserted into X  +  m copies of the spare part of X  +  the spare part of Y
hub of f²[f¹]  =  X inserted into Y  +  n copies of the spare part of Y  +  the spare part of X
```

This holds for m, n > 0 (`both_hit`), where + is disjoint union. The graph calculation never makes the additional copies.

> **Theorem** (`agreement`). At a literal cut H = G iff neither input has a spare part.

Proofs in LK\* without Mix have none (`mixfree_spare`), so on them the two procedures always agree (`mixfree_agreement`). There is also an exact answer for each single
result (`first_shared`, `second_shared`). With spare parts, f¹[f²] is a result of the graph calculation in one exceptional case only, and then in the
other orientation.

If an input does not use the cut literal, let U be the disjoint union of the spare parts of X and Y.

| Cut literal used by | G | H | E | L |
|---|---|---|---|---|
| X only, m links | Y | k + 1 copies of U for every k ≤ m | U | U, and m + 1 copies of U |
| Y only, n links | X | k + 1 copies of U for every k ≤ n | U | U, and n + 1 copies of U |
| neither | X and Y | U | U | U |

The theorems are `g8a_right`, `missed_right`, `missed_early`, `missed_right_late` and the same names with `left`, and `g8a_neither`. `shared_right`, `shared_left` and
`shared_neither` say when there is a common result.

The *separated variant*, in which Y is inserted into X without projections, is the graph calculation in the orientation that copies Y (`separated_compose`, `separated_compose_swap`).

## 3. Compound cuts

From now on the cut formula is compound and X and Y are proofs in LK\* without Mix, unless stated otherwise.

**No formula is safe.** For every compound cut formula there are two such inputs without any common result, at whatever time garbage is
collected (`compound_apart`). They use the cut formula as a single copy. Collecting garbage before every step gives the results G for all inputs with the cut formula A iff A is a literal (`early_agrees_iff`).

The reason is copying. Hughes projects the whole proof to each conjunct, so a link of the context can occur in both projections. Gentzen's reduction splits the context. A single
result of Hughes may also need a Mix rule (`twice`).

### Criteria

| Inputs | E = G iff | E ∩ G ≠ ∅ iff | Theorem |
|---|---|---|---|
| Any number of uses, unused leaves allowed | `Probes.Exact` | `Probes.Intersect` | `G12.a3`, `G12.a4`, `G13.e2_same`, `G13.e2_common` |
| Every leaf of the cut formula used exactly once | `Separate` on the two inputs, or `Clean` on the encoding | `Ordered` | `G13.e1`, `clean_agrees` with `G12.a1`, `ordered_contact` with `G12.a2` |
| Only one kind of connective in A or Ā, single copies | no port returns to itself | the same | `agreement_iff`, `contact_iff` |

All conditions are invariant under isomorphism (`G13.e1_invariant`, `G13.e2_same_invariant`, `G13.e2_common_invariant`), and the first two
rows are decidable for finite inputs (`G13.decideE1`, `G13.decideExact`, `G13.decideIntersect`). The later rows are special cases of the first (`G13.e2_single`, `G13.e2_pure`).

**Single uses.** Choose a connective w of the cut formula and suppose that some connectives are already reduced. Two links *hang together* if they are joined by an edge outside the cut, or if both have an end
at the same pending connective other than w. The step at w *shares* a link if links that hang together lead to both sides of the cut at w, or to both halves of its conjunction. Hughes's step would copy them.

* `Clean`: no connective shares a link when exactly the connectives above it are reduced.
* `Ordered`: the connectives can be reduced in some order, starting from the root, in which no step shares a link.
* `Separate T U i j` says the same as `Clean` about the tables of the two inputs, without putting them together.

*Why sharing is decisive.* A step that shares nothing keeps every link outside the cut and its edges (`firm_step`). If all steps are of this kind, the result follows every link through the cut, and this determines it
(`Joined.unique`). For the converse, compare the run with a second one in which no link is copied (`halve`, `merge`). A map from the first to the second collapses copies. If it identifies nothing at the end, then no step
shared a link. The count of links minus components, which is exact without Mix, excludes that a copy disappears again.

**Contracted cut formulas.** Here a copied link can become garbage later, so sharing alone decides nothing. The tests `Probes.Exact` and `Probes.Intersect` keep the names of the copies.

* A *ranking* lists the nodes of the cut formula, ancestors first, with a choice of orientation at each leaf. It acts on terms built from the names of the input links. A term may be excluded only if one of its ends has an unmet
  lifting condition. Full rankings correspond to the runs of early collection (`Fibres`, `Ranked`).
* A *rectangle* gives a set of permitted expansion labels for each root of the conclusion. It is *positive* if it belongs to every family that satisfies certain closure conditions (`Probes.Closed`) on the two inputs. The
  positive rectangles are those that contain a labelling from G (`Probes.spectrum_iff`).
* `Exact` asks for each full ranking for a positive rectangle that forces its incidences, and that no positive rectangle rejects all full rankings. `Intersect` asks for one positive rectangle that forces recognition by some full ranking.

These tests speak about the inputs only. They do not claim to be efficient. The computation in `G13.decideExact` uses that every calculation of G has a normal form in which each rule makes the marks smaller (`Compound.Side.norm_iff`), so
that all results form a computed finite list (`Side.results`).

**Conditions that are not enough.**

| Plausible condition | Fact | Theorem |
|---|---|---|
| Counting parts: remove the edges at the port and require one more component of links than the formula has conjunctions | **False** as a criterion for single copies. The cut formula of the counterexample is (p ∨ q) ∨ (p̄ ∧ q̄) | `G13.conjecture1_false` |
| No port returns to itself | Necessary for every compound formula with single copies, not sufficient if both connectives occur | `contact_no_loop`, `mixed_separates` |
| No bridge through the context joins the halves of a conjunction | Necessary for a common result if every leaf of the context is used at most once, not sufficient | `contact_unbridged`, `Gap.lost_conditions` |
| A common result implies E = G for single uses | False | `Gap.contact_only` |

### Examples

The cut formula is p ∨ p̄ in all of them except `identity_cut`, `Gap.cut` and `Gap.lost`. Numbers are numbers of links.

| Example | E | L | G |
|---|---|---|---|
| `delay`. X is the axiom, Y joins two axioms by ∧ | 1 | 2 | 1 |
| `identity_cut`. The identities of p ∧ q | 2 | 3, 3, 4 | 2 |
| `context`, `context_lists`. Two links of Y join the cut formula to p̄ ∨ p, a third avoids it | 3 | 5, 5, 6 | 2 |
| `twice`, `twice_lists`. Two links of Y use the leaf p̄ | 2, 4, 4 | 4, 4, 6, 6 | 2 |
| `Gap.cut`, cut on (p ∨ p̄) ∧ (p̄ ∧ p) | some in G, some not | | one class |
| `Gap.lost`, cut on (p̄ ∨ p) ∧ (p̄ ∨ p) | none in G | | one class |

In `delay` the results in E need no Mix and those in L need exactly one (`delay_mix`).

## 4. The time of garbage collection

Hughes allows garbage collection at any time. The set of results can depend on it.

> **Theorem** (`G13.e4`). For all inputs and all cut formulas, with or without Mix, H = E iff `Fibres.Timing` holds: every complete ranking of the inputs has a matching full ranking.

The condition mentions the two inputs only, is invariant under isomorphism (`G13.e4_invariant`) and is decidable (`G13.decideTiming`). `G12.a6` is the version for inputs that both use the cut formula.

| Use of the cut formula | Does the time matter? | Theorem |
|---|---|---|
| By neither input | Never | `time_unused` |
| By exactly one | Always | `time_one` |
| By both, literal cut | Never | `timing_iff` |
| By both, compound cut | Both cases occur | `time_used`, `sample_timed`, `G12.Fibres.Linked.timing`, `G12.Fibres.Delay.timing` |

Every result contains one from E and lies in one from L (`Mend.contains_early`, `Mend.within_late`).

The known examples in which the time does not matter at a compound cut that both inputs use all contain a Mix rule. Whether there is one without Mix is [open](../../../OPEN_QUESTIONS.md#1-does-the-time-of-garbage-collection-always-matter).

## 5. All small cuts

Consider compound cuts between proofs in LK\* without Mix that use every leaf, over one name, with at most two nested connectives per formula and at most four links in total (`Small`). Up to isomorphism, the names of the
roots and the order of the inputs there are exactly 308 (`Sample.sample_complete`, `Sample.sample_apart`). In each case G has one class (`Sample.small_single`).

| Statement | Number | Theorem |
|---|---:|---|
| E = G | 264 | `Sample.sample_counts` |
| E contains G and others | 12 | `Sample.sample_counts` |
| E and G have nothing in common | 32 | `Sample.sample_counts` |
| Results in E, and those that need a Mix rule | 332, 24 | `Sample.early_results` |
| Results in L, all of which need a Mix rule | 736 | `Sample.late_results` |
| Cuts at which L and G have a common result | 0 | `Sample.late_never` |
| Cuts at which the time of collection matters | 308 | `Sample.sample_timed` |
| Cuts that use every leaf of the cut formula once, with E = G, E ∩ G ≠ ∅ only, disjoint | 258, 0, 32 | `Sample.single_counts` |

With at most three links in total E = G always holds (`Sample.small_three`). The inputs come from the 1,923 proofs with at most three links within these bounds (`small_length`, `small_sound`, `small_apart`, `small_complete`). The lists
were written by a Python script, and Lean checks that they are complete and without repetitions. The criteria of §3 recover the three classes (`G12.Probes.sample_agreement`, `G12.Probes.sample_contact`).

These counts are proved twice, in the modules `LKStarAgreement*` and `LKStarG11Cut*`, with different methods.

## 6. Hughes's procedure and the sequent image

McKinley (§4.3.2) writes that a criterion for the combinatorial proofs that come from sequent proofs would be incompatible with Hughes's procedure, since the procedure does not stay in this class. The paper gives no example. By
[Which combinatorial proofs come from sequent proofs](image.md) the criterion is `JoinOK`.

```text
eliminate_joinOK : Eliminate f X Y Z → JoinOK X → JoinOK Y → JoinOK Z
eliminate_strong : under the same assumptions Z comes from LK* iff Covers Z
eliminate_free   : Z comes from LK without Mix iff Ω contains a conjunction or Z has one link
```

* **With Mix the claim is false.** Every step preserves the join test, in every order and at every time of collection. The proof uses `Tight`, a local form of the test: if w is adjacent to x and y and lies below the conjunction at which x and y part, then x and y are
  adjacent (`joinOK_iff_tight`).
* **Without Mix it is true.** In `Examples.claim_mixfree` two axioms avoid the cut formula. Hughes keeps both, and every result needs a Mix rule, while no result in G does. In `Examples.claim_late` both proofs use every leaf of p ∨ p̄ once. Then every result in L needs Mix and
  none in E does.

If the inputs fail the join test in the context, results can fail as well. At every cut formula there is such a cut (`Mend.hughes_refused`). If all context roots of both inputs pass, every result passes (`Mend.hughes_context`).

**Hughes's ten vertices.** The proof over p̄ ∧ p̄, q̄, (q ∨ q) ∧ ((p ∧ q) ∨ r) on page 41 of the paper uses every root and fails the join test at the outer conjunction (`Figure.fails`, `Figure.covers`). So no sequent
proof translates to it, with or without weakening and Mix (`Figure.no_sequent_proof`).

## 7. Carbone's separated proofs

Carbone (*A new mapping between combinatorial proofs and sequent calculus proofs read out from logical flow graphs*, Information and Computation 208, 2010) calls a combinatorial proof separated if no link joins two literals on different sides of a conjunction. The
paper calls it an open problem to find a criterion for the graphs of classical proofs. For combinatorial proofs the join test is one. Two claims of the paper are false (`Carbone`, in [LKStarCarbone](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarCarbone.lean)).

1. *Every separated combinatorial proof is the translation of a proof in LK* (p. 508, item 2). The paper's own Figure 5 is the ten-vertex proof with three formulas q̄ in place of one. It is separated and fails the join test (`Fig5.not_surjective`).
2. *One can always construct a proof in LK with the same links* (p. 505). Over p̄ ∧ q̄, p̄, q̄, r̄, p ∧ (q ∧ r) there is a separated combinatorial proof whose links come from no proof in LK, whatever edges are chosen (`Links.construction_fails`).

## 8. McKinley's reductions

A `State` has a list of cuts and a row of roots, all given by expansion trees. A cut is a pair of trees over dual formulas. `Good` says that it is a correct typed forest.

| Step | McKinley | Condition |
|---|---|---|
| `logical` | Proposition 56 | none |
| `yank` | Proposition 57 | the side over p̄ is a single wire |
| `contraction` | Proposition 58 | the copied wires contain the negative tree, avoid the positive one and form a subnet |
| `weak₁`, `weak₂` | Proposition 59 | the deleted wires contain the tree against the weakened one and split no other witness or cut |

The conditions allow more subnets than McKinley uses. The kingdom is the smallest subnet with a given root (`kingdom_subnet`, `kingdom_le`), and `subnet_iff_def32` compares subnets with Definition 32 of the paper.

| McKinley | Result | Theorem |
|---|---|---|
| Theorem 49. An annotated sequent is an expansion net iff it is AC-correct | **Proved** | `theorem49` |
| | AC-correctness is exactly niceness of the colouring | `correct_iff_nice`, `correct_iff_annals` |
| Proposition 48. Definition 43 gives the largest contiguous subnet of Definition 42 | **Proved** | `G12.a8` |
| Propositions 56–59 | **Proved.** The steps preserve correctness and the conclusion, where unused roots may lose their tree | `Step.good`, `Step.closure`, `Step.conclusion` |
| The contiguous empire satisfies the conditions for weakening | **Proved** | `contiguous_weak₁`, `contiguous_weak₂` |
| Lemma 60. A minimal cut can be eliminated in its kingdom | **Proved** | `lemma60` |
| Theorem 61. The strategy ends without cuts | **Proved**, with a different measure | `theorem61`, `terminates`, `normalizes` |

`correct_iff_nice` uses no sequentialization. A cycle of a switching gives an alternating cycle through different conjunctions, a shortest one carries an induced matching, and conversely.

### Comparison with the graph calculation

* **A result that G misses** (`Smaller.mckinley_not_g8b`). X proves p̄, (p ∧ p) ∧ q, q̄ and Y proves p, (p̄ ∧ p̄) ∧ r, r̄, both without Mix. McKinley copies only the two wires at the port of Y, and the link on r stays single. The result has six links. G copies whole proofs, and its two results have seven links
  each. They are also the results of Hughes. If the whole net may be copied, McKinley's reductions reach one of them (`whole_copy`).
* **A result that McKinley misses** (`Grid.g8b_not_mckinley`). For the cut between two contracted literals G has two results. Only sums over p̄ are ever split by McKinley's reductions, so one of the two is out of reach, whatever subnets are copied.
* **Yanking** has exactly the results of one orientation of the literal cut (`reaches_iff`, `reaches_iff'`). The other reductions are no completed phase of the graph calculation.
* **Several cuts.** On the tree with three nodes in which two orders of the cuts have four and two results, all complete runs of McKinley's reductions end in the same net (`ThreeNodes.class_count`).

<a id="example-15"></a>
**Example 15.** McKinley cuts a net against associativity. On page 44 of the arXiv version (1203.4084v1) three wires are shaded as the kingdom of the negative tree. They are not a subnet (`Example15.shaded_not_subnet`). The net on page 45 is not
AC-correct (`Example15.page45_incorrect`). The true kingdom contains one more wire. With it all nets are correct, and every complete run ends in the same net with six links. This is also the only result in G (`Example15.same_result`,
`Example15.steps_agree`). The net with five links that is printed on page 47 is correct, but no run reaches it, whatever subnets are copied, and it is not in G (`Example15.example15`). The general statements of the paper are not affected.

## 9. What the two notions of net share

By `correct_iff_annals` a typed forest with paired wires is AC-correct iff it presents a combinatorial proof, and then the join test and coverage hold automatically. So an expansion net is a combinatorial proof that passes the join test, uses every formula and is
written as a family of trees. On LK\* both identify the same proofs (`annalsIso_iff_netIso`, see [Local moves](local-moves.md)).

## 10. Formulas with ⊤ and ⊥

The names are relative to `PWS.LKStar.Units.Structural.G13`.

**Hughes's procedure.** Formulas with constants become formulas without them over two extra names (`dress`), and a ⊤-axiom becomes a link with a spare end. There are two reasonable rules for a cut of ⊤ against ⊥: the spare end is copied with its link, or it is dropped. Independently, equal
copies of a ⊤-axiom may be merged after a step or not. For all four combinations:

| Question | Answer | Theorem |
|---|---|---|
| Does it terminate with combinatorial proofs? | Yes | `Proc.i3`, `Proc.terminates` |
| Does it stay in the sequent image, with Mix? | For LK yes. For LK\*W yes if copies are merged, no otherwise | `Proc.i3`, `Copied.not_kept` |
| Early collection against the graph calculation at a cut on a literal, ⊤ or ⊥, for LK\* without Mix | They always agree | `Proc.strong_agree` |
| The same for all inputs | They agree iff at least one input uses its cut formula and no input that uses it has a spare part | `Proc.early_agreement` |

The two rules for constants have the same early results (`Proc.rules_agree`).

**McKinley's reductions.** A ⊤-axiom is a wire with one end, and ⊥ has no witness. If the cut formula was introduced by weakening, the cut is *void* and disappears with a closed set of wires that contains the tree on the other side. With these rules every reduction keeps
correct nets and their conclusion, and the strategy stops exactly at nets without cuts and voids (`Net.i4`, `Net.i4_results`). ⊤ may be contracted or not. If it may not, the copied subnet has to be the kingdom (`Net.i4_plain`). An arbitrary subnet can double a ⊤ (`Net.Copied.arbitrary_subnets`).

## 11. Modules

| Topic | Modules |
|---|---|
| Hughes: couplings, hub, steps, termination | `LKStarHughes` + `Target`, `Coupling`, `Hub`, `Clique`, `Project`, `Conjoin`, `Insert`, `Iterate`, `Rules`, `State`, `Measure`, `Rename`, `Alike`, `Encode` |
| Literal cuts | `LKStarHughes` + `Copies`, `Literal`, `Separated`, `Count`, `Orient`, `Cross`, `Agree`, `MixFree`, `Timing`, `Missed`, `Compare`, `Drawing` |
| Compound cuts and examples | `LKStarHughes` + `Examples`, `Table`, `Delay`, `Rounds`, `Blocks`, `Linear`, `Context`, `Twice`, `Single`, `Inherit`, `Copycat`, `Every`, `Names`, `Thread`, `Full`, `Few`, `Renamed`, `Exchange` |
| Evaluation of all results of a small cut | `LKStarHughes` + `Coded`, `Prune`, `Moves`, `Search`, `Derive`, `Check`, `Compose`, `Rigid`, `Twin`, `Verdict`, `Listed`, `Named` |
| The 308 cuts | `LKStarHughes` + `Sample`, `Tally`, `Half0`, `Half1`, `Counts`, `Packs`, `Edges`, `Fills`, `Options`, `Fit`, `Whole`, `Cover0`, `Cover1`, `Exact` |
| Single uses: `Clean`, `Ordered`, `Bridged` | `LKStarAgreement` + `Clean`, `Step`, `Compound`, `Whole`, `Literal`, `Fuse`, `Criterion`, `Ordered`, `OrderedInvariant`, `Contact`, `Trace`, `Bridge`, `Gap`, `Invariant` |
| Their converses | `LKStarG12Mass` to [LKStarG12Shared](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG12Shared.lean) |
| `Separate`, the refuted conjecture and the decision | [LKStarG13Separate](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13Separate.lean), [LKStarG13Balance](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13Balance.lean), [LKStarG13SeparateDecide](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13SeparateDecide.lean) |
| One kind of connective | `LKStarG11Cut` + `Trace`, `Loop`, `Needed`, `Tidy`, `Eager`, `Pure`, `Mixed` |
| Rankings and `Timing` | `LKStarG12` + `Strands`, `Incidence`, `PathRead` to `PathDecide`, `TimingWords`, `Timing`, `A6`, `TimingLinked`, `TimingDelay`, and [LKStarG13Rankings](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13Rankings.lean), [LKStarG13Timing](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG13Timing.lean) |
| Rectangles, `Exact` and `Intersect` | `LKStarG12` + `Windows`, `Corners`, `ProbeLaws` to `ProbeNamed`, `Spectrum`, `Criteria`, `A3`, `A4`, `A3Examples`, `A4Examples`, and `LKStarG13` + `Norm`, `Listing`, `Program`, `Rows`, `Contracted`, `ContractedCases` |
| Time of collection | `LKStarAgreement` + `Apart`, `Time`, `Delay`, `Between`, and `LKStarG11Cut` + `Time`, `Calm`, `Clock` |
| Partial results on the open question | `LKStarG12Bound` to [LKStarG12PeakChoice](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarG12PeakChoice.lean), namespace `G12.Outer` |
| The sequent image, the ten vertices, Carbone | `LKStarMcKinley` + `Tight`, `Preserve`, `Claim`, `Figure`, and [LKStarCarbone](../../../Logics/Classical/Propositional/ProofsWithoutSyntax/LKStarCarbone.lean) |
| McKinley: correctness | `LKStarMcKinley` + `Alternate`, `Shape`, `Nodes`, `Correct`, `Paths`, `Def32`, and `LKStarG12` + `Run`, `Divide`, `Kingdom`, `Hull` |
| McKinley: reductions and strategy | `LKStarMcKinley` + `Arms`, `Trees`, `Runs`, `Nets`, `Steps`, `Kingdom`, `Empire`, `Region`, `Strategy`, `Normal`, `Lemma60` |
| McKinley: comparison and Example 15 | `LKStarMcKinley` + `Reach`, `Smaller`, `Signed`, `Yank`, `Tree`, `Bound`, `Names`, `Sweep`, `Fine`, `Slim`, `Rows`, `Example15`, `Example15Run`, and the later modules of `LKStarAgreement` and `LKStarG11Cut` |
| With ⊤ and ⊥ | `LKStarG13` + `Dress`, `Worn`, `WornBack`, `Proc…`, `Net…` |

The modules `LKStarHughesHalf0`, `Half1`, `Cover0`, `Cover1` and the censuses in `LKStarAgreement` and `LKStarG11Cut` are evaluations in the kernel. They need 4 to 5 GB of memory each and several minutes. The imports allow at most two of them at the same time.
