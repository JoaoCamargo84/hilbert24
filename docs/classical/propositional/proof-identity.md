# The unified theorem on proof identity

Comparing the lengths of different presentations of one proof calls for a criterion of identity. In the sequent calculi studied here, a syntactic criterion and a graphical one agree. This document states the theorem for each calculus, with cut elimination on both sides, and lists where the agreement ends.

It combines the results of [Local moves](local-moves.md), [Which combinatorial proofs come from sequent proofs](image.md), [Units](units.md) and [Cut elimination](cut-elimination.md). Names without a prefix are in `PWS.LKStar.Unified`. The versions with ⊤ and ⊥ have the same names in `PWS.LKStar.Units.Unified`.

## 1. The theorem

Fix a calculus S and a sequent Γ.

> **Theorem.** The map that sends a proof of Γ in S to its combinatorial proof induces a bijection
>
> proofs of Γ in S, up to the moves of S ⟷ combinatorial proofs over Γ that pass the test of S, up to isomorphism over Γ.

* The *moves* are syntactic rewritings of sequent proofs.
* The *test* is a condition on the graph and mentions no sequent proof.
* An *isomorphism over Γ* renames the vertices of the combinatorial proof. It never moves the sequent.

The inverse map takes a combinatorial proof that passes the test to a sequent proof. The construction makes many choices, and by the theorem they do not matter.

In Lean a calculus is a `System`, with its proofs, its moves, its test, and proofs of the two facts that the theorem needs. `kernel` says that two proofs have isomorphic combinatorial proofs iff the moves connect them. `image` says that a combinatorial proof comes from a proof iff it passes the test.

| Part of the statement | Lean |
|---|---|
| The map on classes, defined without choices | `System.translate` |
| The inverse | `System.recover` |
| Both compositions are the identity | `System.recover_translate`, `System.translate_recover` |
| The bijection, and its value on a proof | `System.classes`, `System.classes_proof` |
| No other bijection has these values | `System.classes_unique` |
| The inverse does not depend on names of vertices or on the choice of the proof | `System.recover_congr`, `System.recover_graph`, `System.recover_unique` |
| Everything for one calculus | `Identity`, `System.identity` |

## 2. The calculi

For each row there is a theorem `<system>_identity`, for example `full_identity`.

Tests, for a combinatorial proof X with the set W of vertices:

* `Covers`: a vertex lies over each formula of Γ.
* `JoinOK`: the join test. For each conjunction in Γ, every connected component of the vertices over it meets both sides, and all edges between its two sides are present.
* `joins X`: the number of these components.
* `Unweakened`: a vertex lies over each formula of Γ, and in each component both parts of every disjunction are used.
* `UnitOK`: in each component every ⊤ carries at most one vertex.
* `HasConj Γ`: Γ contains a conjunction, used or not.

**Without constants.**

| System | Calculus | Mix | Moves | Test |
|---|---|---|---|---|
| `star Δ`, `strong Γ` | LK\*, on lists and on addresses | allowed | the 24 permutations | `Covers`, `JoinOK` |
| `starMixes Δ k`, `strongMixes Γ k` | LK\* | exactly k | the same, with k Mix rules in every proof | and \|W\| = 2(1 + `joins X` + k) |
| `unweakened Γ` | LK\* without ∨₀ and ∨₁ | allowed | the same without ∨₀ and ∨₁ | `JoinOK`, `Unweakened` |
| `unweakenedFree Γ` | the same | none | the same | and \|W\| = 2(1 + `joins X`) |
| `weak Γ` | LK\*W | allowed | permutations and marked moves | `JoinOK` |
| `weakFree Γ` | LK\*W | none | marked moves without Mix | `JoinOK`, and `HasConj Γ` or \|W\| = 2 |
| `weakCore Γ` | LK\*W, and the core has no Mix either | none | permutations and garbage collection, without marks | `JoinOK`, \|W\| = 2(1 + `joins X`) |
| `full Γ` | LK | allowed | permutations, D, E and marked moves | `JoinOK` |
| `fullFree Γ` | LK | none | the same without Mix | as `weakFree` |
| `fullBinary Γ` | LK without ∨₀ and ∨₁ | none | the same with the binary rule for ∨ only | as `weakFree` |

`weakFree` and `weakCore` differ. A proof without Mix can have a core that needs Mix, because an unused conjunction can join two unrelated parts.

**With constants.** The policy `narrow` contracts literals and conjunctions, the policy `wide` also ⊤. See [Units](units.md#1-the-calculi).

| System | Mix | Test |
|---|---|---|
| `star Δ` and `strong Γ`, policy `narrow` | allowed | `Covers`, `JoinOK`, `UnitOK` |
| `strong Γ`, policy `wide` | allowed | `Covers`, `JoinOK` |
| `starMixes Δ k` (`narrow`), `strongMixes Γ k` (`wide`) | exactly k | and (links) + (vertices over ⊤) = 1 + `joins X` + k |
| `weak Γ` | allowed | `JoinOK`, and `UnitOK` for `narrow` |
| `weakFree Γ` | none | and `HasConj Γ` or a single class |
| `full Γ` | allowed | `JoinOK` |
| `fullFree Γ` | none | and `HasConj Γ` or a single class |

**Other complete sets of moves.** `full_moves` and `weak_moves` list further presentations of the same equivalence: garbage collection, marked moves, marked moves without the empty proof, and exchanges of stored addresses. [Finite families of moves](finite-families.md) says which of them can be finite.

## 3. Maps between the calculi

A proof in LK\* is a proof in LK\*W, and a proof in LK\*W is a proof in LK. These inclusions keep the combinatorial proof (`Hom`), so they commute with the bijections of §1 (`Hom.square`) and are injective on classes (`Hom.injective`).

| Map | On classes |
|---|---|
| Lists to addresses | bijective (`starStrongEquiv`) |
| LK\* to LK\*W | onto the classes whose combinatorial proof has a vertex over every formula (`weak_from_strong`) |
| LK\*W to LK | bijective without constants (`weakFullEquiv`). With constants, onto the classes that satisfy `UnitOK` (`full_from_weak`) |
| LK\*W with contraction on ⊤ to LK | bijective (`wideFullEquiv`) |
| LK without constants to LK with constants | bijective on sequents without constants (`fromFreeEquiv`) |

So contraction on disjunctions and axioms on compound formulas add no new proofs up to the moves.

A bijection between two sequents carries a whole calculus along (`Relabel`, `System.along`). A bijection of a sequent with itself can change the class of a proof. This happens if the two p in p, p̄, p are exchanged (`Worked.swapped`).

## 4. Provability

| Statement | Theorem |
|---|---|
| Γ is valid iff it has a combinatorial proof | `hughes`, `listHughes` |
| Γ is valid iff it has a proof in LK, also without Mix | `paper_iff`, `paper_free_iff` |
| Γ is valid iff it has a proof in LK\*W, also without Mix | `weak_iff`, `weak_free_iff` |
| A single formula is valid iff it has a proof in LK\* | `star_formula` |
| p, p̄, q is valid and has no proof in LK\* | `star_incomplete` |
| ⊤, ⊥ is valid, with proofs in LK\*W and LK, and has no proof in LK\* | `truth_beside_falsity` in `Units.Unified` |
| The empty sequent is not valid and has no combinatorial proof | `empty_sequent` |

Completeness of LK\*W and LK is proved by a proof search in Lean (`search`). It does not follow from Hughes's theorem, since not every combinatorial proof comes from a sequent proof. On the other hand, a valid sequent always has some combinatorial proof that passes the join test. The combinatorial proofs outside the image are additional proofs of
sequents that have other proofs (`Worked.outside`).

## 5. Cut elimination on classes

A cut can have several results. So cut elimination is a relation between classes and not a function. It is the same relation on both sides of the theorem.

> **Theorem** (`System.Agrees.classes`). Take the classes of the given proofs and a class c of cut-free proofs. Some run of Gentzen's strategy on proofs of the given classes ends in c iff the graph calculation leads from the corresponding combinatorial proofs to the one of c.

`System.Agrees` states what has to be known about a procedure for this theorem: its calculation on graphs respects isomorphisms, and on the graphs of given proofs its results are the graphs of the syntactic results. The set of results does not depend on the chosen representatives (`System.Agrees.proof_iff`, `System.Agrees.graph_iff`).

| Input | Calculation on graphs | Theorems without constants | With constants |
|---|---|---|---|
| One cut | `Compound.Reduce`, for LK\*W with constants `U.Compound.WeakReduce` | `Cut.agrees`, `Cut.classes` | `Cut.full_agrees`, `Cut.weak_agrees` |
| A finite tree of proofs joined by cuts, in a prescribed order | `CutTree.Attains` | `Tree.agrees`, `Tree.classes` | `Tree.full_agrees`, `Tree.weak_agrees` |
| A derivation with cuts at any place, in any order that takes inner cuts first | `Derivation.Value` | `Fixed.classes`, `Fixed.scheduled` | `Fixed.classes` |

(`U.` stands for `PWS.LKStar.Units.Structural.`)

The three kinds of input are different. For a tree the order of the cuts comes first, and a derivation is assembled for it. The order can matter. For a derivation the term is given, and all its orders have the same results (`Fixed.schedule_free`).

**There is always a result.** One cut: `Cut.total`. A tree, if the order lists each cut once: `Tree.total_iff`. A derivation: `Fixed.nonempty`.

**Which calculi are closed under cut elimination?**

| Inputs | Do all results stay in the calculus? | Theorem |
|---|---|---|
| LK | Yes | `Cut.closed`, `Tree.closed` |
| LK\*W, without constants | Yes | `Cut.weak_agrees`, `Tree.weak_agrees` |
| LK\*W with constants | Yes, since equal vertices over ⊤ are merged at the end of a step | `Cut.weak_agrees`, `Fixed.weak_closed` in `Units.Unified` |
| LK\* without ∨₀ and ∨₁ | Yes | `Cut.unweakened_agrees`, `Tree.unweakened_agrees` |
| The same without Mix | Yes | `Cut.unweakenedFree_agrees`, `Tree.unweakenedFree_agrees` |
| LK\* | **No.** A formula can lose all its vertices | `strong_not_closed` |
| LK without Mix | **No.** The result can need Mix | `free_not_closed` |

**Which inputs have a result?** At a cut on a literal, all combinatorial proofs. At a compound cut the calculation needs the join test on both inputs, and this is exact. [Cuts outside the image](cuts-outside-the-image.md) extends the relation to all combinatorial proofs.

**Termination and uniqueness.** `termination` collects the following statements.

| Statement | Without constants | With constants |
|---|---|---|
| Every sequence of completed cuts ends in a cut-free proof | True | True |
| Some run reaches a cut-free derivation | True | True |
| A finite path of single graph steps that cannot be continued gives a result | True | True, `finite_maximal` |
| All sequences of single steps end | **False** | **False**, `diverges` |
| The two orders of the cuts in a tree have the same results | **False**, four classes and two classes (`Tree.order_counts`, `Tree.order_counts_proofs`) | **False**, `U.CutTree.Free.full_order`, `U.CutTree.Free.weak_order` |

A derivation has a unique result iff its result forms a single class (`Fixed.subsingleton_iff`).

**Derivations with cuts are not identified.** The theorem of §1 is about cut-free proofs. For a cut-free derivation the result of the calculation is its own class (`Fixed.cutfree`). `Fixed.same_iff` describes when two derivations with cuts have the same results. This is not proposed as a notion of equality for them.

**The choice of the procedure matters.** The results are those of Gentzen's reductions, with the strategy described in [Cut elimination](cut-elimination.md). Hughes and McKinley define other procedures. All of them lead from sequent proofs to graphs that come from sequent proofs (Hughes's only if Mix is allowed), but their results can differ. [Comparison with Hughes and McKinley](hughes-and-mckinley.md) says when they agree.

## 6. Worked examples

`LKStarG10Examples.lean` applies the theorem (namespace `Worked`).

| Example | Theorem |
|---|---|
| Two proofs in LK\* that differ by a permutation have the same class on both sides | `Worked.permuted` |
| Two proofs in LK\*W with 4 and 3 rules have the same class. Marked moves delete the ∧-rule, and permutations cannot | `Worked.erased` |
| A combinatorial proof of a valid sequent that comes from no sequent proof | `Worked.outside` |
| Two separate links. Without a conjunction in the sequent there is no proof without Mix. An unused conjunction makes one possible, but its core still needs Mix | `Worked.unhit` |
| Two vertices over one ⊤. This is a proof in LK and not in LK\*W, and it needs Mix | `Worked.twice_truth` |
| Four classes and two classes for the two orders of the cuts in one tree | `Worked.orders` |
| One proof followed through all calculi | `Worked.transported`, with constants `Worked.transported_star`, `Worked.transported_units`, `Worked.transported_wide` |
| Exchanging the two p in p, p̄, p changes the class of a proof | `Worked.swapped` |

## 7. Limits

| Statement | Status |
|---|---|
| LK\* proves every valid sequent | False, `star_incomplete` |
| A finite family of schemes without marks that moves subproofs as a whole generates the equivalence | False for LK, with and without Mix, with and without constants (`transport_incomplete`) |
| A finite family with marks and without the empty proof does | True for LK\*W without constants (`linear_kernel`), false with constants if ⊤ cannot be contracted |
| A finite family without marks that may exchange stored addresses does | True (`raw_kernel`) |
| Results stay in LK\*, or in LK without Mix | False, `strong_not_closed`, `free_not_closed` |
| The order of cuts in a tree does not matter | False, `Tree.order_counts` |

Not covered: first-order logic, and an equality of proofs with cuts. The strategy for cuts is the one of [Cut elimination](cut-elimination.md#3-gentzens-reductions). In [Single steps and derivations](cut-steps-and-derivations.md) weakening, contraction and ∨ of the side formulas are moved out of a premise of a cut without changing the results. For Mix and ∧ this is false.

**On the Lean statements.** Proofs live in `Type`. Combinatorial proofs live in `Type 1`, because their set of vertices is an arbitrary finite type, and the bijection relates two universes. `translate` makes no choices, and `recover` chooses a proof classically. The tests are finite conditions. The Python programs `scripts/classical_propositional/g6_image.py` and `scripts/classical_propositional/g7c_image.py` compute them and are tested, not verified.

## 8. Modules

| Module | Contents |
|---|---|
| `LKStarG10Quotient.lean` | `System`, `Identity`, `Hom`, `Relabel`, `System.Agrees` |
| `LKStarG10Free.lean`, `LKStarG10Units.lean` | The calculi as systems, and the maps between them |
| `LKStarG10Correct.lean`, `LKStarG10UnitCorrect.lean` | §4 |
| `LKStarG10Entry.lean` | The theorems `<system>_identity` |
| `LKStarG10Locality.lean` | Finite families as presentations |
| `LKStarG10Cut.lean`, `LKStarG10UnitCut.lean` | §5 |
| `LKStarG10Normal.lean` | Fragments, uniqueness, termination, the two orders |
| `LKStarG10Examples.lean` | §6 |
