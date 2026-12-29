# Local moves between sequent proofs

When do two sequent proofs have the same combinatorial proof? This document answers the question by local moves on proofs. Two proofs of a sequent have isomorphic combinatorial proofs iff such moves connect them.

The calculi and the combinatorial proof of a proof are defined in [Sequent calculi](sequent-calculi.md). Formulas have no constants here. [Units](units.md) has the same theorems with ⊤ and ⊥. Names are relative to `PWS.LKStar`.

## 1. The theorems

Each line is an equivalence. Two proofs of the same sequent Γ have isomorphic combinatorial proofs over Γ iff a path of the given moves connects them. Every proof on the path proves Γ.

| Calculus | Moves | Theorem |
|---|---|---|
| LK\* | the 24 permutations | `Perm.annalsIso_iff_permEq` |
| LK\*W | the 24 permutations, and garbage collection of any subproof | `Weak.annalsIso_iff_excEq` |
| LK\*W | the 24 permutations and the **marked moves** | `Weak.Marked.annalsIso_iff_markedEq` |
| LK | the 24 permutations, D, E, and garbage collection of any subproof | `Weak.Full.annalsIso_iff_excEqF` |
| LK | the 24 permutations, D, E and the marked moves | `Weak.Full.annalsIso_iff_markedEq`, `Weak.Full.annalsIso_iff_fPath` |

Without the Mix rule the paths can stay among proofs without Mix.

| Calculus | Moves | Theorem |
|---|---|---|
| LK\* with exactly k Mix rules | the 24 permutations. Every path keeps the number k | `MixFree.cpIso_iff_starPath` |
| LK\*W without Mix | the marked moves, with two equations in place of those that mention Mix | `Weak.Marked.annalsIso_iff_mfPath` |
| LK without Mix | the same with D and E | `Weak.Full.annalsIso_iff_mfPath` |
| LK without Mix, ∨₀ and ∨₁ | the same with one more equation | `Weak.Full.annalsIso_iff_bPath` |

* Garbage collection is not a local move, since it can delete arbitrarily large parts of a proof at once. The marked moves are local. They use two additional constructs in the middle of a path, a mark and an empty proof.
* Without additional constructs no finite set of local moves is enough. [Finite families of moves](finite-families.md) has this theorem, and it also shows how finite lists of schemes generate all moves of this document.
* The sequent is fixed, and its equal formulas are never exchanged. Take d ∧ d, d̄, d̄ and two proofs that link the left conjunct to the first and to the second d̄. Their combinatorial proofs are not isomorphic over the sequent.

For example, the second line in Lean, where `WProves p Γ` says that p is a proof of Γ:

```lean
theorem annalsIso_iff_excEq (hp : WProves p Γ) (hq : WProves q Γ) :
    (toCombinatorialProof hp).toData.Iso (toCombinatorialProof hq).toData ↔ ExcEq p q
```

## 2. Permutations

### The 24 families

Write r(π) for the application of a rule r to π. Let r, s be rules with one premise: ∨₀, ∨₁, ∨ or contraction. A move can be applied to any subproof and in both directions. Lean has 17 constructors for the 24 families, in the type `Perm.RStep`.

| Families | Move | Condition | Constructors |
|---|---|---|---|
| 10 | r(s(π)) = s(r(π)), one family for each unordered pair {r, s} | r and s act on independent occurrences | `uu` |
| 4 | Mix(r(π), ρ) = r(Mix(π, ρ)), and the same on the right | | `mixL`, `mixR` |
| 4 | ∧(r(π), ρ) = r(∧(π, ρ)), and the same on the right | r does not produce the conjunct | `andL`, `andR` |
| 1 | ∧_F(∧_G(π, ρ), σ) = ∧_G(∧_F(π, σ), ρ) or ∧_G(π, ∧_F(ρ, σ)), and the mirror images | the conjunct of F comes from π or from ρ | `aa00`, `aa01`, `aa10`, `aa11` |
| 1 | Mix(∧(π, ρ), σ) = ∧(Mix(π, σ), ρ) = ∧(π, Mix(ρ, σ)), and the mirror images | | `ma00`, `ma01`, `ma10`, `ma11` |
| 1 | Mix(π, ρ) = Mix(ρ, π) | | `mixComm` |
| 1 | Mix(Mix(π, ρ), σ) = Mix(π, Mix(ρ, σ)) | | `mixAssoc` |
| 1 | C_A(π) = C_A(π′) | π′ is π with the two copies of A exchanged | `ctrComm` |
| 1 | C_A(C_A(π)) = C_A(C′_A(π)) | three copies of A, the first two first or the last two first | `ctrAssoc` |

`Perm.Step` applies them in arbitrary contexts, and `Perm.PermEq` is the equivalence that they generate. The two moves on contraction change the addresses of everything above the copies.

> **Theorem.** For two proofs p and q of the same sequent in LK\* the following are equivalent: their combinatorial proofs are isomorphic (`Perm.annalsIso_iff_permEq`), their expansion nets are isomorphic (`Perm.deriv_netIso_iff_permEq`), and `PermEq (erase p) (erase q)`.

`erase` replaces explicit exchanges by addresses. An exchange of two equal formulas can change the proof, and the addresses record this.

**Proof.** [G4_PROOF.md](proofs/G4_PROOF.md) has the proof on paper. *Soundness:* a permutation does not change the net (`Perm.permEq_netIso`). *Completeness:* compare the nets of p and q and look at the last rule of p. Permutations bring q into a form with the same last rule and the same split of the context. Four lemmas do this.

| Last rule of p | Lemma | Lean |
|---|---|---|
| ∨₀, ∨₁, ∨ | The tree over the formula shows which rule was used, and that rule can be moved to the end | `Perm.forceOr` |
| Contraction | The contractions of a formula can be gathered at the end, and every split of the witnesses into two parts can be reached | `Perm.forceCtr` |
| Mix | If no link connects two parts of the sequent, the proof can be separated into a Mix of proofs of the parts | `Perm.separateMix` |
| ∧ | If the two sides are not linked, the ∧-rule can be moved to the end with exactly this split of the context | `Perm.forceAnd` |

The premises are determined by the net, and induction applies to the first proof (`Perm.permEq_of_annotate`). The first proof gets smaller, even if a contraction adds formulas to the premise.

**Examples.** Remark 4 of McKinley's paper is a positive instance (`Examples.remark4_permEq`). The two proofs of §5.1.1 of that paper have the same links, but no path of permutations connects them (`Examples.section511_not_permEq`).

On the [enumerated sample](experiments.md#permutations-in-lk), deleting any one of the 24 families splits at least one class. This calculation concerns the chosen list of moves. It does not minimize over alternative presentations.

## 3. Garbage collection

If weakening is used, some links of the drawing can be dead: they are not in the hub. Garbage collection removes them from the sequent proof.

`Weak.ε` computes the part of a proof that survives, by recursion on the proof. The input is a set of formulas that are declared dead. At an ∧-rule one of whose conjuncts disappears, the partner in the other premise is declared dead as well, and the two results are joined by a Mix rule. A contraction with one surviving copy disappears. The result `Weak.core` is a proof in LK\* of
a part of the sequent. `Weak.gc` adds weakenings for the formulas that have disappeared.

Only links that must disappear are removed. Take p, p̄, q ∧ r, r̄, u, ū and the ∧-rule whose left premise has the axiom p, p̄ and a weakened q, and whose right premise is a Mix of the axioms r, r̄ and u, ū. The link on r is dead, since nothing lies over q. The link on u has nothing to do with q and stays. It would be wrong to
delete the whole right premise. Hughes discusses this example (*Towards Hilbert's 24th problem*, §7).

| Statement | LK\*W | LK |
|---|---|---|
| The drawing of the surviving part is the hub of the drawing, for every set of formulas declared dead | `Weak.theoremA` | `Weak.Full.theoremA` |
| Collection of a subproof does not change the combinatorial proof | `Weak.lemmaG` | `Weak.Full.lemmaG_F` |
| Two proofs have isomorphic combinatorial proofs iff permutations (and D, E in LK) and collection connect them | `Weak.theoremB` | `Weak.Full.theoremBF`, `Weak.Full.hubIso_iff_excPath` |
| Two proofs have isomorphic combinatorial proofs iff permutations connect their cores | `MixFree.hubIso_iff_core_perm` | |

For the third statement note that p is connected to its collection, so only the cores have to be compared, and these are proofs in LK\*. [G5_PROOF.md](proofs/G5_PROOF.md) has the details.

**Full LK** has two more moves. They do not change the drawing.

* **E** expands an axiom. ax(A ∧ B, Ā ∨ B̄) = ∨(∧(ax(A, Ā), ax(B, B̄))), and the same for A ∨ B.
* **D** moves a contraction on a disjunction upwards. C_{A∨B}(∨(∨(π))) = ∨(C_A(C_B(π))), where π proves Γ, A, B, A, B.

In LK garbage collection is defined directly on the proof (`Weak.Full.gc`), and on proofs in LK\*W it gives the same result as `Weak.gc` (`Weak.Full.gc_ofW`).

## 4. Marks

Garbage collection can be split into local steps if proofs may contain two more constructs.

* A **mark** †_A on a formula of the conclusion of π says that the formula is dead. It does not change the conclusion.
* The **empty proof** ∗ has the empty sequent as its conclusion.

Proofs without them are called *ordinary*. The combinatorial proof of a marked proof is the hub that uses no link passing through a mark.

Write W_A for weakening. The moves can be applied in arbitrary contexts and in both directions. Greek letters stand for arbitrary proofs, also with marks. The last column has the numbers in the [article](../../../articles/classical-propositional/README.md).

| Move | | Article |
|---|---|---|
| **O1** | A weakening commutes with every rule that does not act on its formula: r(W_D π) = W_D r(π), W_D W_E π = W_E W_D π, Mix(W_D π, ρ) = W_D Mix(π, ρ), ∧(W_D π, ρ) = W_D ∧(π, ρ), and the mirror images | (1) |
| **O2** | C_A(W_A π) = π | (2a) |
| **O3** | ∨(W_A π) = ∨₁(π), ∨(W_B π) = ∨₀(π), ∨₀(W_A π) = W_{A∨B} π = ∨₁(W_B π) | (2b) |
| **O4** | ∧(W_A π, W_B ρ) = W_{A∧B} Mix(π, ρ) | (2c) |
| **M1** | ∧(W_A π, ρ) = ∧(W_A π, †_B ρ), and the mirror image | (3) |
| **M2** | A mark moves upwards. Through the rule that produces its formula: †_{A∨B} ∨(π) = ∨(†_A †_B π), †_{A∧B} ∧(π, ρ) = ∧(†_A π, †_B ρ), and in the same way for ∨₀, ∨₁ and contraction. Through any other rule, into the premise that contains the formula. Two marks commute, and a double mark is a mark | (4) |
| **M3** | †_A W_A π = W_A π | auxiliary |
| **M4** | †_A ax(A, Ā) = W_A W_Ā ∗ = †_Ā ax(A, Ā) | (5) |
| **M5** | Mix(π, ∗) = π = Mix(∗, π) | (6) |

In LK\*W the axioms in M4 are on literals, and O2 applies to literals and conjunctions. In LK they apply to all formulas.

> **Theorem** (`Weak.Marked.theoremL`, `Weak.Full.theoremL_F`). Every ordinary proof can be transformed into its garbage collection by the moves O1–O4 and M1–M5, all used from left to right.
>
> **Theorem** (`Weak.Marked.theoremC`, `Weak.Full.hubIso_iff_markedEq`). Two ordinary proofs of the same sequent have isomorphic combinatorial proofs iff the 24 permutations and the marked moves (and D, E in LK) connect them.

**Example.** Let U and V be the following proofs of d, d̄, c ∧ b, b̄. In U the ∧-rule has a weakened c on the left and the axiom on b on the right. V weakens the axiom d, d̄.

```
U = ∧( W_c ax(d, d̄), ax(b, b̄) )
  = ∧( W_c ax(d, d̄), †_b ax(b, b̄) )          M1
  = ∧( W_c ax(d, d̄), W_b W_b̄ ∗ )             M4
  = W_b̄ ∧( W_c ax(d, d̄), W_b ∗ )             O1
  = W_b̄ W_{c∧b} Mix( ax(d, d̄), ∗ )           O4
  = W_b̄ W_{c∧b} ax(d, d̄) = V                 M5, O1
```

Such a deletion of an axiom next to a weakened conjunct is derived in general (`Weak.Marked.derive_o5L`, `Weak.Marked.derive_o5R`). In some Lean comments it is called O5.

**Soundness.** Let A ∧ B be the formula of an ∧-rule, and suppose that nothing lies over A in the left premise. Then no vertex over B can lift the edges to A, so all links over B in the right premise are dead. This is the reason for O4 and M1. For every other move the two sides have the same drawing up to dead links.

**The theorem on collection** is an induction on the proof. A weakened conjunct marks its partner (M1), the mark moves up to the axioms (M2), the axioms disappear (M4), and the weakenings and empty proofs that remain are moved down (O1–O4, M5). [G5_LOCAL.md](proofs/G5_LOCAL.md) has the proof on paper for LK\*W and [G5_FULL.md](proofs/G5_FULL.md) for LK.

**The move D for other rules.** D is stated for the binary rule on both copies. The same is true if each copy of A ∨ B is introduced by any of the three rules ∨, ∨₀ and ∨₁. For all nine ordered pairs of rules the equation follows from the moves above, in every marked context (`G12.c6`, with every proof on the path a proof of the same sequent `G13.g1`). If the proof
has no Mix rule, the path needs none (`G13.g1_mixless`).

**Without marks but in special cases.** If garbage collection deletes no axiom, the moves O1–O4 suffice. This is Proposition P in [G5_LOCAL.md](proofs/G5_LOCAL.md), which is proved on paper only.

## 5. Without the Mix rule

Suppose that both proofs contain no Mix rule. Is there a path through proofs without Mix?

**LK\*.** Yes. Each permutation keeps the number of Mix rules (`MixFree.cpIso_iff_starPath`).

**Garbage collection creates Mix rules.** The core of a proof without Mix can need Mix rules. If none of the two proofs and none of the two cores has more than k Mix rules, then there is a path of permutations and collection through proofs with at most k (`MixFree.hubIso_iff_weakPath`, `MixFree.annalsIso_iff_weakPath`). Otherwise it can fail.

> **Example** (`MixFree.Obstruction.five_node_pair`). Let D and E be the axioms d, d̄ and e, ē, and consider
> P = ∧(W_a D, W_a E) and Q = ∧(W_a E, W_a D), both proofs of d, d̄, e, ē, a ∧ a. They have isomorphic combinatorial proofs. The path through a proof with one Mix rule exchanges D and E. There is no path of permutations and collection through proofs without Mix.

Each proof has five rules, and no example has fewer rules in either proof (`MixFree.obstruction_size`). For the proof that no path exists, read the axioms from left to right. Any proof of this sequent without Mix that is reachable from P has exactly the axioms D and E in this order. A collection step that would change it would need a Mix rule, and a permutation of two
∧-rules needs three premises.

**The marked moves** O4 and M5 mention Mix. The other moves do not change the number of ∧-rules (`Weak.Marked.Step.ands`, `Weak.Marked.oldPath_ands`), so without O4 and M5 the proofs U and V of §4, with one and no ∧-rule, are not connected. Two equations repair this.

```
∧(W_A π, W_B ∗) = W_{A∧B} π = ∧(W_A ∗, W_B π)
```

> **Theorem** (`Weak.Marked.hubIso_iff_mfPath`, `Weak.Full.hubIso_iff_mfPath`). Two ordinary proofs without Mix have isomorphic combinatorial proofs iff the 24 permutations, the marked moves and these two equations connect them, through proofs without Mix.

There is no condition on the cores. The path from P to Q above, for example, uses a contraction (`Weak.Marked.Tests.five_swap`, in general `Weak.Marked.swapK`). Write K_x(π, ρ) for ∧(W_A π, W_B ρ) on the copy x of F = A ∧ B.

```
K(P,Q) = C(W_F K₃(P,Q)) = C(K₃(K₂(∗,P),Q)) = C(K₂(K₃(∗,Q),P)) = C(W_F K₂(Q,P)) = K(Q,P)
```

*Idea of the proof.* Take a path that uses Mix. If the sequent contains a conjunction F, add enough weakened copies of F, and replace each Mix rule by an ∧-rule K on one of these copies. Each step of the path can be imitated with these conjunctions (`Weak.Marked.Step.sim`, `Weak.Marked.Steps.simulate`). At the end the copies are contracted. A disjunction is first
opened (`Weak.Marked.open_or`), and a sequent of literals needs a separate argument, since a proof without Mix then has only one axiom (`Weak.Marked.walk_literals`).

**Only the binary rule for ∨.** The rules ∨₀ and ∨₁ can be written as ∨ over a weakening. If all proofs on the path must have this form, one more equation is needed, ∨(W_B W_A π) = W_{A∨B} π (`Weak.Full.hubIso_iff_bPath`, with `Weak.Full.BStep`).

## 6. The moves as directed rules

Read O1–O4 and M1–M5 from left to right, as in §4. This gives 29 rules (`Weak.Full.LRule`), which can be applied in every context (`Weak.Full.LStep`). By the theorem in §4 they lead from every ordinary proof to its garbage collection. The following table says what remains true if one kind of move is deleted, both for paths that use the moves in both directions and for
directed paths.

| Deleted | Is every ordinary proof still equal to its collection? | Does it still reduce to it? |
|---|---|---|
| nothing | yes | yes |
| M3 | **yes** | **no** |
| any other one of O1, O2, O3, O4, M1, M2, M4, M5 | no | no |

All answers hold in LK and inside LK\*W (`G13.c1`, `G13.c1_base`, `Weak.Full.theoremL'_F`, `G12.c7`, `Weak.Full.no_directed_collection`).

**M3 is redundant as an equation.** The path without M3 uses only M1 and M2 from right to left (`Weak.Full.hubIso_iff_markedEq'`, `Weak.Full.annalsIso_iff_markedEq'`). A mark on a weakening can go back down through the rule that sent it up, together with the marks of the other inputs of that rule (M2). If only one conjunct of an ∧-rule is marked and both are weakened, M1 removes the mark.

**M3 is needed for directed paths.** The smallest example is a proof of d, d̄, e ∧ (y ∨ ȳ).

```
u = ∧( W_e ax(d, d̄), ∨(ax(y, ȳ)) )        collection of u = W_{e∧(y∨ȳ)} ax(d, d̄)
```

A mark can reach the axiom on y only through the disjunction, and M2 then marks both y and ȳ. M4 uses one of the marks. The other one remains on a weakening, and no rule except M3 removes it. In general, call a mark *stuck* if no link of the proof above it passes through its formula. No directed rule except M3 removes the last stuck mark of a proof (`Weak.Full.stuck_step`). The example has five rules, and no smaller
ordinary proof has this property, neither in LK\*W nor in LK (`Weak.Full.Directed.least_weak`, `Weak.Full.Directed.least`).

**The other moves are needed** (`G12.c1`, already with an example in LK\*W by `G12.c1_weak`). For each move there is a function of marked proofs that all other moves preserve. For O2, O3, O4, M4 and M5 a count of rules or literals is enough. For O1, M1 and M2 the function evaluates the proof in a small algebra.

**Termination.** The rules do not terminate (`G12.c2_termination`). Two adjacent weakenings can be exchanged forever (`G13.ww_loop`). There are also infinite paths without such exchanges. M1 can mark the same formula again and again (`G13.endless`), and M2 can remove the second mark each time, so finitely many proofs are enough (`G13.endless_cycle`).

**Confluence.** The rules are confluent (`G12.c2_confluence`, `Weak.Full.confluent`). They also have the Church–Rosser property modulo exchanges of adjacent weakenings or marks and the 24 permutations. If two marked proofs are connected by rules, their inverses and such exchanges, then rules lead from them to two proofs that differ by exchanges only (`Weak.Full.church_rosser`,
`Weak.Full.confluent_modulo`).

## 7. Modules

| Modules | Contents |
|---|---|
| `LKStarPerm.lean`, `LKStarCanon.lean` | §2: the 24 families, soundness and completeness |
| `LKStarWShift.lean`, `LKStarWRestrict.lean`, `LKStarWExcise.lean`, `LKStarWBinary.lean`, `LKStarWPadding.lean`, `LKStarWCollect.lean` | §3: garbage collection in LK\*W and its comparison with the hub |
| `LKStarWPaint.lean`, `LKStarWRotate.lean`, `LKStarWMinor.lean`, `LKStarWHubIso.lean`, `LKStarWCanon.lean`, `LKStarWAnnals.lean` | §3: permutations with weakening, contexts, the theorem for LK\*W |
| `LKStarM.lean` to `LKStarMRotate.lean`, with `LKStarMMove.lean`, `LKStarMLocal.lean`, `LKStarMCanon.lean` | §4: marks in LK\*W, soundness in contexts, the moves, collection by moves, the theorem |
| `LKStarFNorm.lean`, `LKStarFRotate.lean`, `LKStarFDE.lean`, `LKStarFMark.lean`, `LKStarFMove.lean`, `LKStarFCanon.lean` | §4: the same for LK |
| `LKStarFExcise.lean`, `LKStarFCollect.lean`, `LKStarFAgree.lean`, `LKStarFGarbage.lean`, `LKStarFExcEq.lean` | §3: garbage collection in LK |
| `LKStarFLRed.lean`, `LKStarFLocal.lean`, `LKStarFLGc.lean`, `LKStarFNoM3.lean`, `LKStarFLPrime.lean` | §§4, 6: collection by directed rules, and without M3 |
| `LKStarMixFree.lean`, `LKStarWMixFree.lean` | §5: counting Mix rules, the smallest failure |
| `LKStarMF.lean` to `LKStarMFCanon.lean`, `LKStarFMF.lean`, `LKStarFBin.lean` | §5: marked moves without Mix |
| `LKStarG9Directed.lean`, `LKStarG13DirectedLeast.lean` | §6: M3 is needed for directed paths, the least example |
| `LKStarG12Moves.lean`, `LKStarG13Moves.lean`, `LKStarG12Tame.lean` | §6: which moves are needed, infinite paths |
| `LKStarG12Reduct.lean`, `LKStarG12Confluent.lean`, `LKStarG13SpinNorm.lean`, `LKStarG13Modulo.lean` | §6: confluence |
| `LKStarG12Mixed.lean`, `LKStarG13Shortcut.lean` | §4: D for all rules of ∨ |

The proofs on paper are in [proofs](proofs/). The Lean comments cite their section numbers.
