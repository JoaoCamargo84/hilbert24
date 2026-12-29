# Formulas with ⊤ and ⊥

This document extends [Local moves](local-moves.md) and [Which combinatorial proofs come from sequent proofs](image.md) to formulas with the constants ⊤ and ⊥. Most statements stay true. The changes come from one fact: a proof in full LK can use the same ⊤ several times, and a proof in LK\*W cannot.

Names starting with `Units.` belong to `PWS.LKStar.Units`. As in the other documents, `U.` stands for `PWS.LKStar.Units.Structural.`

## 1. The calculi

There is one new axiom, which proves the sequent ⊤. The dual of ⊤ is ⊥. There is no axiom and no rule for ⊥ except weakening, so nothing is ever proved from ⊥.

| Calculus | Axioms | Contraction on | Weakening |
|---|---|---|---|
| LK\* | literals, ⊤ | literals and conjunctions | none |
| LK\*W | literals, ⊤ | literals and conjunctions | all formulas |
| LK | all formulas, ⊤ | all formulas | all formulas |

In Lean LK\*W has a parameter `Policy`. The policy `narrow` is the calculus in the table, and `wide` also allows contraction on ⊤. In the wide calculus every combinatorial proof of a proof in LK can be reached.

**The combinatorial proof.** An axiom ⊤ gives one vertex over ⊤, which forms a class of its own. Hughes's definition allows this. No vertex lies over ⊥. An axiom on ⊤, ⊥ in LK stands for the axiom ⊤ with ⊥ weakened. The rest of the definition is as in [Sequent calculi](sequent-calculi.md#3-the-combinatorial-proof-of-a-proof).

**The vertices over ⊤ are needed.** One might try to leave them out, since they carry no information about literals. Consider two proofs of p ∧ ⊤, p̄, p̄. In P each of two axioms p, p̄ is joined with its own ⊤, and the two copies of p ∧ ⊤ are contracted. In Q the two copies of p are contracted first and then joined with a single ⊤.

| Proof | Expansion of p ∧ ⊤ | Vertices | Edges |
|---|---|---:|---|
| P | (x ∧ 1) + (y ∧ 1) | 6 | x–t and y–u |
| Q | (x + y) ∧ 1 | 5 | x–t and y–t |

The two proofs are different, in the combinatorial proof and in the expansion net (`Units.Examples.repaired_distinct`, `Units.Examples.ordinary_distinct`). Without the vertices over ⊤ both drawings would be equal, and none of them would be a combinatorial proof, since the vertices over p could not lift the edge to ⊤ (`Units.Examples.naive_iso`,
`Units.Examples.naive_not_skew`).

## 2. When two proofs have the same combinatorial proof

Two proofs of the same sequent have isomorphic combinatorial proofs over the sequent iff the following moves connect them.

| Calculus | Moves | Theorem |
|---|---|---|
| LK\* | the 24 permutations, without any new family | `Units.annalsIso_iff_permEq` |
| LK\* with exactly k Mix rules | the same through proofs with k Mix rules | `Units.Perm.annalsIso_iff_starPath` |
| LK\*W, both policies | permutations and garbage collection | `U.Weak.annalsIso_iff_excEq` |
| LK\*W, both policies | permutations and marked moves | `U.Weak.Marked.annalsIso_iff_markedEq` |
| LK | permutations, D, E and garbage collection | `U.Weak.Full.annalsIso_iff_excEqF` |
| LK | permutations, D, E and marked moves | `U.Weak.Full.annalsIso_iff_markedEq` |
| LK\*W without Mix, both policies | marked moves without Mix | `U.Weak.Marked.annalsIso_iff_mfPath` |
| LK without Mix | marked moves without Mix | `U.Weak.Full.annalsIso_iff_mfPath` |

The moves are those of [Local moves](local-moves.md) with three changes.

* **A marked ⊤** becomes a weakening over the empty proof: †_⊤ ⊤ = W_⊤ ∗. This is the only new marked move (`mTruth` in the code).
* **E for constants.** ax(⊤, ⊥) = W_⊥ ⊤.
* **M4 for compound axioms is dropped.** Without constants a mark on one side of an axiom on A, Ā makes the whole axiom disappear. With constants this is false. If ⊥ is marked in the axiom on ⊤, ⊥, the vertex over ⊤ stays (`U.Image.Examples.erase_bottom`). So a marked axiom has to be expanded with E first.

**Expansion nets.** McKinley's nets contain ⊤ as a constant 1 without a name. For LK\* isomorphism of combinatorial proofs agrees with isomorphism of nets, both if the axioms ⊤ carry names (`Units.annalsIso_iff_netIso`) and if they do not (`Units.annalsIso_iff_ordinary`). The names of the ⊤ can be reconstructed, because two witnesses that differ only in such names can be exchanged.

**What changes in the proofs.** Recovery of a net from its graph works as before, because every part of a proof has a vertex, also one that consists only of ⊤. A Mix can separate a group of ⊤ from the rest. A contraction on ⊤, if it is allowed, collects a multiset of vertices over the same leaf. For LK\*W and LK garbage collection is computed as before. Its last step compares two
cores by permutations, and that is the theorem for LK\*, extended to multisets over ⊤.

## 3. The image

The input is a combinatorial proof X over the sequent Γ. The conditions `Covers` and `JoinOK` are those of [the test without constants](image.md#1-the-test). There is one new condition.

**`UnitOK X`**, the *unit test*. Visit each formula of Γ from the outside. At a disjunction, continue on each side separately. At a conjunction, split the vertices into connected components and continue with each component and each side separately. Whenever this ends at ⊤, there must be at most one vertex.

So in one use of a conjunction each ⊤ inside it is used at most once.

Write P for the number of links, S for the number of single vertices over ⊤, and J for `joins X`, the number of components summed over all conjunctions.

| X comes from | iff | Theorem |
|---|---|---|
| a proof in LK\* | `Covers X`, `JoinOK X` and `UnitOK X` | `Units.Image.list_image_iff`, `Units.Image.strong_image_iff` |
| a proof in LK\* with exactly k Mix rules | the same, and P + S = 1 + J + k | `Units.Image.list_image_mixes_iff` |
| a proof in LK\*W | `JoinOK X` and `UnitOK X` | `U.Image.weak_image_iff` |
| a proof in LK | `JoinOK X` | `U.Image.full_image_iff` |
| a proof in LK\*W or LK without Mix | the same condition as above, and Γ contains an ∧ or P + S = 1 | `U.Image.weak_image_mixfree_iff`, `U.Image.full_image_mixfree_iff` |

Examples for LK\*:

| Sequent | Graph | P | S | J | Answer | Theorem in `Units.Image.Examples` |
|---|---|---:|---:|---:|---|---|
| ⊤ | two single vertices | 0 | 2 | 0 | no | `doubled_rejected` |
| ⊤ ∧ ⊤ | one vertex joined to two | 0 | 3 | 1 | no | `star_rejected` |
| ⊤ ∧ ⊤ | two separate edges | 0 | 4 | 2 | with 1 Mix rule | `disjoint_edges` |
| ⊤, ⊤ | one vertex over each | 0 | 2 | 0 | with 1 Mix rule | `distinct_roots` |
| ⊤ ∨ ⊥ | one vertex over ⊤ | 0 | 1 | 0 | without Mix | `omitted_zero` |
| p ∧ ⊤, p̄, p̄ | P of §1 | 2 | 2 | 2 | with 1 Mix rule | `first_profile` |
| p ∧ ⊤, p̄, p̄ | Q of §1 | 2 | 1 | 1 | with 1 Mix rule | `second_profile` |

The first two graphs come from proofs in LK but not in LK\*W (`U.Image.Examples.separation`, `U.Image.Examples.fan_separation`). The second one separates the calculi even without Mix.

**Idea of the proof.** The structure is as [without constants](image.md#3-how-the-proof-goes). The names of the links are now the classes of the colouring. In the splitting lemma a single vertex over ⊤ never links two conjunctions, so the hypothesis of the matching theorem still holds. If no conjunction is left, remove one link or one ⊤ at a time and combine the pieces with Mix rules.
For LK\*W and LK remove the formulas without a vertex, apply the theorem for proofs without weakening, and weaken again.

**Cost.** Both conditions can be tested in O(m + n² + L(1 + n²)) steps for n vertices, m edges and L nodes of the formulas. The program is `scripts/classical_propositional/g7c_image.py`. It is tested and not verified.

## 4. Statements that fail

| Statement | Counterexample |
|---|---|
| LK\*W and LK have the same image | ⊤ with two vertices, `U.Image.Examples.separation`. Without Mix, `U.Image.Examples.fan_separation` |
| Every proof in LK can be written with one vertex for each ⊤ | `U.Image.Examples.contracted_truth`, `U.Image.Examples.contracted_full` |
| A mark on one side of an axiom deletes the axiom | `U.Image.Examples.erase_bottom` |
| The vertices over ⊤ can be left out | `Units.Examples.naive_not_skew` |
| With marks there is a finite family of schemes for LK\*W without the empty proof | False with constants, true if ⊤ may be contracted, see [Finite families](finite-families.md) |

## 5. Comparison with formulas without constants

The theory with constants extends the one without them. If a sequent contains no constant, both give the same graphs, the same isomorphisms and the same moves.

| Statement | Theorem |
|---|---|
| The translations of a proof in LK\* agree | `Units.UnitFree.annals_embed` |
| Two proofs in LK\* are related by the old permutations iff they are related by the new ones | `Units.UnitFree.permEq_iff` |
| The image tests agree, and the unit test holds | `Units.Image.conservative_image`, `Units.Image.conservative_mixes` |
| The translations of a proof in LK\*W and in LK agree | `U.FromFree.annals_weak`, `U.FromFree.annals_full` |
| A proof in LK\*, read in LK\*W, keeps its combinatorial proof | `U.Image.Narrow.annalsG7` |

## 6. Cuts

[Cut elimination](cut-elimination.md#6-formulas-with--and-) has the results on cuts. A cut on ⊤ against ⊥ is new. Nothing lies over ⊥, so one premise survives and the other is erased.

## 7. Modules

| Modules | Contents |
|---|---|
| `LKStarUnitSyntax.lean` to `LKStarUnitExample.lean` | LK\* with constants: syntax, recovery of nets, combinatorial proofs, names of ⊤, the example of §1 |
| `LKStarUnitPerm.lean`, `LKStarUnitCanon.lean`, `LKStarUnitCount.lean` | The 24 permutations for LK\* |
| `LKStarUnitEmbed.lean`, `LKStarUnitSites.lean`, `LKStarUnitConservative.lean` | Comparison without constants |
| `LKStarUnitImage*.lean` | The image of LK\* with constants, Mix counts, examples |
| `LKStarUnitD*.lean` | LK\*W and LK: garbage collection, marked moves, image, embeddings |
| `LKStarUnitMFSim.lean` to `LKStarUnitMFFull.lean` | Marked moves without Mix |
