# The calculus G3p and rule permutations

M. Acclavio and L. Straßburger (*From Syntactic Proofs to Combinatorial Proofs*, IJCAR 2018) translate derivations of the calculus G3p to combinatorial proofs. Their Theorem 3.4 says that two
derivations have the same combinatorial proof if they are related by the rule permutations of their Figure 5. They leave the converse open. This document settles both directions.

Names are in `PWS.Converse` unless a namespace is given. `G12.G3p.` stands for `PWS.LKStar.G12.G3p.`.

## Results

| Statement | Answer | Theorem |
|---|---|---|
| Two derivations with isomorphic combinatorial proofs are related by the permutations of Figure 5 | **False**, even without useless rules | `rotation_example` |
| The permutations of Figure 5 preserve the combinatorial proof (Theorem 3.4) | **False** for the ∧/∧ permutation, which copies a rule. On relevant derivations it never preserves the combinatorial proof | `fig5_andAnd_not_cpIso`, `medial_counterexample` |
| Two relevant derivations have isomorphic combinatorial proofs iff they are related by independent rotations | True | `cpIso_iff_rotEq`, `rotEq_iff_rEdge`, `rotEq_of_classes_eq` |
| The same for all derivations, after useless parts are removed, if the result needs no Mix rule | True | `G12.G3p.d3` |
| Two derivations have the same ∧-skeleton iff the permutations of ∨ connect them | True | `G12.G3p.d2` |
| Some finite family of sound local schemes characterizes equal combinatorial proofs for all derivations | **False** | `G12.G3p.d1` |

An *independent rotation* exchanges two adjacent ∧-rules and copies and deletes nothing.

## 1. Setting

**The calculus.** Axioms ⊢ a, ā, Γ on literals, and the rules

```
⊢ A, B, Γ              ⊢ A, Γ    ⊢ B, Γ
───────────            ─────────────────
⊢ A ∨ B, Γ                ⊢ A ∧ B, Γ
```

The paper also allows axioms ⊢ A, Ā, Γ on compound formulas. They have the same combinatorial proof as their expansions, and they are left out here.

**Positions.** Every formula in a derivation of ⊢ Γ is a subformula occurrence of Γ. So an axiom is a pair of positions, one for a and one for ā.

**The combinatorial proof φ_d.** Its vertices are the two literals of each axiom of d, and each axiom gives one link. An ∧-rule on X = A ∧ B adds an edge between each vertex of its left premise that lies in A
and each vertex of its right premise that lies in B. This describes φ_d for *relevant* derivations: for every ∧-rule on A ∧ B, some axiom of the left premise has a literal in A and some axiom of the right premise has one in B.
For other derivations the translation first removes useless parts (*linear saturation*, Lemma 4.6 of the paper).

**Skeletons.** The ∨-rules leave no trace in φ_d. Therefore derivations are compared through their ∧-skeletons, the trees of ∧-rules with the axioms at the leaves (`Tree`, `Valid`).

**Independent rotation.** Take two adjacent ∧-rules, μ on Y and ρ on X, and three subderivations. The subderivation that leaves the scope of a rule must not use the formula of that rule. For example

```
μ( ρ(Q₁, Q₂), R )  ⟶  ρ( μ(Q₁, R), Q₂ )     if Q₂ does not use Y and R does not use X
```

`RotTop` lists the four shapes. Axioms absorb weakening, so Q₂ and R stay derivations if an unused formula in their context changes. The ∧/∧ permutation of Figure 5 is different. It has four subderivations and
copies a rule.

## 2. The converse fails

**Example A** (`rotation_example`). The sequent is x ∧ y, x̄ ∧ (a ∨ ā), ȳ, with the axioms x x̄, a ā and y ȳ.

```
d₁ = ∧_{x∧y}( ∧_{x̄∧(a∨ā)}( x x̄ , a ā ) , y ȳ )
d₂ = ∧_{x̄∧(a∨ā)}( ∧_{x∧y}( x x̄ , y ȳ ) , a ā )
```

Both derivations are relevant, and both combinatorial proofs have the edges x–y, x̄–a and x̄–ā. One rotation leads from d₁ to d₂. The only permutation of two ∧-rules in Figure 5 needs the same rule at the end of both premises of the lower rule.
Neither derivation has this form, and the permutations of ∨ do not change the ∧-skeleton. So each derivation is alone in its class.

**Example B** (Figure 8 of the paper). The sequent is a, ā, c ∧ b, b̄. Let d₀ be the axiom a, ā, and let d₁ be the ∧-rule on c ∧ b with the axioms a ā and b b̄ as premises. The left premise of d₁ does not use c, so the
translation drops the right premise, and both derivations have the same combinatorial proof. The permutations of Figure 5 keep the number of ∧-rules, which is 0 and 1.

**Mix.** If neither premise of an ∧-rule uses its formula, the translation uses the Mix rule. The derivations ∧_{c∧c̄}(a ā, a ā) and ∧_{d∧d̄}(a ā, a ā) of a, ā, c ∧ c̄, d ∧ d̄ have the same combinatorial proof, two
parallel links on a and ā.

## 3. The permutation ∧/∧ changes the combinatorial proof

**Example C** (`medial_counterexample`). The sequent is a ∧ b, c ∧ d, ā ∧ c̄, ā ∧ d̄, b̄ ∧ c̄, b̄ ∧ d̄. Let P_ac be the proof of a, c, … that uses ā ∧ c̄, and define P_ad, P_bc and P_bd in the same way.

```
d  = ∧_{a∧b}( ∧_{c∧d}(P_ac, P_ad) , ∧_{c∧d}(P_bc, P_bd) )
d′ = ∧_{c∧d}( ∧_{a∧b}(P_ac, P_bc) , ∧_{a∧b}(P_ad, P_bd) )
```

These are the two sides of the permutation, and both derivations are relevant. In φ_d the two vertices over a are joined to both vertices over b, which gives four edges. In φ_d′ there are only two such edges. In terms of
the paper, d gives (a ∨ a) ∧ (b ∨ b) and d′ gives (a ∧ b) ∨ (a ∧ b).

This happens always. On relevant derivations the permutation never preserves the combinatorial proof (`fig5_andAnd_not_cpIso`). One side has a single rule on a ∧ b and two rules on c ∧ d, the other side has the reverse, and the
combinatorial proof records these numbers.

## 4. The corrected theorem

> **Theorem** (`cpIso_iff_rotEq`). Let d and d′ be relevant derivations of the same sequent. Then φ_d ≅ φ_d′ iff, after renaming the axioms, d and d′ are related by independent rotations through relevant derivations.

For an ∧-rule ρ on X its *users* are the axioms above ρ with a literal inside X. The *class data* of d are the pairs (formula of ρ, users of ρ) for all ρ (`classes`).

1. **The combinatorial proof is the class data** (`rEdge_iff`, `classes_subset_of_rEdge`). Two vertices are joined iff they are users of one rule and lie in different conjuncts of its formula. The two positions determine the formula, namely the
   conjunction where they diverge. Two rules on the same formula never share a user, because a branch decomposes a formula at most once.
2. **Connectivity** (`leafSet_subset_of_respects`). Let C be a set of axioms such that the users of each rule lie all inside C or all outside. If C contains one axiom of a relevant derivation, it contains all of them. This is an induction, since the last rule has users in both
   premises.
3. **The last rule.** Let d = ρ(d_L, d_R) with ρ on X. It is the only rule on X. Every other rule has all its users in d_L or all in d_R.
4. **Lifting** (`lift`). Let d′ have the same class data, and let ρ′ be its rule on X. Suppose that μ on Y stands just below ρ′, say μ(ρ′(Q₁, Q₂), R). By step 2 the axioms of Q₁ lie in d_L and those of Q₂ do not. The users of μ inside ρ′ lie all in Q₁ or all in Q₂. In the first case the
   rotation to ρ′(μ(Q₁, R), Q₂) is allowed, in the second the rotation to ρ′(Q₁, μ(Q₂, R)). Repeat this until ρ′ is the last rule.
5. **Induction** (`rotEq_of_classes_eq`). The premises of the rotated d′ have the same axioms and the same class data as d_L and d_R.

Conversely a rotation changes the users of no rule (`RotTop.invariants`).

## 5. Derivations with useless parts

By definition φ_d is the combinatorial proof of the pruned derivation, the part that the saturation keeps. This part is relevant.

* **No Mix rule.** If the saturations of d and d′ use no Mix rule, then φ_d ≅ φ_d′ iff the pruned derivations are related by independent rotations (`G12.G3p.d3`).
* **The ∨-rules.** Two derivations of the same sequent have the same ∧-skeleton iff they are connected by the permutations ∨/∨ and ∧/∨ together with adding and removing an ∨-rule whose formula no axiom above it uses, through derivations of the sequent (`G12.G3p.d2`).
* **With Mix rules no finite family of moves works** (`G12.G3p.d1`). For the derivations of §2 one could add more moves. The theorem says that no finite list is enough.

The last statement needs a definition of a scheme. It is generous. A scheme has two sides with holes for subderivations. A hole may state formulas that its subderivation has in the context, formulas that the subderivation does *not* use, and that there are no further
formulas. The right side may drop and repeat holes. A scheme is sound if every application between derivations preserves φ. The theorem does not cover moves whose side condition says that a subderivation **does** use a formula, since this mentions the saturation.

*Idea of the proof.* The sequent is a, ā, c ∧ (p₀ ∧ … ∧ pₙ), p̄₀, …, p̄ₙ. Only two of its derivations have the combinatorial proof with a single link: the axiom, and a derivation whose last rule is on the conjunction. The left premise of that rule is the
axiom a, ā and does not use c, and the right premise uses every pᵢ. So a path between the two contains a step from one to the other. For large n the scheme of this step is smaller than the right premise, so the end of that premise lies in a hole. This hole uses more
of the pᵢ than the scheme can state, so it allows further formulas, and it can be filled with an axiom on two of them. Then the right premise no longer uses its formula, the saturation has a Mix rule, and the combinatorial proof has two links. So the scheme is not sound.

## 6. Modules

| Module | Contents |
|---|---|
| `Converse.lean` | §§2–4 |
| `LKStarG12Statements.lean` | The definitions for §5: `Der`, `Derives`, `saturate`, `SamePhi`, `OrStep`, `Scheme.Schema` |
| `LKStarG12Disj.lean`, `LKStarG12Rotate.lean`, `LKStarG12Local3p.lean` | The three theorems of §5 |
