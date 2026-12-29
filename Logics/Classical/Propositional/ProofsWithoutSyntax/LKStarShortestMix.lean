import ProofsWithoutSyntax.LKStarShortestForest
import ProofsWithoutSyntax.LKStarG6MFExamples

/-!
# Finite summation and the cost of forbidding Mix
-/
noncomputable section
namespace PWS.LKStar.Shortest
open Perm Weak Image
open MixFree (nodes wMixes coreMixes)

variable {ι : Type} {Γ : ASeq} {X : Annals Γ} {m n : ℕ} {N : NetAt ι}

/-- Sum over the finite list of distinct addresses of the target,
including its unused roots. -/
theorem finite_minimum [Finite ι] (hi : Incomp Γ)
    (D : Finset Addr) (e : (D : Set Addr) = rootsOf Γ)
    (d : Signing X ι) (r : Decodes d.C d.tips N) :
    IsLeast (weakLengths true X) (D.card + (∑ z ∈ D, slot (N z)) - 1) := by
  have b : forest N = ∑ z ∈ D, slot (N z) := by
    apply finsum_eq_sum_of_support_subset
    intro z k
    rw [e]
    cases a : N z with
    | none => exact False.elim (k (by change slot (N z) = 0; rw [a]; rfl))
    | some v =>
      change Γ z ≠ none
      rw [r.type a]
      simp
  have f : (rootsOf Γ).Finite := e ▸ D.finite_toSet
  have w := forest_minimum hi f d r
  rwa [price,b,width,← e,Set.ncard_coe_finset] at w

/-- The fixed number of Mix rules in the collected core of X. -/
def required (X : Annals Γ) : ℕ := Nat.card X.W / 2 - (1 + joins X)

lemma required_eq {u : WPT} (h : WProves u Γ)
    (i : X.toData.Iso (Weak.toCombinatorialProof h).toData) :
    required X = coreMixes u := by
  unfold required
  have := weak_balance h i
  omega

/-- Removing Mix from the calculus costs at least one step per Mix of
the core, if a Mix-free proof exists at all. -/
theorem mixfree_bound (a : IsLeast (weakLengths true X) m)
    (h : n ∈ weakLengths false X) : m + required X ≤ n := by
  obtain ⟨u,g,_,i,_⟩ := a.1
  rw [a.unique (weak_minimum g i (.inl rfl)),required_eq g i]
  exact weak_mixfree_lower g i h

/-- A graph test for when the unrestricted minimum is still attained.
The statement includes the case of no Mix-free representatives. -/
theorem same_minimum_iff (a : IsLeast (weakLengths true X) m) :
    IsLeast (weakLengths false X) m ↔ Nat.card X.W = 2 * (1 + joins X) := by
  obtain ⟨u,g,_,i,_⟩ := a.1
  have b := weak_balance g i
  constructor
  · intro h
    have l := mixfree_bound a h.1
    rw [required_eq g i] at l
    omega
  · intro h
    rw [a.unique (weak_minimum g i (.inl rfl))]
    exact weak_minimum g i (.inr (by omega))

open MixFree.Obstruction MixExamples in
/-- Two axiom pairs and one unhit conjunction. The single extra step
in the lower bound is necessary and sufficient. -/
theorem five_minima :
    IsLeast (weakLengths true five) 4 ∧ IsLeast (weakLengths false five) 5 := by
  have i := iso_refl five.toData
  have b : coreMixes P = 1 := by rw [coreMixes,five_core]; rfl
  have a := weak_minimum proves_P i (.inl rfl)
  have w : 5 + 1 = width targetSeq + 1 := weak_account proves_P
  have e := price_eq proves_P id
  rw [price,score_proof (core_proves proves_P.good).1,five_core,gc_size] at e
  have z : toll 0 (strong twoAxioms) = 0 := rfl
  rw [z] at e
  rw [← e,show width targetSeq + 0 - 1 = 4 by omega] at a
  refine ⟨a,⟨P,proves_P,.inr rfl,i,rfl⟩,?_⟩
  intro n v
  have t := mixfree_bound a v
  rw [required_eq proves_P i,b] at t
  exact t

end PWS.LKStar.Shortest
