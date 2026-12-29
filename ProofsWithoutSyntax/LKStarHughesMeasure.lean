import ProofsWithoutSyntax.LKStarHughesState

/-!
# Hughes's measure on the whole sequent

Theorem 6.3 counts the ∧ and the ∨ that are not outermost in all formulas of
the sequent. The other roots never change, so this number also drops by exactly
one with every reduction step.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open Perm (Addr ASeq)

namespace State

variable {s t : State} {c : Addr}

/-- Hughes's number for the whole target. -/
def measure (s : State) : ℕ := ∑ᶠ z, cost (s.Γ z)

abbrev Finite (s : State) : Prop := {z | s.Γ z ≠ none}.Finite

lemma measure_eq (h : s.Finite) : s.measure = s.weight + ∑ᶠ z, cost (s.rest z) := by
  have low : (Function.support fun z => cost (s.rest z)).Finite := h.subset fun z n k => n (by
    simp [rest,k,cost])
  have cut : (Function.support ((s.cuts : Set Addr).indicator fun z => cost (s.Γ z))).Finite :=
    s.cuts.finite_toSet.subset Set.support_indicator_subset
  have both : ∀ z, cost (s.Γ z) =
      (s.cuts : Set Addr).indicator (fun z => cost (s.Γ z)) z + cost (s.rest z) := by
    intro z
    by_cases m : z ∈ s.cuts <;> simp [rest,m,cost]
  unfold measure weight
  rw [finsum_congr both,finsum_add_distrib cut low,← finsum_mem_def,finsum_mem_coe_finset]

lemma finite_of_rest (h : {z | s.rest z ≠ none}.Finite) : s.Finite :=
  (h.union s.cuts.finite_toSet).subset fun z n => by
    by_cases m : z ∈ s.cuts
    · exact .inr m
    · exact .inl (by simpa [rest,m] using n)

lemma Finite.rest (h : s.Finite) : {z | s.rest z ≠ none}.Finite :=
  h.subset fun z n k => n (by simp [State.rest,k])

end State

open State

variable {s t : State} {c : Addr}

/-- Hughes's Theorem 6.3 with his number. Every step at any pending cut, in both
orders of the cut and at any place in the sequent, lowers it by one. -/
theorem Cut.measure (h : Cut s c t) (o : s.Ok) (m : c ∈ s.cuts) (f : s.Finite) :
    t.Finite ∧ t.measure + 1 = s.measure := by
  have e := (h.ok o m).2
  have k : t.Finite := finite_of_rest (by rw [e]; exact f.rest)
  refine ⟨k,?_⟩
  rw [measure_eq f,measure_eq k,e,← h.weight o m]
  ring

/-- Garbage collection does not change the target. -/
theorem Collects.measure (h : Collects s t) : t.measure = s.measure := by
  unfold State.measure
  rw [h.1]

end PWS.LKStar.Hughes
