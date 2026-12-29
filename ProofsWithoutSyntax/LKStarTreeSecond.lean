import ProofsWithoutSyntax.LKStarTreeFirst

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Example

open PWS.LKStar.Formula

/-! # Exact pair and vertex counts after the second cut

Every positive a or b end counts one pair of that atom. The proof uses
the same fixed original occurrences regardless of which cut was first.
-/

structure Counts (s : State diagram) (i j : ℕ) : Prop where
  a : (s.node M).mass aPos = i
  b : (s.node M).mass bPos = j
  size : (s.node M).size = 4 + 2 * (i + j)

variable {s t : State diagram} {i j : ℕ}

lemma ef_copy_R (h : AfterE s i)
    (k : Effect 0 mp rn (s.node M) (s.node R) (t.node M)) : Counts t i 2 := by
  rw [h.far] at k
  constructor
  · rw [k.other (has_a s) (by decide),h.a]
  · rw [k.copy (z:=bPos) (by simp [bPos,rn]) (b_live initial),h.pendingHits,right_b]
  · have c := k.count
    rw [h.size,h.pendingHits,right_size] at c
    omega

lemma ef_copy_LM (h : AfterE s i)
    (k : Effect 0 rn mp (s.node R) (s.node M) (t.node M)) : Counts t i 1 := by
  rw [h.far] at k
  constructor
  · rw [k.copy (z:=aPos) (by simp [aPos,mp]) (a_live s),right_n,h.a,one_mul]
  · rw [k.other (has_b initial) (by decide),right_b]
  · have c := k.count
    rw [h.size,right_n,right_size,one_mul] at c
    omega

theorem ef_second (h : AfterE s i) (g : Step s f t) : Counts t i 1 ∨ Counts t i 2 := by
  rcases step_effects g (show diagram.A f = lit 0 false from rfl) with k|k
  · exact .inr (ef_copy_R h k)
  · exact .inl (ef_copy_LM h k)

theorem ef_realize (h : AfterE s i) (hj : j = 1 ∨ j = 2) :
    ∃ t, Step s f t ∧ Counts t i j := by
  have x : 0 < (s.node M).mass mp := by rw [h.pendingHits]; decide
  have y : 0 < (s.node R).mass rn := by rw [h.far,right_n]; decide
  have k := choose_effects h.pending (show diagram.A f = lit 0 false from rfl) x y
  rcases hj with rfl|rfl
  · obtain ⟨t,g,w⟩ := k.2
    exact ⟨t,g,ef_copy_LM h w⟩
  · obtain ⟨t,g,w⟩ := k.1
    exact ⟨t,g,ef_copy_R h w⟩

lemma fe_copy_MR (h : AfterF s) (g : Step s e t)
    (k : Effect 0 lp mn (s.node L) (s.node M) (t.node L)) : Counts t 2 2 := by
  have q : t.node M = t.node L := g.merged (Touch.right _ _ _)
  have bv : (s.node M).Γ bPos ≠ none := by rw [h.merged]; exact b_live _
  rw [h.far] at k
  constructor
  · rw [q,k.copy (z:=aPos) (by simp [aPos,mn]) (a_live s),left_p,h.a]
  · rw [q,k.copy (z:=bPos) (by simp [bPos,mn,M,R]) bv,left_p,h.b]
  · have c := k.count
    rw [left_p,left_size,h.size] at c
    rw [q]
    omega

lemma fe_copy_L (h : AfterF s) (g : Step s e t)
    (k : Effect 0 mn lp (s.node M) (s.node L) (t.node L)) : Counts t 1 1 := by
  have q : t.node M = t.node L := g.merged (Touch.right _ _ _)
  have bv : (s.node M).Γ bPos = some (lit 2 false) := by rw [h.merged]; exact has_b _
  rw [h.far] at k
  constructor
  · rw [q,k.other (has_a s) (by decide),h.a]
  · rw [q,k.other bv (by decide),h.b]
  · have c := k.count
    rw [h.size,h.pendingHits,left_size] at c
    rw [q]
    omega

/-- This dichotomy is exhaustive even when the intermediate and final
graphs have been replaced by arbitrary fixed-target isomorphic copies. -/
theorem fe_second (h : AfterF s) (g : Step s e t) : Counts t 1 1 ∨ Counts t 2 2 := by
  rcases step_effects g (show diagram.A e = lit 0 false from rfl) with k|k
  · exact .inr (fe_copy_MR h g k)
  · exact .inl (fe_copy_L h g k)

theorem fe_realize (h : AfterF s) (hi : i = 1 ∨ i = 2) :
    ∃ t, Step s e t ∧ Counts t i i := by
  have x : 0 < (s.node L).mass lp := by rw [h.far,left_p]; decide
  have y : 0 < (s.node M).mass mn := by rw [h.pendingHits]; decide
  have k := choose_effects h.pending (show diagram.A e = lit 0 false from rfl) x y
  rcases hi with rfl|rfl
  · obtain ⟨t,g,w⟩ := k.2
    exact ⟨t,g,fe_copy_L h g w⟩
  · obtain ⟨t,g,w⟩ := k.1
    exact ⟨t,g,fe_copy_MR h g w⟩

end PWS.LKStar.CutTree.Example
