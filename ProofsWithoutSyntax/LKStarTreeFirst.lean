import ProofsWithoutSyntax.LKStarTreeExampleData

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Example

open PWS.LKStar.Formula

/-! # Both possible first contractions, including all G8b representatives -/

variable {s : State diagram}

structure AfterE (s : State diagram) (i : ℕ) : Prop where
  pending : f ∈ s.todo
  far : s.node R = right
  size : (s.node M).size = 4 + 2 * i
  pendingHits : (s.node M).mass mp = 2
  a : (s.node M).mass aPos = i

structure AfterF (s : State diagram) : Prop where
  pending : e ∈ s.todo
  far : s.node L = left
  merged : s.node M = s.node R
  size : (s.node M).size = 6
  pendingHits : (s.node M).mass mn = 1
  a : (s.node M).mass aPos = 1
  b : (s.node M).mass bPos = 1

lemma left_size : left.size = 4 := sizes L
lemma middle_size : middle.size = 4 := sizes M
lemma right_size : right.size = 4 := sizes R

lemma e_pending (h : Step initial e s) : f ∈ s.todo :=
  h.names.mpr ⟨by decide,Finset.mem_univ _⟩

lemma e_far (h : Step initial e s) : s.node R = right := by
  apply h.off
  rintro (a|a)
  · exact (show L ≠ R by decide) (linked_initial.mp a)
  · exact (show M ≠ R by decide) (linked_initial.mp a)

lemma e_same (h : Step initial e s) : s.node M = s.node L :=
  h.merged (Touch.right _ _ _)

lemma e_copy_middle (h : Step initial e s) (k : Effect 0 lp mn left middle (s.node L)) :
    AfterE s 2 := by
  refine ⟨e_pending h,e_far h,?_,?_,?_⟩
  · have c := k.count
    rw [left_p,left_size,middle_size] at c
    rw [e_same h]
    omega
  · rw [e_same h,k.copy (by simp [mp,mn]) middle_p_live,left_p,middle_p]
  · rw [e_same h,k.copy (z:=aPos) (by simp [aPos,mn]) (a_live initial),left_p,middle_a]

lemma e_copy_left (h : Step initial e s) (k : Effect 0 mn lp middle left (s.node L)) :
    AfterE s 1 := by
  refine ⟨e_pending h,e_far h,?_,?_,?_⟩
  · have c := k.count
    rw [middle_n,left_size,middle_size] at c
    rw [e_same h]
    omega
  · rw [e_same h,k.fed (by simp [mp,mn]) middle_p_live middle_feeds,middle_p,left_p]
  · rw [e_same h,k.other (has_a initial) (by decide),middle_a]

theorem after_e (h : Step initial e s) : AfterE s 1 ∨ AfterE s 2 := by
  rcases step_effects h (show diagram.A e = lit 0 false from rfl) with k|k
  · exact .inr (e_copy_middle h k)
  · exact .inl (e_copy_left h k)

theorem realize_e {i : ℕ} (hi : i = 1 ∨ i = 2) : ∃ s, Step initial e s ∧ AfterE s i := by
  have x : 0 < left.mass lp := by rw [left_p]; decide
  have y : 0 < middle.mass mn := by rw [middle_n]; decide
  have k := choose_effects (s:=initial) (e:=e) (Finset.mem_univ _)
    (show diagram.A e = lit 0 false from rfl) x y
  rcases hi with rfl|rfl
  · obtain ⟨s,h,g⟩ := k.2
    exact ⟨s,h,e_copy_left h g⟩
  · obtain ⟨s,h,g⟩ := k.1
    exact ⟨s,h,e_copy_middle h g⟩

lemma f_far (h : Step initial f s) : s.node L = left := by
  apply h.off
  rintro (a|a)
  · exact (show M ≠ L by decide) (linked_initial.mp a)
  · exact (show R ≠ L by decide) (linked_initial.mp a)

/-- The two inputs have just one hit each. Both orientations leave the
two unrelated pairs and one hit at the original negative occurrence. -/
theorem after_f (h : Step initial f s) : AfterF s := by
  have m : e ∈ s.todo := h.names.mpr ⟨by decide,Finset.mem_univ _⟩
  have q : s.node M = s.node R := (h.merged (Touch.right _ _ _)).symm
  have k : Effect 0 mp rn middle right (s.node M) ∨ Effect 0 rn mp right middle (s.node M) :=
    step_effects h (show diagram.A f = lit 0 false from rfl)
  rcases k with k|k
  · refine ⟨m,f_far h,q,?_,?_,?_,?_⟩
    · have c := k.count
      rw [middle_p,middle_size,right_size] at c
      omega
    · rw [k.single (by simp [mn,mp]) middle_n_live right_n,middle_n]
    · rw [k.other (has_a initial) (by decide),middle_a]
    · rw [k.copy (z:=bPos) (by simp [bPos,rn]) (b_live initial),middle_p,right_b]
  · refine ⟨m,f_far h,q,?_,?_,?_,?_⟩
    · have c := k.count
      rw [right_n,middle_size,right_size] at c
      omega
    · rw [k.copy (by simp [mn,mp]) middle_n_live,right_n,middle_n]
    · rw [k.copy (z:=aPos) (by simp [aPos,mp]) (a_live initial),right_n,middle_a]
    · rw [k.other (has_b initial) (by decide),right_b]

end PWS.LKStar.CutTree.Example
