import ProofsWithoutSyntax.LKStarG11CutCountRows
import ProofsWithoutSyntax.LKStarG11CutCountTables

/-!
# There are 1,923 small Mix-free proofs

The atom is 0, the formulas have at most two nested connectives, every leaf is used, and there
are at most three links. The proofs are counted up to isomorphism and the names of the roots.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes.Small

open Image (Annals strongProof)
open Perm (ASeq PT)
open Eval

/-- A derivation for every small proof. -/
def small : List PT :=
  rows1.flatMap Prod.snd ++ (rows2.flatMap Prod.snd ++ rows3.flatMap Prod.snd)

set_option maxRecDepth 100000 in
theorem small_length : small.length = 1923 := by
  have h : Nat.beq (Eval.size small) 1923 = true := by decide +kernel
  rw [size_eq] at h
  exact beq_iff.mp h

/-- The listed derivations give small proofs. -/
theorem small_sound : ∀ x ∈ small, Perm.Proves x x.concl ∧ ∀ p : Perm.Proves x x.concl,
    Little (strongProof p) ∧ Fintype.card (ofAnnals (strongProof p)).ι ≤ 3 := by
  intro x m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨p,h⟩ := (list_spec rowed_one full_one tidy_one falling_one (by omega)).1 x m
    exact ⟨p,fun p => ⟨(h p).1,by rw [(h p).2]; omega⟩⟩
  rcases List.mem_append.mp m with m|m
  · obtain ⟨p,h⟩ := (list_spec rowed_two full_two tidy_two falling_two (by omega)).1 x m
    exact ⟨p,fun p => ⟨(h p).1,by rw [(h p).2]; omega⟩⟩
  · obtain ⟨p,h⟩ := (list_spec rowed_three full_three tidy_three falling_three (by omega)).1 x m
    exact ⟨p,fun p => ⟨(h p).1,by rw [(h p).2]⟩⟩

/-- No two listed proofs agree up to isomorphism and the names of the roots. -/
theorem small_apart : small.Pairwise fun x y => ∀ (p : Perm.Proves x x.concl)
    (q : Perm.Proves y y.concl), ¬ Akin (strongProof p) (strongProof q) := by
  obtain ⟨a,b,-⟩ := list_spec rowed_one full_one tidy_one falling_one (by omega)
  obtain ⟨c,d,-⟩ := list_spec rowed_two full_two tidy_two falling_two (by omega)
  obtain ⟨e,f,-⟩ := list_spec rowed_three full_three tidy_three falling_three (by omega)
  have count {x y : PT} {p : Perm.Proves x x.concl} {q : Perm.Proves y y.concl}
      (h : Akin (strongProof p) (strongProof q)) : Fintype.card (ofAnnals (strongProof p)).ι =
        Fintype.card (ofAnnals (strongProof q)).ι := by
    obtain ⟨_,_,m,_⟩ := h
    exact Fintype.card_congr m.e
  refine List.pairwise_append.mpr ⟨b,List.pairwise_append.mpr ⟨d,f,?_⟩,?_⟩
  · intro x hx y hy p q h
    have := count h
    rw [((c x hx).2 p).2,((e y hy).2 q).2] at this
    omega
  · intro x hx y hy p q h
    have := count h
    rw [((a x hx).2 p).2] at this
    rcases List.mem_append.mp hy with hy|hy
    · rw [((c y hy).2 q).2] at this; omega
    · rw [((e y hy).2 q).2] at this; omega

/-- Every small proof is listed. -/
theorem small_complete {Γ : ASeq} (X : Annals Γ) (l : Little X)
    (h : Fintype.card (ofAnnals X).ι ≤ 3) :
    ∃ x ∈ small, ∀ p : Perm.Proves x x.concl, Akin X (strongProof p) := by
  have pos : 0 < Fintype.card (ofAnnals X).ι := by
    have := ((Examples.strong_links l.target.inc X 0).mp l.free).2.2
    omega
  have : Fintype.card (ofAnnals X).ι = 1 ∨ Fintype.card (ofAnnals X).ι = 2 ∨
      Fintype.card (ofAnnals X).ι = 3 := by omega
  rcases this with n|n|n
  · obtain ⟨x,m,k⟩ := (list_spec rowed_one full_one tidy_one falling_one (by omega)).2.2 X l n
    exact ⟨x,List.mem_append_left _ m,k⟩
  · obtain ⟨x,m,k⟩ := (list_spec rowed_two full_two tidy_two falling_two (by omega)).2.2 X l n
    exact ⟨x,List.mem_append_right _ (List.mem_append_left _ m),k⟩
  · obtain ⟨x,m,k⟩ := (list_spec rowed_three full_three tidy_three falling_three (by omega)).2.2 X l n
    exact ⟨x,List.mem_append_right _ (List.mem_append_right _ m),k⟩

end PWS.LKStar.Hughes.Small
