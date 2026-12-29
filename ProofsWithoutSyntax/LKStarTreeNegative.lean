import ProofsWithoutSyntax.LKStarTreeOrder

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Example

open Image PWS.LKStar.Formula
open Perm (Addr)

/-! # Each of the two original negative p occurrences keeps one hit -/

variable {s t : State diagram} {i : Bool} {z : Addr} {Z : Annals diagram.Ω}

lemma keep_one (k : Step s i t) (v : (s.side i true).mass (diagram.port i true) = 1)
    (g : z ≠ diagram.port i false) (h : (s.side i false).Γ z ≠ none)
    (one : (s.side i false).mass z = 1) : (t.side i false).mass z = 1 := by
  rcases step_effects k (show diagram.A i = lit 0 false from rfl) with w|w
  · exact (w.single g h v).trans one
  · rw [w.copy g h,v,one,one_mul]

def Negatives (Z : Annals diagram.Ω) : Prop :=
  ∀ x : Addr, x = [1] ∨ x = [2] → hits Z (tag L x) = 1

lemma both_negatives (r : Outcome initial [e,f] Z ∨ Outcome initial [f,e] Z) : Negatives Z := by
  intro x hx
  have init : left.mass (tag L x) = 1 := by
    rcases hx with rfl|rfl <;> rw [Node.mass,initial_hits,Nat.card_eq_fintype_card] <;> decide
  have live (u : State diagram) : (u.node L).Γ (tag L x) ≠ none := by
    have a : diagram.Ω (tag L x) = some (lit 0 true) := by
      apply external_at.mpr
      rcases hx with rfl|rfl <;> decide
    simp [at_home u a]
  have ne : tag L x ≠ lp := by rcases hx with rfl|rfl <;> simp [lp]
  rcases r with ⟨u,r,g⟩|⟨u,r,g⟩
  · obtain ⟨v,p,q⟩ := two_steps r
    have b : (v.node M).mass (tag L x) = 1 := by
      rw [e_same p]
      exact keep_one p middle_n ne (live initial) init
    have w : (v.node R).mass rn = 1 := by rw [e_far p,right_n]
    have j : (v.node M).Γ (tag L x) ≠ none := by rw [e_same p]; exact live v
    exact ((g.2 M).mass _).symm.trans
      (keep_one q w (show tag L x ≠ mp by simp [mp,L,M]) j b)
  · obtain ⟨v,p,q⟩ := two_steps r
    have a := after_f p
    have b : (v.node L).mass (tag L x) = 1 := by rw [a.far,init]
    exact ((g.2 L).mass _).symm.trans (keep_one q a.pendingHits ne (live v) b)

lemma Negatives.transport {Y : Annals diagram.Ω} (a : Negatives Y) (h : Y.toData.Iso Z.toData) :
    Negatives Z := fun x hx => (iso_hits h _).symm.trans (a x hx)

end PWS.LKStar.CutTree.Example
