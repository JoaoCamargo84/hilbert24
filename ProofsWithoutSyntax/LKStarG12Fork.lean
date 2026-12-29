import ProofsWithoutSyntax.LKStarG12Gate

/-!
# Building the reserve at a root split

The choice of the active child is independent of the connective at the
root. Its sibling has a lifting part supplied by the conjunction branch.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ : ASeq} {A B D E : Formula} {c : Addr} {X : Linking Γ}

lemma hi_lo : (1 : ℕ)::c ≠ 0::c := by simp
lemma lo_hi : (0 : ℕ)::c ≠ 1::c := by simp

lemma low_clear (f : Fresh Γ c) :
    Function.update (Function.update Γ c (some A)) c (some D) (0::c) = none := by
  simp [f.low]

lemma high_clear (f : Fresh Γ c) :
    Function.update (Function.update Γ c (some A)) c (some D) (1::c) = none := by
  simp [f.high]

lemma low_ctx : ∀ z, z ≠ 0::c → split Γ c A B z = split Γ c D B z := by
  intro z n; simp [split,n]

lemma high_ctx : ∀ z, z ≠ 1::c → split Γ c A B z = split Γ c A D z := by
  intro z n; simp [split,n]

section Or

variable (f : Fresh Γ c) (h : Γ c = some (conj (disj A B) (conj D E)))
  (l : X.Lax) (r : Rigid (X.project h false) c)
  (w : Rigid (X.project h true) c) (p : (X.project h true).Reaches Set.univ c)

include l r w p

theorem or_low (hit : (X.opened f h false rfl).Reaches Set.univ (0::c)) :
    Stock (X.reduceOr f h) (0::c) (1::c) ((X.reduceOr f h).avoids (0::c) false) := by
  unfold reduceOr
  refine stock_high_right _ _ hi_lo (low_clear f) ?_
    (supply_projection _ (project_lax l h true) w p true)
  exact active_left _ _ hi_lo (high_clear f) low_ctx
    (demand_open f h false rfl r (.inl rfl) hit)

theorem or_high (hit : (X.opened f h false rfl).Reaches Set.univ (1::c)) :
    Stock (X.reduceOr f h) (1::c) (0::c) ((X.reduceOr f h).avoids (1::c) false) := by
  unfold reduceOr
  refine last_left _ _ high_ctx ?_
  exact stock_low_right _ _ lo_hi (high_clear f) (demand_open f h false rfl r (.inr rfl) hit)
    (supply_projection _ (project_lax l h true) w p false)

end Or

section And

variable (f : Fresh Γ c) (h : Γ c = some (conj (conj A B) (disj D E)))
  (l : X.Lax) (r : Rigid (X.project h true) c)
  (w : Rigid (X.project h false) c) (p : (X.project h false).Reaches Set.univ c)

include l r w p

theorem and_low (hit : (X.opened f h true rfl).Reaches Set.univ (0::c)) :
    Stock (X.reduceAnd f h) (0::c) (1::c) ((X.reduceAnd f h).avoids (0::c) true) := by
  unfold reduceAnd
  refine stock_high_left _ _ hi_lo (low_clear f) ?_
    (supply_projection _ (project_lax l h false) w p true)
  exact active_right _ _ hi_lo (high_clear f) low_ctx
    (demand_open f h true rfl r (.inl rfl) hit)

theorem and_high (hit : (X.opened f h true rfl).Reaches Set.univ (1::c)) :
    Stock (X.reduceAnd f h) (1::c) (0::c) ((X.reduceAnd f h).avoids (1::c) true) := by
  unfold reduceAnd
  refine last_right _ _ high_ctx ?_
  exact stock_low_left _ _ lo_hi (high_clear f) (demand_open f h true rfl r (.inr rfl) hit)
    (supply_projection _ (project_lax l h false) w p false)

end And

end PWS.LKStar.G12.Outer
