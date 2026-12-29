import ProofsWithoutSyntax.LKStarG12FocusSupply

/-!
# The position of the active child
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B D E : Formula} {c d i j : Addr} {b : Bool}
  {X : Linking Γ} {Y : Linking Δ} {Z : Linking Ω} {M K : Set X.ι} {U : Set Y.ι}

lemma end_focus_left (f : Plant Γ Ω c c false A B) (g : Plant Δ Ω j c true A B)
    (h : ∀ z, z ≠ c → Ω z = Γ z) (a : Focus (· ≠ c) X d (Away X c)) :
    Focus (· ≠ c) (X.conjoin Y f g) d ((X.conjoin Y f g).avoids c false) := by
  refine a.move (transfer_left X Y f g (fun k => k rfl) h) ?_
  rintro i _ rfl m b v
  exact m b ((plant_side f (X.leaf (i,b))).mpr ⟨v,rfl⟩)

lemma end_focus_right (f : Plant Γ Ω i c false A B) (g : Plant Δ Ω c c true A B)
    (h : ∀ z, z ≠ c → Ω z = Δ z) (a : Focus (· ≠ c) Y d (Away Y c)) :
    Focus (· ≠ c) (X.conjoin Y f g) d ((X.conjoin Y f g).avoids c true) := by
  refine a.move (transfer_right X Y f g (fun k => k rfl) h) ?_
  rintro i _ rfl m b v
  exact m b ((plant_side g (Y.leaf (i,b))).mpr ⟨v,rfl⟩)

lemma focus_low_right (f : Plant Γ Ω d d false A B) (g : Plant Δ Ω j d true A B)
    (e : d ≠ c) (n : Δ c = none) (a : Demand X c d (Away X c)) (p : Feeds Y j) :
    Focus (· ≠ c) (X.conjoin Y f g) d (Away (X.conjoin Y f g) c) := by
  refine focus_right f g e n a p ?_
  intro k m t u
  apply m t
  change (plant d d false (X.loc (k,t))).1 = c
  rwa [plant_off (show (X.loc (k,t)).1 ≠ d from fun h => e (h.symm.trans u))]

lemma focus_low_left (f : Plant Γ Ω i d false A B) (g : Plant Δ Ω d d true A B)
    (e : d ≠ c) (n : Γ c = none) (a : Demand Y c d (Away Y c)) (p : Feeds X i) :
    Focus (· ≠ c) (X.conjoin Y f g) d (Away (X.conjoin Y f g) c) := by
  refine focus_left f g e n a p ?_
  intro k m t u
  apply m t
  change (plant d d true (Y.loc (k,t))).1 = c
  rwa [plant_off (show (Y.loc (k,t)).1 ≠ d from fun h => e (h.symm.trans u))]

lemma focus_high_right (f : Plant Γ Ω d d false A B) (g : Plant Δ Ω j d true A B)
    (e : d ≠ c) (n : Δ c = none) (a : Demand X c d (X.avoids c false)) (p : Feeds Y j) :
    Focus (· ≠ c) (X.conjoin Y f g) d ((X.conjoin Y f g).avoids c false) :=
  focus_right f g e n a p (fun _ m t u => m t (plant_keep (b:=false) e u))

lemma focus_high_left (f : Plant Γ Ω i d false A B) (g : Plant Δ Ω d d true A B)
    (e : d ≠ c) (n : Γ c = none) (a : Demand Y c d (Y.avoids c true)) (p : Feeds X i) :
    Focus (· ≠ c) (X.conjoin Y f g) d ((X.conjoin Y f g).avoids c true) :=
  focus_left f g e n a p (fun _ m t u => m t (plant_keep (b:=true) e u))

section Or

variable (f : Fresh Γ c) (h : Γ c = some (conj (disj A B) (conj D E)))
  (l : X.Lax) (r : Rigid (X.project h false) c)
  (w : Rigid (X.project h true) c) (p : (X.project h true).Reaches Set.univ c)

include l r w p

theorem focus_or_low (hit : (X.opened f h false rfl).Reaches Set.univ (0::c)) :
    Focus (· ≠ 0::c) (X.reduceOr f h) (1::c) ((X.reduceOr f h).avoids (0::c) false) := by
  unfold reduceOr
  refine focus_high_right _ _ hi_lo (low_clear f) ?_
    (feeds_projection _ (project_lax l h true) w p true)
  exact active_left _ _ hi_lo (high_clear f) low_ctx
    (demand_open f h false rfl r (.inl rfl) hit)

theorem focus_or_high (hit : (X.opened f h false rfl).Reaches Set.univ (1::c)) :
    Focus (· ≠ 1::c) (X.reduceOr f h) (0::c) ((X.reduceOr f h).avoids (1::c) false) := by
  unfold reduceOr
  refine end_focus_left _ _ high_ctx ?_
  exact focus_low_right _ _ lo_hi (high_clear f) (demand_open f h false rfl r (.inr rfl) hit)
    (feeds_projection _ (project_lax l h true) w p false)

end Or

section And

variable (f : Fresh Γ c) (h : Γ c = some (conj (conj A B) (disj D E)))
  (l : X.Lax) (r : Rigid (X.project h true) c)
  (w : Rigid (X.project h false) c) (p : (X.project h false).Reaches Set.univ c)

include l r w p

theorem focus_and_low (hit : (X.opened f h true rfl).Reaches Set.univ (0::c)) :
    Focus (· ≠ 0::c) (X.reduceAnd f h) (1::c) ((X.reduceAnd f h).avoids (0::c) true) := by
  unfold reduceAnd
  refine focus_high_left _ _ hi_lo (low_clear f) ?_
    (feeds_projection _ (project_lax l h false) w p true)
  exact active_right _ _ hi_lo (high_clear f) low_ctx
    (demand_open f h true rfl r (.inl rfl) hit)

theorem focus_and_high (hit : (X.opened f h true rfl).Reaches Set.univ (1::c)) :
    Focus (· ≠ 1::c) (X.reduceAnd f h) (0::c) ((X.reduceAnd f h).avoids (1::c) true) := by
  unfold reduceAnd
  refine end_focus_right _ _ high_ctx ?_
  exact focus_low_left _ _ lo_hi (high_clear f) (demand_open f h true rfl r (.inr rfl) hit)
    (feeds_projection _ (project_lax l h false) w p false)

end And

end PWS.LKStar.G12.Outer
