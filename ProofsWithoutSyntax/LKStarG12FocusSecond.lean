import ProofsWithoutSyntax.LKStarG12FocusCover

/-!
# The first two reductions on the canonical state

Either the first step already exhibits a resolved witness, or reducing either child
exhibits one. This includes compound children.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ : ASeq} {A B D E : Formula} {c d i : Addr} {X : Linking Γ}
  {K : Finset Addr} {t : State}

def NextMissing (X : Linking Γ) (K : Finset Addr) : Prop :=
  ¬ Missing X K → ∀ ⦃c⦄, c ∈ K → ∀ ⦃t⦄, Cut ⟨Γ,K,X⟩ c t → Missing t.X t.cuts

theorem focus_second_or (f : Fresh Γ c) (h : Γ c = some (conj (disj A B) (conj D E)))
    (l : X.Lax) (r : Rigid (X.project h false) c)
    (w : Rigid (X.project h true) c) (p : (X.project h true).Reaches Set.univ c)
    (o : (State.mk _ {0::c,1::c} (X.reduceOr f h)).Ok) :
    NextMissing (X.reduceOr f h) {0::c,1::c} := by
  intro g i m t s
  have lo : 0::c ∈ ({0::c,1::c} : Finset Addr) := by simp
  have hi : 1::c ∈ ({0::c,1::c} : Finset Addr) := by simp
  have R := feeds_projection (A:=D) (B:=E) (update_self_eq _) (project_lax l h true) w p false
  have S := feeds_projection (A:=D) (B:=E) (update_self_eq _) (project_lax l h true) w p true
  rcases Finset.mem_insert.mp m with rfl|m
  · have h₀ : (X.opened f h false rfl).Reaches Set.univ (0::c) := by
      unfold reduceOr at g
      have q := covered_back lo just_low g (d:=1::c) (transfer_left _ _ _ _ (fun u => u rfl) high_ctx)
      exact covers_left _ _ lo_hi (high_clear f) R q
    refine focus_child split_low (o.fresh lo) hi hi_lo just_high true (focus_or_low f h l r w p h₀) ?_ s
    exact occupied_left _ _ hi_lo (occupied _ _ h₀ R.hit)
  · obtain rfl := Finset.mem_singleton.mp m
    have q := covers_left _ _ hi_lo (low_clear f) S (covered hi just_high g)
    have h₁ := from_left _ _ hi_lo (high_clear f) q
    refine focus_child split_high (o.fresh hi) lo lo_hi just_low true (focus_or_high f h l r w p h₁) ?_ s
    exact occupied _ _ q S.hit

theorem focus_second_and (f : Fresh Γ c) (h : Γ c = some (conj (conj A B) (disj D E)))
    (l : X.Lax) (r : Rigid (X.project h true) c)
    (w : Rigid (X.project h false) c) (p : (X.project h false).Reaches Set.univ c)
    (o : (State.mk _ {0::c,1::c} (X.reduceAnd f h)).Ok) :
    NextMissing (X.reduceAnd f h) {0::c,1::c} := by
  intro g i m t s
  have lo : 0::c ∈ ({0::c,1::c} : Finset Addr) := by simp
  have hi : 1::c ∈ ({0::c,1::c} : Finset Addr) := by simp
  have R := feeds_projection (A:=A) (B:=B) (update_self_eq _) (project_lax l h false) w p false
  have S := feeds_projection (A:=A) (B:=B) (update_self_eq _) (project_lax l h false) w p true
  rcases Finset.mem_insert.mp m with rfl|m
  · have h₀ : (X.opened f h true rfl).Reaches Set.univ (0::c) := by
      unfold reduceAnd at g
      have q := covered_back lo just_low g (d:=1::c) (transfer_right _ _ _ _ (fun u => u rfl) high_ctx)
      exact covers_right _ _ lo_hi (high_clear f) R q
    refine focus_child split_low (o.fresh lo) hi hi_lo just_high false (focus_and_low f h l r w p h₀) ?_ s
    exact occupied_right _ _ hi_lo (occupied _ _ R.hit h₀)
  · obtain rfl := Finset.mem_singleton.mp m
    have q := covers_right _ _ hi_lo (low_clear f) S (covered hi just_high g)
    have h₁ := from_right _ _ hi_lo (high_clear f) q
    refine focus_child split_high (o.fresh hi) lo lo_hi just_low false (focus_and_high f h l r w p h₁) ?_ s
    exact occupied _ _ S.hit q

end PWS.LKStar.G12.Outer
