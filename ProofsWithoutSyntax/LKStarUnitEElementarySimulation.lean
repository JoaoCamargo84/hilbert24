import ProofsWithoutSyntax.LKStarUnitEElementaryPrincipal
import ProofsWithoutSyntax.LKStarUnitEElementaryPairs
import ProofsWithoutSyntax.LKStarUnitECompoundCommute

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

/-! # Forward simulation of arbitrary specified calculation witnesses -/

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


lemma route_perm (h : Route w t l m) : w.Perm t := by
  obtain ⟨a,b,h,_,rfl,rfl,_⟩ := h
  exact h.map Prod.fst

theorem send_steps {R : Cut} (s : Expands n R) (h : Sweep forest R A z f w p k) :
    Steps (.send n A z f w) (.val p k) := by
  induction h with
  | one => exact step .one
  | ax => exact step .ax
  | plugL _ e => exact step (.plugL e)
  | plugR _ e => exact step (.plugR e)
  | perm e _ i =>
    exact (step (.route (route_perm e))).trans ((under _ i).trans (step (.returnRoute e)))
  | gap _ _ i => exact (step .pad).trans ((under _ i).trans (step .returnPad))
  | par _ i => exact (step .par).trans ((under _ i).trans (step .returnPar))
  | sum a b _ i => exact (step (.add a)).trans ((under _ i).trans (step (.returnAdd b)))
  | split a _ i => exact (step (.split a)).trans i
  | mix l r g i j =>
    obtain ⟨rfl,k⟩ := (show Parallel _ _ _ _ _ _ from g)
    exact (step (.mix (paired l) (paired r))).trans
      ((both _ i j).trans ((step .combine).trans (zip_steps _ k)))
  | tensor l r g i j =>
    exact (step (.tensor (paired l) (paired r))).trans
      ((both _ i j).trans (rejoin_steps g))
  | fire a l r g i j =>
    exact (step (.fire a (paired l) (paired r))).trans
      ((both _ i j).trans (principal_steps s g))

theorem run_steps (n : ℕ) : Expands n (run forest n) := by
  induction n with
  | zero => intro x l y m p q h; cases h
  | succ n ih =>
    intro x l y m p q h
    rw [run] at h
    cases h with
    | erase g => cases g with
      | left => exact step .eraseL
      | right => exact step .eraseR
    | left a b h => exact (step (.left a b h.1)).trans (send_steps ih h.2)
    | right a b h =>
      exact (step (.right a b h.1)).trans ((under _ (send_steps ih h.2)).trans (step .swap))

theorem calculate_steps (h : Calculate graphs x l y m p q) :
    Steps (.cut (rank x.ty) x l y m) (.val p q) := by
  rw [graph_forest] at h
  exact run_steps _ h

end PWS.LKStar.Units.Structural.Elementary
