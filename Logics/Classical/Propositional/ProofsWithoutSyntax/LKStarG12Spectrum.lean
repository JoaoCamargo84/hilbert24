import ProofsWithoutSyntax.LKStarG12ProbeLower
import ProofsWithoutSyntax.LKStarG12ProbeUpper

/-!
# Duality for the hierarchy of root probes
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

variable {D : Matrix} {R : Compound.Cut} {x y : Slot} {l m : Rows} {U V : Window}

lemma mandatory_iff (h : Reflects D R) :
    Mandatory D x l y m U V ↔ Meets (Sweep forest R x.ty y m (Marked x (quiet l))) U V := by
  constructor
  · intro g
    exact g _ (example_closed h)
  · rintro ⟨a,b,k,i,j⟩ W c
    exact accept c h k _ _ i j

theorem spectrum_iff (n : ℕ) : Reflects (spectrum n) (Compound.run forest n) := by
  induction n with
  | zero =>
    intro x l y m U V
    exact ⟨False.elim,fun ⟨_,_,k,_⟩ => k⟩
  | succ n ih =>
    intro x l y m U V
    simp only [spectrum,Compound.run,polar,mandatory_iff ih]
    constructor
    · rintro (⟨hx,i,j⟩ | ⟨hy,i,j⟩ | ⟨hx,hy,a,p,q,k,i,j⟩ | ⟨hy,hx,a,q,p,k,j,i⟩)
      · cases x with
        | gap => exact ⟨_,_,.erase (.left ..),i,j⟩
        | hit => cases hx
      · cases y with
        | gap => exact ⟨_,_,.erase (.right ..),i,j⟩
        | hit => cases hy
      · exact ⟨p,q,.left hx hy ⟨a,k⟩,i,j⟩
      · exact ⟨p,q,.right hx hy ⟨a,k⟩,i,j⟩
    · rintro ⟨p,q,t,i,j⟩
      cases t with
      | erase k =>
        cases k with
        | left => exact .inl ⟨rfl,i,j⟩
        | right => exact .inr (.inl ⟨rfl,i,j⟩)
      | left hx hy a => exact .inr (.inr (.inl ⟨hx,hy,a.1,_,_,a.2,i,j⟩))
      | right hx hy a => exact .inr (.inr (.inr ⟨hy,hx,a.1,_,_,a.2,j,i⟩))

theorem spectrum_forces {K : Rows → Rows → Prop} :
    Forces (spectrum (Image.rank x.ty) x l y m) K ↔
      ∃ a b, Calculate graphs x l y m a b ∧ K a b := by
  rw [graph_forest]
  exact (spectrum_iff _ _ _ _ _).forces

end PWS.LKStar.G12.Probes
