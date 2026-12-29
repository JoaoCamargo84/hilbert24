import ProofsWithoutSyntax.LKStarG12Windows

/-!
# Substitution of rectangular tests at a pair of dual connectives
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

/-- Two logical quantifiers on independent sets of colours.
At a corner the second family can depend on the colour of the
opposite child. All values in a positive rectangle must work. -/
def Corner (D : Matrix) (x : Slot) (l : Rows) (y : Slot) (m : Rows)
    (u v : Slot) (f : Rows) (K : Rows → Rows → Rows → Prop) : Prop :=
  Forces (D x l u (v :: f)) fun a r =>
    ∃ w b, r = w :: b ∧
      Forces (D y m w (a ++ b)) fun q t =>
        ∃ p e, t = p ++ e ∧ ctx p = ctx l ∧ K p q e

def Twins (D : Matrix) (x : Slot) (l : Rows) (y : Slot) (m : Rows)
    (u v : Slot) (f : Rows) (K : Rows → Rows → Rows → Prop) : Prop :=
  Corner D x l y m u v f K ∨ Corner D y m x l v u f (fun q p c => K p q c)

/-- A local colour test at a contraction. The inputs of each Fold
have one entry per root. The fold uses ordinary pointwise addition. -/
def Bundle (l m : Rows) (U V : Window) (L M c : Rows) : Prop :=
  ∃ p q a b g k, L = p ++ a ∧ M = q ++ b ∧ ctx p = ctx l ∧ ctx q = ctx m ∧
    Within U (p ++ q) ∧ Fold a b g ∧ Fold g c k ∧ Within V k

def Tiled (D : Matrix) (z : Slot) (f : Rows) (U V : Window)
    (x : Slot) (l d : Rows) (y : Slot) (m e : Rows) : Prop :=
  ∃ u v, z = par u v ∧ Twins D x (l ++ d) y (m ++ e) u v f (Bundle l m U V)

section Correct
variable {D : Matrix} {R : Compound.Cut} {x y z u v : Slot} {l m f d e : Rows}
  {K : Rows → Rows → Rows → Prop} {U V : Window}

def Reflects (D : Matrix) (R : Compound.Cut) : Prop :=
  ∀ x l y m, Represents (D x l y m) (R x l y m)

theorem corner_iff (h : Reflects D R) :
    Corner D x l y m u v f K ↔ ∃ p q c, Chain R x l y m u v f p q c ∧ K p q c := by
  unfold Corner
  rw [(h _ _ _ _).forces]
  constructor
  · rintro ⟨a,_,g,w,b,rfl,k⟩
    obtain ⟨q,_,i,p,c,rfl,t,j⟩ := (h _ _ _ _).forces.mp k
    exact ⟨p,q,c,⟨a,w,b,g,i,t⟩,j⟩
  · rintro ⟨p,q,c,⟨a,w,b,g,i,t⟩,j⟩
    exact ⟨a,_,g,w,b,rfl,(h _ _ _ _).forces.mpr ⟨q,_,i,p,c,rfl,t,j⟩⟩

theorem twins_iff (h : Reflects D R) :
    Twins D x l y m u v f K ↔ ∃ p q c, Orders R x l y m u v f p q c ∧ K p q c := by
  unfold Twins
  rw [corner_iff h,corner_iff h]
  constructor
  · rintro (⟨p,q,c,t,g⟩|⟨q,p,c,t,g⟩)
    · exact ⟨_,_,_,.inl t,g⟩
    · exact ⟨_,_,_,.inr t,g⟩
  · rintro ⟨p,q,c,t|t,g⟩
    · exact .inl ⟨_,_,_,t,g⟩
    · exact .inr ⟨_,_,_,t,g⟩

theorem tiled_iff (h : Reflects D R) :
    Tiled D z f U V x l d y m e ↔ Meets (Principal R x l d y m e z f) U V := by
  constructor
  · rintro ⟨u,v,rfl,t⟩
    obtain ⟨_,_,c,a,p,q,b,j,g,k,rfl,rfl,pl,qm,i,o,s,n⟩ := (twins_iff h).mp t
    exact ⟨_,_,⟨u,v,p,q,b,j,c,g,rfl,a,pl,qm,rfl,o,s⟩,i,n⟩
  · rintro ⟨_,k,⟨u,v,p,q,b,j,c,g,rfl,a,pl,qm,rfl,o,s⟩,i,n⟩
    exact ⟨u,v,rfl,(twins_iff h).mpr ⟨_,_,_,a,p,q,b,j,g,k,rfl,rfl,pl,qm,i,o,s,n⟩⟩

end Correct

end PWS.LKStar.G12.Probes
