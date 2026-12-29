import ProofsWithoutSyntax.LKStarG12ProbeLaws

/-!
# The separating family of tests
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

variable {D : Matrix} {R : Compound.Cut} {A : Formula} {z : Slot} {f : Rows}
  {w : Marks} {p q : Rows} {U V : Window} {W : Board}

def exampleBoard (R : Compound.Cut) (A : Formula) (z : Slot) (f : Rows) : Board :=
  fun w => Meets (Sweep forest R A z f w)

lemma accepts_iff :
    Represents (exampleBoard R A z f w) (Sweep forest R A z f w) := fun _ _ => Iff.rfl

theorem example_closed (h : Reflects D R) : Closed D A z f (exampleBoard R A z f) := by
  constructor
  · exact fun a i _ _ l r => ⟨_,_,.ax a i,l,r⟩
  · exact fun _ i _ _ e l r => ⟨_,_,.plugL i e,l,r⟩
  · exact fun _ i _ _ e l r => ⟨_,_,.plugR i e,l,r⟩
  · intro w t U V a
    obtain ⟨l,d,k,⟨m,g,b⟩,c⟩ := accepts_iff.forces.mp a
    exact ⟨_,_,.perm g k,b,c⟩
  · intro B w U V a
    obtain ⟨l,d,k,b,c⟩ := accepts_iff.forces.mp a
    exact ⟨_,_,.gap B k,b,c⟩
  · intro x y w U V a
    obtain ⟨_,d,k,⟨u,v,l,rfl,b⟩,c⟩ := accepts_iff.forces.mp a
    exact ⟨_,_,.par k,b,c⟩
  · intro x y u w U V g a
    obtain ⟨_,d,k,⟨p,q,l,rfl,v,t,b⟩,c⟩ := accepts_iff.forces.mp a
    exact ⟨_,_,.sum g t k,b,c⟩
  · rintro x y u w U V g ⟨l,d,k,b,c⟩
    exact ⟨_,_,.split g k,b,c⟩
  · intro w t U V a
    obtain ⟨l,d,k,i⟩ := accepts_iff.forces.mp a
    obtain ⟨m,e,j,p,q,o,b,c⟩ := accepts_iff.forces.mp i
    exact ⟨_,_,.mix k j o,b,c⟩
  · intro x y w t U V a
    obtain ⟨_,d,k,u,l,rfl,i⟩ := accepts_iff.forces.mp a
    obtain ⟨_,e,j,v,m,rfl,_,q,⟨z,p,rfl,o⟩,b,c⟩ := accepts_iff.forces.mp i
    exact ⟨_,_,.tensor k j o,b,c⟩
  · intro x y w t U V g a
    obtain ⟨_,d,k,u,l,rfl,i⟩ := accepts_iff.forces.mp a
    obtain ⟨_,e,j,v,m,rfl,n⟩ := accepts_iff.forces.mp i
    obtain ⟨p,q,o,b,c⟩ := (tiled_iff h).mp n
    exact ⟨_,_,.fire g k j o,b,c⟩

end PWS.LKStar.G12.Probes
