import ProofsWithoutSyntax.LKStarUnitECompoundFrame

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers row shape joinOK_of_iso)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)

/-! ## A completed calculation over the given target -/

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {X X' : Annals Γ} {Y Y' : Annals Δ} {Z Z' : Annals Ω} {o : Ops}

def Large (o : Ops) (i j : Addr) (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) :=
  ∃ zs ws x l y m p q,
    Enumerates Γ (i :: zs) ∧ Enumerates Δ (j :: ws) ∧
    View X (i :: zs) (x :: l) ∧ Sound (x :: l) ∧
    View Y (j :: ws) (y :: m) ∧ Sound (y :: m) ∧
    Calculate o x l y m p q ∧ View Z (zs ++ ws) (p ++ q)

lemma Large.map (h : Large o i j X Y Z)
    (a : X.toData.Iso X'.toData) (b : Y.toData.Iso Y'.toData) (c : Z.toData.Iso Z'.toData) :
    Large o i j X' Y' Z' := by
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,e,d,u.map a,s,v.map b,t,k,w.map c⟩

lemma present_head (hi : Perm.Incomp Γ) {zs : List Addr}
    (e : Enumerates Γ (i :: zs)) (h : JoinOK X) :
    ∃ x l, View X (i :: zs) (x :: l) ∧ Sound (x :: l) := by
  obtain ⟨l,v,s⟩ := present hi e h
  cases l with
  | nil => exact (s.ne rfl).elim
  | cons => exact ⟨_,_,v,s⟩

theorem Large.total (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) : ∃ Z : Annals Ω, Large graphs i j X Y Z := by
  obtain ⟨zs,e⟩ := enumerate_first a f.first
  obtain ⟨ws,d⟩ := enumerate_first b f.second
  obtain ⟨x,l,u,s⟩ := present_head a.inc e hx
  obtain ⟨y,m,v,t⟩ := present_head b.inc d hy
  obtain ⟨ha,hl⟩ := f.tail e u.1
  obtain ⟨hb,hm⟩ := f.swap.tail d v.1
  have g : y.ty = x.ty.dual := by rw [ha,hb]
  obtain ⟨p,q,k⟩ := graph_total g s t
  obtain ⟨hp,hq,r⟩ := graph_safe k g s t
  obtain ⟨Z,w,_⟩ := realize c (f.enumerates e d) ((hl.replace hp).app (hm.replace hq)) r
  exact ⟨Z,zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩

theorem Large.sound (f : Frame Γ Δ Ω i j A) (c : Perm.Incomp Ω) (r : Large graphs i j X Y Z) :
    JoinOK Z := by
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := r
  have g : y.ty = x.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail d v.1).1]
  exact w.join c (f.enumerates e d) (graph_safe k g s t).2.2

end PWS.LKStar.Units.Structural.Compound
