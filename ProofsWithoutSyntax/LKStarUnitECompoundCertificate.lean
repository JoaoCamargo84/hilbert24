import ProofsWithoutSyntax.LKStarUnitECompoundMeasure

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## The calculated forests on all three sequents

The core realization here has the very same signed forest, with an
injective labelling into the finite set of names actually used. -/

open PWS.LKStar.Units.Structural.Weak (WProves)
open PWS.LKStar.Units.Image (Annals JoinOK Covers)
variable {Γ Δ Ω : ASeq} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {i j : Addr} {zs ws : List Addr} {l : Rows} {A B : Formula}

structure Decoded (X : Annals Γ) (zs : List Addr) (l : Rows) (N : NetAt ℕ) : Prop where
  fits : FitsAt Γ zs l
  layout : Layout zs l N
  picture : Picture X N
  typed : Sub N Γ
  ready : ∃ name, Ready name N
  exactCore : ∃ (p : Weak.WPT) (h : WProves p Γ) (g : (Weak.core p).Wire → ℕ),
    Function.Injective g ∧ Perm.annotate (Weak.core p) g = N ∧
    X.toData.Iso (Weak.toCombinatorialProof h).toData

theorem View.decoded (v : View X zs l) (a : Perm.Incomp Γ) (e : Enumerates Γ zs)
    (s : Sound l) : ∃ N, Decoded X zs l N := by
  obtain ⟨t,N,d,k⟩ := v
  obtain ⟨name,r⟩ := d.ready e.1 (d.incomp t a) s
  obtain ⟨u,f,h,inj,b,_⟩ := sequentialize_at r
  have sub (z) : u.concl z = none ∨ u.concl z = Γ z := by
    rw [h.2.1,targetOf]
    cases m : N z with
    | none => exact .inl rfl
    | some v => exact .inr (d.sub t m).symm
  obtain ⟨p,hp,g⟩ := Structural.Image.restore_core a (finite_of_enum e) h.1 sub
  subst u
  exact ⟨N,t,d,k,d.sub t,⟨name,r⟩,p,hp,f,inj,b,k.iso (b ▸ picture_core hp rfl inj)⟩

/-- The output forest can be read off directly from the calculation.
In particular its existence is established without invoking JoinOK on Z. -/
def Certificate (i j : Addr) (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) :=
  ∃ zs ws x y l m p q N M U,
    Enumerates Γ (i :: zs) ∧ Enumerates Δ (j :: ws) ∧ Enumerates Ω (zs ++ ws) ∧
    Decoded X (i :: zs) (x :: l) N ∧ Decoded Y (j :: ws) (y :: m) M ∧
    Calculate forest x l y m p q ∧ Decoded Z (zs ++ ws) (p ++ q) U

theorem certificate_iff (f : Frame Γ Δ Ω i j A)
    (a : Perm.Incomp Γ) (b : Perm.Incomp Δ) (c : Perm.Incomp Ω) :
    Large graphs i j X Y Z ↔ Certificate i j X Y Z := by
  constructor
  · rintro ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩
    have g : y.ty = x.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail d v.1).1]
    obtain ⟨N,n⟩ := u.decoded a e s
    obtain ⟨M,h⟩ := v.decoded b d t
    obtain ⟨U,r⟩ := w.decoded c (f.enumerates e d) (graph_safe k g s t).2.2
    rw [graph_forest] at k
    exact ⟨_,_,_,_,_,_,_,_,N,M,U,e,d,f.enumerates e d,n,h,k,r⟩
  · rintro ⟨zs,ws,x,y,l,m,p,q,N,M,U,e,d,_,u,v,k,w⟩
    rw [← graph_forest] at k
    exact ⟨_,_,_,_,_,_,_,_,e,d,⟨u.fits,N,u.layout,u.picture⟩,
      u.layout.sound e.1 u.ready.choose_spec,⟨v.fits,M,v.layout,v.picture⟩,
      v.layout.sound d.1 v.ready.choose_spec,k,⟨w.fits,U,w.layout,w.picture⟩⟩

theorem calculated_forest (f : Frame Γ Δ Ω i j A) (compound : 1 < rank A)
    (a : Perm.Incomp Γ) (b : Perm.Incomp Δ) (c : Perm.Incomp Ω) :
    Reduce f X Y Z ↔ Certificate i j X Y Z := by
  cases A with
  | lit | top | bot => exact absurd compound (by simp [rank])
  | conj | disj => exact certificate_iff f a b c

end PWS.LKStar.Units.Structural.Compound
