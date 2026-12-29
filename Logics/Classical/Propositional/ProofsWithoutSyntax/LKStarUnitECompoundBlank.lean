import ProofsWithoutSyntax.LKStarUnitECompoundWeak
import ProofsWithoutSyntax.LKStarUnitECutRebase

/-! G7e. A cut with a blank port, at an arbitrary formula.

If either port is unhit, the full calculation performs exactly the legal
erasures, whatever the cut formula. For constants one port is always
blank, so there this covers every case. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK joinOK_of_iso)
open PWS.LKStar.Units.Structural.Atomic (Port Allowed compose Retained)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Cell

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {a : ℕ} {s : Bool}
  {X : Annals Γ} {Y : Annals Δ} {Z Z' : Annals Ω} {L R : Port}

/-! ## Literal cuts -/

lemma retained_keeps (h : Retained L Z id) : Keeps L.X Z := by
  obtain ⟨g,k,e,a,c,r⟩ := h
  let f : Z.W ≃ L.X.W := e
  have r (u : Z.W) : g (f u) = Z.h u := r u
  refine ⟨f.symm,fun u v => ?_,fun u v => ?_,fun u => ?_⟩
  · have h : Z.C.Adj (f.symm u) (f.symm v) ↔ L.X.C.Adj (f (f.symm u)) (f (f.symm v)) := a _ _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    exact h.symm
  · have h : Z.colouring.r (f.symm u) (f.symm v) ↔
        L.X.colouring.r (f (f.symm u)) (f (f.symm v)) := c _ _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    exact h.symm
  · rw [← r (f.symm u),Equiv.apply_symm_apply]
    exact k u

lemma hit_blank : ¬ Nonempty L.Hit ↔ Blank L.X L.x := by
  constructor
  · intro n u m
    exact n ⟨(L.fibre.symm ⟨u,m⟩)⟩
  · rintro b ⟨i⟩
    exact b _ (L.fibre i).property

lemma go_blank (f : Atomic.Frame L R Ω) (b : Blank L.X L.x) : Go f Z ↔ Keeps L.X Z := by
  have n := hit_blank.mpr b
  have ok : Allowed L R := fun h => (n h).elim
  have k := retained_keeps (Atomic.erasure f ok n)
  constructor
  · rintro ⟨_,e⟩
    exact k.map (iso_refl _) e
  · exact fun h => ⟨ok,k.iso h⟩

lemma go_live (f : Atomic.Frame L R Ω) (b : Blank R.X R.x) (h : Go f Z) : Blank L.X L.x := by
  obtain ⟨ok,_⟩ := h
  exact hit_blank.mp fun n => hit_blank.mpr b (ok n)

/-- A literal cut with a blank port keeps a premise with a blank port. -/
theorem literal_blank (f : Atomic.Frame L R Ω) (b : Blank L.X L.x ∨ Blank R.X R.x) :
    G8a f Z ↔ (Blank L.X L.x ∧ Keeps L.X Z) ∨ (Blank R.X R.x ∧ Keeps R.X Z) := by
  constructor
  · rintro (h|h)
    · have l := b.elim id fun r => go_live f r h
      exact .inl ⟨l,(go_blank f l).mp h⟩
    · have r := b.elim (fun l => go_live f.swap l h) id
      exact .inr ⟨r,(go_blank f.swap r).mp h⟩
  · rintro (⟨l,h⟩|⟨r,h⟩)
    · exact .inl ((go_blank f l).mpr h)
    · exact .inr ((go_blank f.swap r).mpr h)

/-! ## Compound cuts -/

/-- The calculation starts from any presentation of its premises. -/
lemma large_iff (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (hx : JoinOK X) (hy : JoinOK Y)
    (d : Blank X i ∨ Blank Y j) :
    Large graphs i j X Y Z ↔ Erases i X Z ∨ Erases j Y Z := by
  constructor
  · rintro ⟨zs,ws,x,l,y,m,p,q,e,d',u,s,v,t,k,w⟩
    have dead : x.val = none ∨ y.val = none := d.imp u.blank.mpr v.blank.mpr
    rw [graph_forest] at k
    unfold Calculate at k
    cases n : rank x.ty with
    | zero => rw [n] at k; exact k.elim
    | succ n' =>
      rw [n] at k
      cases k with
      | erase g =>
        cases g with
        | left => exact .inl ⟨u.blank.mp rfl,(erase_view f e d' u rfl v.1).mp w⟩
        | right =>
          have len : zs.length = (blanks (ι:=ℕ) (ctx l)).length := by
            simpa [blanks,ctx] using u.1.length
          exact .inr ⟨v.blank.mp rfl,(erase_view f.swap d' e v rfl u.1).mp (w.swap len)⟩
      | left a b => exact (dead.elim a b).elim
      | right a b => exact (dead.elim a b).elim
  · intro r
    obtain ⟨zs,e⟩ := enumerate_first a f.first
    obtain ⟨ws,d⟩ := enumerate_first b f.second
    obtain ⟨x,l,u,s⟩ := present_head a.inc e hx
    obtain ⟨y,m,v,t⟩ := present_head b.inc d hy
    have start {p q : Rows} (g : Erase x l y m p q) : Calculate graphs x l y m p q := by
      rw [graph_forest]
      unfold Calculate
      cases n : rank x.ty with
      | zero => have := rank_pos x.ty; omega
      | succ n' => exact .erase g
    rcases r with ⟨o,k⟩|⟨o,k⟩
    · have g := u.blank.mpr o
      cases x with
      | hit => cases g
      | gap B => exact ⟨zs,ws,_,l,y,m,_,_,e,d,u,s,v,t,start (.left ..),
          (erase_view f e d u rfl v.1).mpr k⟩
    · have g := v.blank.mpr o
      cases y with
      | hit => cases g
      | gap B =>
        have len : ws.length = m.length := by simpa using v.1.length
        exact ⟨zs,ws,x,l,_,m,_,_,e,d,u,s,v,t,start (.right ..),
          ((erase_view f.swap d e v rfl u.1).mpr k).swap len⟩

/-- With a blank port, a cut at any formula performs the legal erasures
and nothing else. The kept premise is one whose own port is blank. -/
theorem erase_only (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (hx : JoinOK X) (hy : JoinOK Y) (d : Blank X i ∨ Blank Y j) :
    Reduce f X Y Z ↔ Erases i X Z ∨ Erases j Y Z := by
  cases A with
  | lit => exact literal_blank (f.atom X Y) d
  | top | bot => rfl
  | conj | disj => exact large_iff f a b hx hy d

/-- One blank port against a live one leaves a single class. -/
theorem erase_live (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (hx : JoinOK X) (hy : JoinOK Y) (d : Blank X i) (e : ¬ Blank Y j) :
    Reduce f X Y Z ↔ Keeps X Z := by
  rw [erase_only f a b hx hy (.inl d)]
  exact ⟨fun h => h.elim And.right fun h => (e h.1).elim,fun h => .inl ⟨d,h⟩⟩

/-- Two blank ports leave the two premises, each with the residual roots
of the other one unhit. -/
theorem erase_both (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (hx : JoinOK X) (hy : JoinOK Y) (d : Blank X i) (e : Blank Y j) :
    Reduce f X Y Z ↔ Keeps X Z ∨ Keeps Y Z := by
  rw [erase_only f a b hx hy (.inl d)]
  exact or_congr (and_iff_right d) (and_iff_right e)

end PWS.LKStar.Units.Structural.Compound
