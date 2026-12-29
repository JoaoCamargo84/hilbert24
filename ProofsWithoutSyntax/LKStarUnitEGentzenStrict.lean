import ProofsWithoutSyntax.LKStarUnitEGentzenMerge
import ProofsWithoutSyntax.LKStarUnitEGentzenFresh
import ProofsWithoutSyntax.LKStarUnitETwinTest
import ProofsWithoutSyntax.LKStarUnitDEmbed

/-! LK*W proofs as ordinary proofs. The calculus of G7d without contraction
of constants embeds node by node. Its proofs are the ordinary proofs without
twins, up to the equations, and freshening keeps them. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Structural.Perm (Addr ASeq URule)
open PWS.LKStar.Units.Structural.Weak (WPT WProves)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves Uni ofW stem uni_stem occurs_cone)
open PWS.LKStar.Units.Structural.Compound (Target)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Plain)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

variable {Γ : ASeq} {p q r : Paper Γ} {t : WPT}

/-- No contraction acts on a constant. -/
def Sober : FPT → Prop
  | .one _ | .ax .. | .ident .. | .star => True
  | .un .ctr x t => Sober t ∧
      ∀ A, t.concl (2 :: x) = some A → @Perm.contractible narrow A = true
  | .un (.or₀ _) _ t | .un (.or₁ _) _ t | .un .or₂ _ t => Sober t
  | .wk _ _ t | .mark _ t => Sober t
  | .and _ p q | .mix p q => Sober p ∧ Sober q

lemma concl_of (h : @WPT.WF narrow t) : (ofW t).concl = @WPT.concl narrow t :=
  (Weak.Full.ofW_concl (Image.Narrow.widen h).1).trans (Image.Narrow.widen h).2

lemma sober_of (h : @WPT.WF narrow t) : Sober (ofW t) := by
  induction t with
  | one | ax => trivial
  | wk x A t ih => exact ih h.1
  | and x p q ih jh => exact ⟨ih h.1,jh h.2.1⟩
  | mix p q ih jh => exact ⟨ih h.1,jh h.2.1⟩
  | un r x t ih =>
    have k := ih h.1
    cases r with
    | or₀ | or₁ | or₂ => exact k
    | ctr =>
      refine ⟨k,fun A a => ?_⟩
      obtain ⟨B,b,_,c⟩ := @Perm.ctr_seq_ne_none narrow _ _ h.2.1
      have a : (ofW t).concl (2 :: x) = some A := a
      rw [concl_of h.1,b] at a
      cases a; exact c

lemma narrow_of (h : (ofW t).WF) (s : Sober (ofW t)) : @WPT.WF narrow t := by
  induction t with
  | one => trivial
  | ax => exact h
  | wk x A t ih =>
    have k := ih h.1 s
    exact ⟨k,concl_of k ▸ h.2⟩
  | and x p q ih jh =>
    have a := ih h.1 s.1
    have b := jh h.2.1 s.2
    exact ⟨a,b,concl_of a ▸ concl_of b ▸ h.2.2⟩
  | mix p q ih jh =>
    have a := ih h.1 s.1
    have b := jh h.2.1 s.2
    exact ⟨a,b,concl_of a ▸ concl_of b ▸ h.2.2⟩
  | un r x t ih =>
    have a : @WPT.WF narrow t := ih h.1 (by cases r <;> first | exact s.1 | exact s)
    have g : r.fseq x (ofW t).concl ≠ none ∧ (ofW t).concl x = none := h.2
    rw [concl_of a] at g
    refine ⟨a,?_,g.2⟩
    cases r with
    | or₀ | or₁ | or₂ => exact g.1
    | ctr =>
      obtain ⟨A,x₁,x₂⟩ := Weak.Full.fctr_seq_ne_none g.1
      have k := s.2 A ((congrFun (concl_of a) _).trans x₁)
      rw [@Perm.ctr_seq_eq narrow _ _ _ x₁ x₂ k]
      simp

lemma sober_readdress {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C) (θ : FPT)
    (o : ∀ z, θ.Occurs z → z ∈ C) (s : Sober θ) : Sober (θ.readdress σ) := by
  induction θ with
  | one | ax | ident | star => trivial
  | wk x A t ih => exact ih (fun z h => o z (.inr h)) s
  | mark x t ih => exact ih o s
  | and x p q ih jh =>
    exact ⟨ih (fun z h => o z (.inr (.inl h))) s.1,jh (fun z h => o z (.inr (.inr h))) s.2⟩
  | mix p q ih jh =>
    exact ⟨ih (fun z h => o z (.inl h)) s.1,jh (fun z h => o z (.inr h)) s.2⟩
  | un r x t ih =>
    have k := ih (fun z h => o z (.inr h))
    cases r with
    | or₀ | or₁ | or₂ => exact k s
    | ctr =>
      refine ⟨k s.1,fun A a => s.2 A ?_⟩
      have hx := o x (.inl rfl)
      rwa [← U.cons x hx 2,U.concl t (fun z h => o z (.inr h)) (U.closed x hx 2)] at a

/-! ## Literal LK*W proofs -/

/-- The proof is an LK*W proof, read in full LK node by node. -/
def Strict (p : Paper Γ) : Prop := ∃ t, @WProves narrow t Γ ∧ p.tree = ofW t

/-- An LK*W proof as an ordinary proof. -/
def given (t : WPT) (h : @WProves narrow t Γ) : Paper Γ :=
  ⟨ofW t,Image.Narrow.proves_full h,Weak.Full.ofW_ordinary _⟩

/-- A tree of LK*W shape in full LK is an LK*W proof as soon as it contracts
no constant. -/
lemma strict_of (e : p.tree = ofW t) (s : Sober (ofW t)) : Strict p := by
  have g := p.proves
  have n := narrow_of (e ▸ g.1) s
  exact ⟨t,⟨n,by rw [← concl_of n,← e,g.2.1],g.2.2⟩,e⟩

lemma given_strict (h : @WProves narrow t Γ) : Strict (given t h) := ⟨t,h,rfl⟩

lemma Strict.source (s : Strict p) : ∃ t h, p = given t h := by
  obtain ⟨t,h,e⟩ := s
  obtain ⟨x,a,b⟩ := p
  cases e
  exact ⟨t,h,rfl⟩

/-- The translation of an LK*W proof does not depend on the calculus. -/
theorem given_cp (h : @WProves narrow t Γ) :
    (@Weak.toCombinatorialProof narrow Γ t h).toData.Iso (given t h).cp.toData :=
  Image.Narrow.annals_full h

theorem Strict.unit (s : Strict p) : UnitOK p.cp := by
  obtain ⟨t,h,rfl⟩ := s.source
  have k := (given t h).target
  exact ((Image.weak_image_iff k.inc k.fin _).mp ⟨t,h,iso_symm (given_cp h)⟩).2

theorem strict_exists {X : Annals Γ} (k : Target Γ) (j : JoinOK X) (u : UnitOK X) :
    ∃ q : Paper Γ, Strict q ∧ q.cp.toData.Iso X.toData := by
  obtain ⟨t,h,i⟩ := (Image.weak_image_iff k.inc k.fin X).mpr ⟨j,u⟩
  exact ⟨given t h,given_strict h,iso_symm (iso_trans i (given_cp h))⟩

/-- The weak image consists of the ordinary proofs which are LK*W proofs up
to the equations. -/
theorem unit_iff : UnitOK p.cp ↔ ∃ q, Strict q ∧ Related p q := by
  constructor
  · intro u
    obtain ⟨q,s,i⟩ := strict_exists p.target p.joins u
    exact ⟨q,s,related_iff.mpr (iso_symm i)⟩
  · rintro ⟨q,s,e⟩
    have i := related_iff.mp e
    have k := p.target
    obtain ⟨t,h,j⟩ := (Image.weak_image_iff k.inc k.fin _).mpr ⟨q.joins,s.unit⟩
    exact ((Image.weak_image_iff k.inc k.fin _).mp ⟨t,h,iso_trans i j⟩).2

/-- An ordinary proof has no twins exactly when it is in the weak image. -/
theorem Paper.unit_plain (p : Paper Γ) : UnitOK p.cp ↔ Plain p.cp :=
  PWS.LKStar.Units.Image.unitOK_plain p.joins

/-- Freshening an LK*W proof gives an LK*W proof. -/
theorem tag_strict {V : Type} [Fintype V] (v : V) (s : Strict p) :
    Strict (Fresh.tagPaper v p) := by
  obtain ⟨t,h,rfl⟩ := s.source
  let σ := stem (ofW t).concl (CutTree.tag v)
  have e : (Fresh.tagPaper v (given t h)).tree = ofW (t.readdress σ) :=
    (Weak.Full.ofW_readdress σ t).symm
  have q := (Image.Narrow.proves_full h).good
  have s : Sober (ofW (t.readdress σ)) := by
    rw [Weak.Full.ofW_readdress]
    exact sober_readdress (uni_stem q.2 (Fresh.tmap _ v)) _
      (fun z o => occurs_cone q.1 o) (sober_of h.1)
  exact strict_of e s

end PWS.LKStar.Units.Structural.Gentzen
