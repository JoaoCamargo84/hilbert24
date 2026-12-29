import ProofsWithoutSyntax.LKStarUnitDFCanon
import ProofsWithoutSyntax.LKStarUnitMFCanon

/-! # Mix-free marked paths in full LK with units

The two equations of `LKStarUnitDMFCode` are added as single contextual edges. Paths restrict
their vertices to Mix-free proofs of the fixed sequent before taking the equivalence closure.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.MixFree (PathIn)

variable {Γ : ASeq} {t p q u v : FPT} {x y z : Addr} {A B : Formula} {r : URule}

/-- A conjunction with both principal inputs weakened. -/
def K (x : Addr) (A B : Formula) (p q : FPT) : FPT :=
  .and x (.wk (0::x) A p) (.wk (1::x) B q)

/-- The full marked steps together with the two G5-MF equations. -/
inductive MFStep : FPT → FPT → Prop where
  | old {p q : FPT} : Step p q → MFStep p q
  | left {x : Addr} {A B : Formula} {p : FPT} : FGood (K x A B .star p) →
      MFStep (K x A B .star p) (.wk x (.conj A B) p)
  | right {x : Addr} {A B : Formula} {p : FPT} : FGood (K x A B p .star) →
      MFStep (K x A B p .star) (.wk x (.conj A B) p)
  | ctx {p q : FPT} (C : Context) : MFStep p q → MFStep (C.plug p) (C.plug q)

/-- Mix-free marked paths: all vertices prove `Γ` without Mix. -/
def MFPath (Γ : ASeq) : FPT → FPT → Prop :=
  PathIn (fun a => FProves a Γ ∧ fMixes a = 0) MFStep

lemma MFStep.law (e : MFStep p q) : Law p q := by
  induction e with
  | old a => exact a.law
  | left _ => exact law_o4.trans law_m5L.wk
  | right _ => exact law_o4.trans law_m5R.wk
  | ctx C _ i => exact i.context C

theorem MFStep.sound (e : MFStep p q) : MarkedEq p q := by
  induction e with
  | old a => exact MarkedEq.one a
  | left h =>
    exact (MarkedEq.one (.localRule .o4 h)).trans
      (MarkedEq.one (.ctx (.wk _ _ .hole) (.localRule .m5L (Context.good
        (C := .wk _ _ .hole) (Law.good law_o4 h)))))
  | right h =>
    exact (MarkedEq.one (.localRule .o4 h)).trans
      (MarkedEq.one (.ctx (.wk _ _ .hole) (.localRule .m5R (Context.good
        (C := .wk _ _ .hole) (Law.good law_o4 h)))))
  | ctx C _ i => exact i.ctx C

lemma pathIn_eqvGen {ok : FPT → Prop} {edge : FPT → FPT → Prop} (e : PathIn ok edge p q) :
    Relation.EqvGen edge p q := PathIn.forget e

theorem MFPath.sound (e : MFPath Γ p q) : MarkedEq p q := by
  have a := PathIn.forget e
  clear e
  induction a with
  | rel _ _ h => exact h.sound
  | refl => exact MarkedEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- Calculations whose edges keep the Mix count. -/
def Walk : FPT → FPT → Prop :=
  Relation.EqvGen (fun a b => MFStep a b ∧ fMixes a = fMixes b)

namespace Walk

lemma one (e : MFStep p q) (c : fMixes p = fMixes q) : Walk p q := .rel _ _ ⟨e,c⟩
lemma refl (p : FPT) : Walk p p := Relation.EqvGen.refl _
lemma symm (e : Walk p q) : Walk q p := Relation.EqvGen.symm _ _ e
lemma trans (e : Walk p q) (a : Walk q t) : Walk p t := Relation.EqvGen.trans _ _ _ e a

lemma sound (e : Walk p q) : MarkedEq p q := by
  induction e with
  | rel _ _ h => exact h.1.sound
  | refl => exact MarkedEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma good (e : Walk p q) (h : FGood p) : FGood q := e.sound.good h
lemma concl (e : Walk p q) : p.concl = q.concl := e.sound.structural.2

lemma mixes_eq (e : Walk p q) : fMixes p = fMixes q := by
  induction e with
  | rel _ _ a => exact a.2
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma path (e : Walk p q) (h : FProves p Γ) (m : fMixes p = 0) : MFPath Γ p q := by
  have a := PathIn.of_eqvGen (ok := fun u => FProves u Γ ∧ fMixes u = 0) e (by
    rintro a b ⟨s,c⟩
    obtain ⟨w,l⟩ := s.sound.structural
    simp only [FProves, w, l, c]) ⟨h,m⟩
  exact a.map _root_.id (fun _ x => x) (fun k => k.1)

lemma ctx (C : Context) (e : Walk p q) : Walk (C.plug p) (C.plug q) := by
  induction e with
  | rel a b m =>
    exact one (.ctx C m.1) (by rw [C.mixes (p:=a), C.mixes (p:=b), m.2])
  | refl => exact refl _
  | symm _ _ _ i => exact symm i
  | trans _ _ _ _ _ i j => exact trans i j

end Walk

lemma lift_mfstep {p q : Marked.MPT} (m : Marked.MFStep p q) : MFStep (ofM p) (ofM q) := by
  induction m with
  | old a => exact .old (lift_step a)
  | left h => exact .left (ofM_good h)
  | right h => exact .right (ofM_good h)
  | ctx C _ ih =>
    rw [ofM_plugC, ofM_plugC]
    exact .ctx (ofMC C) ih

/-- A G5-MF path is a full Mix-free path. -/
theorem lift_mfPath {p q : Marked.MPT} (e : Marked.MFPath Γ p q) : MFPath Γ (ofM p) (ofM q) :=
  e.map ofM (fun _ h => ⟨ofM_proves h.1, (fMixes_ofM _).trans h.2⟩) lift_mfstep

/-- A Mix-free normalization path is a Mix-free marked path. -/
lemma normPath_mf {w : WPT} (m : fMixes p = 0)
    (e : PathIn (NormVertex Γ p) Step p (ofW w)) : MFPath Γ p (ofW w) :=
  e.map _root_.id (fun _ k => ⟨k.1, k.2.2.1.trans m⟩) (fun s => .old s)

/-- **G5e without Mix.** Every vertex of the path is a Mix-free proof of `Γ`. -/
theorem hubIso_iff_mfPath (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (mp : fMixes p = 0) (mq : fMixes q = 0) :
    HubIso p q ↔ MFPath Γ p q := by
  obtain ⟨wp, np, cp, lp, ep⟩ := normalize hp op
  obtain ⟨wq, nq, cq, lq, eq⟩ := normalize hq oq
  constructor
  · intro h
    have w := (Marked.hubIso_iff_mfPath np nq (cp.trans mp) (cq.trans mq)).mp
      ((hubIso_iff_normal hp hq np nq lp lq).mp h)
    exact (normPath_mf mp ep).trans ((lift_mfPath w).trans (normPath_mf mq eq).symm)
  · intro e
    exact (hubIso_iff_markedEq hp hq op oq).mpr e.sound

/-- **Fixed-target Annals version without Mix.** -/
theorem annalsIso_iff_mfPath (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (mp : fMixes p = 0) (mq : fMixes q = 0) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      MFPath Γ p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (hubIso_iff_mfPath hp hq op oq mp mq)

end PWS.LKStar.Units.Structural.Weak.Full
