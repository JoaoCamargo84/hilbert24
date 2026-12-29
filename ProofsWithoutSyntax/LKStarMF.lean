import ProofsWithoutSyntax.LKStarMCanon
import ProofsWithoutSyntax.LKStarWMixFree

/-! # Marked local paths without Mix

The two equations below are single edges. Their interpretation in G5d
may pass through Mix. That interpretation is used only for soundness.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

/-- Counts of inference nodes, independent of all formula labels. -/
def mMixes : MPT → ℕ
  | .ax .. | .star => 0
  | .un _ _ p | .wk _ _ p | .mark _ p => mMixes p
  | .and _ p q => mMixes p + mMixes q
  | .mix p q => mMixes p + mMixes q + 1

def mAnds : MPT → ℕ
  | .ax .. | .star => 0
  | .un _ _ p | .wk _ _ p | .mark _ p => mAnds p
  | .and _ p q => mAnds p + mAnds q + 1
  | .mix p q => mAnds p + mAnds q

@[simp] theorem mMixes_embed (w : WPT) : mMixes (embed w) = wMixes w := by
  induction w <;> simp [embed, mMixes, wMixes, *]

@[simp] lemma mMixes_addr (σ : Addr → Addr) (p : MPT) :
    mMixes (p.readdress σ) = mMixes p := by
  induction p <;> simp [MPT.readdress, mMixes, *]

@[simp] lemma mAnds_addr (σ : Addr → Addr) (p : MPT) :
    mAnds (p.readdress σ) = mAnds p := by
  induction p <;> simp [MPT.readdress, mAnds, *]

@[simp] lemma mMixes_marks (l : List Addr) (p : MPT) : mMixes (marks l p) = mMixes p := by
  induction l <;> simp [marks, mMixes, *]

@[simp] lemma mAnds_marks (l : List Addr) (p : MPT) : mAnds (marks l p) = mAnds p := by
  induction l <;> simp [marks, mAnds, *]

lemma Rotation.counts (a : Rotation p q) : mMixes p = mMixes q ∧ mAnds p = mAnds q := by
  cases a <;> constructor <;> simp only [mMixes, mAnds, mMixes_addr, mAnds_addr] <;> omega

lemma Context.counts (C : Context) :
    mMixes (C.plug p) = mMixes (C.plug .star) + mMixes p ∧
    mAnds (C.plug p) = mAnds (C.plug .star) + mAnds p := by
  induction C <;> simp only [Context.plug, mMixes, mAnds] <;> omega

theorem Step.ands {b : Bool} (e : Step b p q) (a : mMixes p = 0) (d : mMixes q = 0) :
    mAnds p = mAnds q := by
  induction e with
  | localRule m _ =>
    cases m <;> simp only [mMixes, mAnds, mAnds_marks, mAnds_addr, axPad] at * <;> omega
  | perm m => exact m.counts.2
  | @ctx _ p q C _ ih =>
    obtain ⟨l,r⟩ := C.counts (p := p)
    obtain ⟨k,s⟩ := C.counts (p := q)
    rw [r,s,ih (by omega) (by omega)]

def OldPath (Γ : ASeq) : MPT → MPT → Prop :=
  PathIn (fun a => MProves a Γ ∧ mMixes a = 0) (Step true)

theorem oldPath_ands (e : OldPath Γ p q) : mAnds p = mAnds q := by
  let V := fun a => MProves a Γ ∧ mMixes a = 0
  suffices ∀ a b : Subtype V, Relation.EqvGen (fun a b : Subtype V => Step true a.val b.val)
      a b → mAnds a.val = mAnds b.val by
    obtain ⟨_,_,h⟩ := e
    exact this _ _ h
  intro a b h
  induction h with
  | rel a b m => exact Step.ands m a.property.2 b.property.2
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- A conjunction with both principal inputs weakened. -/
def K (x : Addr) (A B : Formula) (p q : MPT) : MPT :=
  .and x (.wk (0::x) A p) (.wk (1::x) B q)

inductive MFStep : MPT → MPT → Prop where
  | old {p q : MPT} : Step true p q → MFStep p q
  | left {x : Addr} {A B : Formula} {p : MPT} : MGood (K x A B .star p) →
      MFStep (K x A B .star p) (.wk x (.conj A B) p)
  | right {x : Addr} {A B : Formula} {p : MPT} : MGood (K x A B p .star) →
      MFStep (K x A B p .star) (.wk x (.conj A B) p)
  | ctx {p q : MPT} (C : Context) : MFStep p q → MFStep (C.plug p) (C.plug q)

def MFPath (Γ : ASeq) : MPT → MPT → Prop :=
  PathIn (fun a => MProves a Γ ∧ mMixes a = 0) MFStep

theorem MFStep.sound (e : MFStep p q) : MarkedEq p q := by
  induction e with
  | old a => exact Steps.one a
  | left h => exact ((Travel.single .o4).trans (Travel.single .m5L).wk h).promote
  | right h => exact ((Travel.single .o4).trans (Travel.single .m5R).wk h).promote
  | ctx C _ i => exact i.ctx C

theorem MFPath.sound (e : MFPath Γ p q) : MarkedEq p q := by
  have a := PathIn.forget e
  clear e
  induction a with
  | rel _ _ h => exact h.sound
  | refl => exact Steps.refl _
  | symm _ _ _ i => exact Steps.symm i
  | trans _ _ _ _ _ i j => exact Steps.trans i j

/-- An auxiliary closure for composing local calculations under contexts.
Each edge has equal Mix counts. A single good starting vertex supplies
the fixed sequent and Mix count at every vertex of the calculation. -/
def Walk : MPT → MPT → Prop :=
  Relation.EqvGen (fun a b => MFStep a b ∧ mMixes a = mMixes b)

namespace Walk

lemma one (e : MFStep p q) (c : mMixes p = mMixes q) : Walk p q := .rel _ _ ⟨e,c⟩
lemma refl (p : MPT) : Walk p p := Relation.EqvGen.refl _
lemma symm (e : Walk p q) : Walk q p := Relation.EqvGen.symm _ _ e
lemma trans (e : Walk p q) (a : Walk q t) : Walk p t := Relation.EqvGen.trans _ _ _ e a

lemma sound (e : Walk p q) : MarkedEq p q := by
  induction e with
  | rel _ _ h => exact h.1.sound
  | refl => exact Steps.refl _
  | symm _ _ _ i => exact Steps.symm i
  | trans _ _ _ _ _ i j => exact Steps.trans i j

lemma good (e : Walk p q) (h : MGood p) : MGood q := e.sound.good h
lemma concl (e : Walk p q) : p.concl = q.concl := e.sound.structural.2

lemma path (e : Walk p q) (h : MProves p Γ) (m : mMixes p = 0) : MFPath Γ p q := by
  have a := PathIn.of_eqvGen (ok := fun u => MProves u Γ ∧ mMixes u = 0) e (by
    rintro a b ⟨s,c⟩
    obtain ⟨w,l⟩ := s.sound.structural
    simp only [MProves, w, l, c]) ⟨h,m⟩
  exact a.map id (fun _ x => x) (fun k => k.1)

lemma ctx (C : Context) (e : Walk p q) : Walk (C.plug p) (C.plug q) := by
  induction e with
  | rel a b m =>
    exact one (.ctx C m.1) (by rw [(C.counts (p:=a)).1,(C.counts (p:=b)).1,m.2])
  | refl => exact refl _
  | symm _ _ _ i => exact symm i
  | trans _ _ _ _ _ i j => exact trans i j

lemma wk (e : Walk p q) : Walk (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : Walk p q) : Walk (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : Walk p q) : Walk (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : Walk p q) : Walk (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : Walk p q) : Walk (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma kL (e : Walk p q) : Walk (K x A B p t) (K x A B q t) := e.wk.andL
lemma kR (e : Walk p q) : Walk (K x A B t p) (K x A B t q) := e.wk.andR
lemma perm (a : Rotation p q) : Walk p q := one (.old (.perm a)) a.counts.1
lemma rule (a : Rule p q) (h : MGood p) (c : mMixes p = mMixes q := by rfl) :
    Walk p q := one (.old (.localRule a h)) c

end Walk

/-- Calculations requiring just well-formedness of the displayed source. -/
def Route (p q : MPT) := MGood p → Walk p q

lemma Route.trans (e : Route p q) (a : Route q t) : Route p t :=
  fun h => (e h).trans (a ((e h).good h))
lemma Route.ctx (C : Context) (e : Route p q) : Route (C.plug p) (C.plug q) :=
  fun h => (e (Context.good h)).ctx C
lemma Route.wk (e : Route p q) : Route (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma Route.un (e : Route p q) : Route (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma Route.andL (e : Route p q) : Route (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma Route.andR (e : Route p q) : Route (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma Route.kL (e : Route p q) : Route (K x A B p t) (K x A B q t) := e.wk.andL
lemma Route.kR (e : Route p q) : Route (K x A B t p) (K x A B t q) := e.wk.andR
lemma Route.rule (a : Rule p q) (c : mMixes p = mMixes q := by rfl) :
    Route p q := fun h => Walk.rule a h c
lemma Route.perm (e : MGood p → Rotation p q) : Route p q := fun h => Walk.perm (e h)
lemma Route.left : Route (K x A B .star p) (.wk x (.conj A B) p) :=
  fun h => Walk.one (.left h) (by simp [K, mMixes])
lemma Route.right : Route (K x A B p .star) (.wk x (.conj A B) p) :=
  fun h => Walk.one (.right h) (by simp [K, mMixes])

end PWS.LKStar.Weak.Marked
