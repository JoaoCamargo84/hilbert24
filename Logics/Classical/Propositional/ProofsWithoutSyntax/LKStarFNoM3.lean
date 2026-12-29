import ProofsWithoutSyntax.LKStarFLGc

/-! # Proposition L′ for full proofs, part 1: local moves without M3

`G5_LOCAL.md` §6, Proposition L′: M3 is redundant for local garbage collection.
`LRule'` lists O1–O4, M1, M2, M4 and M5 on full proofs: every rule of `LRule`
except `m3`. `L'Eq` is the equivalence closure of contextual `LRule'` steps
with well-formed redexes. The paper's proof applies M2(b) and M1 backwards,
so this is an equivalence, not a reduction.

A weakening may keep its own mark (`blk true`). Stacks of weakenings and
such marked blocks are `MPads`; the marked addresses lie in a given set.
This file proves the stack lemmas and the rebuilding lemmas for every rule.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type} {p q t u v w : FPT} {x y z : Addr} {A B : Formula} {r : URule}
  {a b : Part ι} {S T : Set Addr}

/-- The local rules without M3: O1–O4, M1, M2, M4 and M5. -/
inductive LRule' : FPT → FPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : FPT} {d c : ℕ} (b : Copies d c) :
      LRule' (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x : Addr} {y : Addr} {A : Formula} {B : Formula} {p : FPT} :
      LRule' (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x : Addr} {y : Addr} {A : Formula} {r : URule} {p : FPT} (b : y ∉ Inputs r x) :
      LRule' (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      LRule' (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      LRule' (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x : Addr} {y : Addr} {A : Formula} {p : FPT} {q : FPT} (b : y ≠ 0::x) :
      LRule' (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x : Addr} {y : Addr} {B : Formula} {p : FPT} {q : FPT} (b : y ≠ 1::x) :
      LRule' (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o4 {x : Addr} {A : Formula} {B : Formula} {p : FPT} {q : FPT} :
      LRule' (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o3a {x : Addr} {A : Formula} {p : FPT} :
      LRule' (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : FPT} :
      LRule' (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A : Formula} {B : Formula} {p : FPT} :
      LRule' (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A : Formula} {B : Formula} {p : FPT} :
      LRule' (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : FPT} :
      LRule' (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x : Addr} {y : Addr} {r : URule} {p : FPT} (n : y ≠ x) :
      LRule' (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x : Addr} {y : Addr} {A : Formula} {p : FPT} (n : y ≠ x) :
      LRule' (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p : FPT} {q : FPT} :
      LRule' (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2mixL {y : Addr} {p : FPT} {q : FPT} (a : p.concl y ≠ none) :
      LRule' (.mark y (.mix p q)) (.mix (.mark y p) q)
  | m2mixR {y : Addr} {p : FPT} {q : FPT} (a : q.concl y ≠ none) :
      LRule' (.mark y (.mix p q)) (.mix p (.mark y q))
  | m2andL {x : Addr} {y : Addr} {p : FPT} {q : FPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      LRule' (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x : Addr} {y : Addr} {p : FPT} {q : FPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      LRule' (.mark y (.and x p q)) (.and x p (.mark y q))
  | m2comm {x : Addr} {y : Addr} {p : FPT} :
      LRule' (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x : Addr} {p : FPT} :
      LRule' (.mark x (.mark x p)) (.mark x p)
  | m5L {p : FPT} :
      LRule' (.mix .star p) p
  | m5R {p : FPT} :
      LRule' (.mix p .star) p
  | m1R {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      LRule' (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p : FPT} {q : FPT} :
      LRule' (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | m4 {x : Addr} {y : Addr} {z : Addr} {n : ℕ} (b : z = x ∨ z = y) :
      LRule' (.mark z (.ax x y n)) (axPad x y n)
  | m4id {x : Addr} {y : Addr} {z : Addr} {A : Formula} (b : z = x ∨ z = y) :
      LRule' (.mark z (.ident x y A)) (idPad x y A)

theorem LRule'.lrule {p q : FPT} : LRule' p q → LRule p q
  | o2 b => .o2 b
  | ww => .ww
  | wun b => .wun b
  | wmixL => .wmixL
  | wmixR => .wmixR
  | wandL b => .wandL b
  | wandR b => .wandR b
  | o4 => .o4
  | o3a => .o3a
  | o3b => .o3b
  | o3c => .o3c
  | o3d => .o3d
  | m2un => .m2un
  | m2side n => .m2side n
  | m2wk n => .m2wk n
  | m2and => .m2and
  | m2mixL a => .m2mixL a
  | m2mixR a => .m2mixR a
  | m2andL a n => .m2andL a n
  | m2andR a n => .m2andR a n
  | m2comm => .m2comm
  | m2idem => .m2idem
  | m5L => .m5L
  | m5R => .m5R
  | m1R => .m1R
  | m1L => .m1L
  | m4 b => .m4 b
  | m4id b => .m4id b

/-- One `LRule'` with a well-formed redex, in an arbitrary context. -/
inductive LStep' : FPT → FPT → Prop where
  | rule {p q : FPT} : LRule' p q → FGood p → LStep' p q
  | ctx {p q : FPT} (C : Context) : LStep' p q → LStep' (C.plug p) (C.plug q)

theorem LStep'.step (s : LStep' p q) : Step p q := by
  induction s with
  | rule m h => exact .localRule m.lrule.rule h
  | ctx C _ ih => exact .ctx C ih

/-- Each step is one rule other than M3, with a well-formed redex, in one context. -/
theorem LStep'.exists_ctx (s : LStep' p q) :
    ∃ (C : Context) (a b : FPT), LRule' a b ∧ FGood a ∧ p = C.plug a ∧ q = C.plug b := by
  induction s with
  | rule m h => exact ⟨.hole, _, _, m, h, rfl, rfl⟩
  | ctx C _ ih =>
    obtain ⟨D, a, b, m, h, rfl, rfl⟩ := ih
    exact ⟨C.comp D, a, b, m, h, (Context.plug_comp C D a).symm, (Context.plug_comp C D b).symm⟩

/-- **The local equivalence without M3.** -/
def L'Eq : FPT → FPT → Prop := Relation.EqvGen LStep'

namespace L'Eq

lemma one (s : LStep' p q) : L'Eq p q := .rel _ _ s
lemma refl (p : FPT) : L'Eq p p := Relation.EqvGen.refl _
lemma symm (e : L'Eq p q) : L'Eq q p := Relation.EqvGen.symm _ _ e
lemma trans (e : L'Eq p q) (d : L'Eq q t) : L'Eq p t := Relation.EqvGen.trans _ _ _ e d
lemma fwd (m : LRule' p q) (h : FGood p) : L'Eq p q := one (.rule m h)

lemma ctx (C : Context) (e : L'Eq p q) : L'Eq (C.plug p) (C.plug q) := by
  induction e with
  | rel _ _ s => exact one (.ctx C s)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma wk (e : L'Eq p q) : L'Eq (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : L'Eq p q) : L'Eq (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : L'Eq p q) : L'Eq (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : L'Eq p q) : L'Eq (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : L'Eq p q) : L'Eq (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : L'Eq p q) : L'Eq (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : L'Eq p q) : L'Eq (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)

lemma structural (e : L'Eq p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | rel _ _ s => exact s.step.structural
  | refl => exact ⟨Iff.rfl, rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm, i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1, i.2.trans j.2⟩

lemma good (e : L'Eq p q) (h : FGood p) : FGood q :=
  ⟨e.structural.1.mp h.1, by rw [← e.structural.2]; exact h.2⟩

/-- An equivalence without M3 is in particular a marked equivalence. -/
lemma markedEq (e : L'Eq p q) : MarkedEq p q := by
  induction e with
  | rel _ _ s => exact MarkedEq.one s.step
  | refl => exact MarkedEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end L'Eq

/-- A route without M3 from a well-formed source. -/
def NT (p q : FPT) : Prop := FGood p → L'Eq p q

namespace NT

lemma refl (p : FPT) : NT p p := fun _ => L'Eq.refl _
lemma single (m : LRule' p q) : NT p q := fun h => L'Eq.fwd m h
lemma of_eq (e : L'Eq p q) : NT p q := fun _ => e
lemma trans (e : NT p q) (d : NT q t) : NT p t := fun h => (e h).trans (d ((e h).good h))
lemma ctx (C : Context) (e : NT p q) : NT (C.plug p) (C.plug q) :=
  fun h => (e (Context.good h)).ctx C
lemma wk (e : NT p q) : NT (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : NT p q) : NT (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : NT p q) : NT (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : NT p q) : NT (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : NT p q) : NT (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : NT p q) : NT (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : NT p q) : NT (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)

/-- A rule applied backwards, once its source is known to be well formed. -/
lemma back (m : LRule' p q) (w : ∀ _ : FGood q, p.WF) (c : p.concl = q.concl) : NT q p :=
  fun h => (L'Eq.fwd m (h.build (w h) c)).symm

end NT

/-! ## Rules applied backwards -/

/-- M2(a) backwards: a mark passes below a weakening at another address. -/
lemma NT.unwk (n : y ≠ x) : NT (.wk x A (.mark y p)) (.mark y (.wk x A p)) :=
  NT.back (.m2wk n) (fun h => ⟨⟨h.1.1.1, h.1.2⟩, by simpa [FPT.concl, addRoot, n] using h.1.1.2⟩) rfl

/-- M2(a) backwards through a unary rule at another address. -/
lemma NT.unside (n : y ≠ x) (i : y ∉ Inputs r x) :
    NT (.un r x (.mark y p)) (.mark y (.un r x p)) :=
  NT.back (.m2side n) (fun h => ⟨⟨h.1.1.1, h.1.2.1, h.1.2.2⟩,
    wconcl_un_ne_none_of h.1.1.2 i h.1.2.2⟩) rfl

lemma NT.unmixL : NT (.mix (.mark y p) q) (.mark y (.mix p q)) := by
  intro h
  exact (L'Eq.fwd (.m2mixL h.1.1.2) (h.build ⟨⟨h.1.1.1, h.1.2⟩, mix_ne_none_left h.1.1.2⟩ rfl)).symm

lemma NT.unmixR : NT (.mix p (.mark y q)) (.mark y (.mix p q)) := by
  intro h
  exact (L'Eq.fwd (.m2mixR h.1.2.1.2)
    (h.build ⟨⟨h.1.1, h.1.2.1.1, h.1.2.2⟩, mix_ne_none_right h.1.2.1.2⟩ rfl)).symm

lemma NT.unandL (n : y ≠ 0::x) : NT (.and x (.mark y p) q) (.mark y (.and x p q)) := by
  intro h
  obtain ⟨_, _, px, _, _, p1, _⟩ := h.and_facts
  have a : p.concl y ≠ none := h.1.1.2
  have w : (FPT.and x p q).WF := ⟨h.1.1.1, h.1.2.1, h.1.2.2⟩
  have m : (FPT.and x p q).concl y ≠ none := by
    rw [and_concl_of_ne (by rintro rfl; exact a px) n (by rintro rfl; exact a p1)]
    exact or_ne_none_left a
  exact (L'Eq.fwd (.m2andL a n) (h.build ⟨w, m⟩ rfl)).symm

lemma NT.unandR (n : y ≠ 1::x) : NT (.and x p (.mark y q)) (.mark y (.and x p q)) := by
  intro h
  obtain ⟨_, _, _, qx, _, _, q0⟩ := h.and_facts
  have a : q.concl y ≠ none := h.1.2.1.2
  have w : (FPT.and x p q).WF := ⟨h.1.1, h.1.2.1.1, h.1.2.2⟩
  have m : (FPT.and x p q).concl y ≠ none := by
    rw [and_concl_of_ne (by rintro rfl; exact a qx) (by rintro rfl; exact a q0) n]
    cases e : p.concl y <;> simp_all
  exact (L'Eq.fwd (.m2andR a n) (h.build ⟨w, m⟩ rfl)).symm

/-- M2(b) backwards: marks on all inputs of a unary rule merge below it. -/
lemma NT.unm2un : NT (.un r x (marks (Inputs r x) p)) (.mark x (.un r x p)) := by
  intro h
  have w : (FPT.un r x p).WF := by
    obtain ⟨a, b, c⟩ := h.1
    rw [marks_wf] at a
    rw [marks_concl] at b c
    exact ⟨a.1, b, c⟩
  have m : (FPT.un r x p).concl x ≠ none := by
    have b := h.1.2.1
    rw [marks_concl] at b
    simpa [FPT.concl, unOp] using b
  exact (L'Eq.fwd .m2un (h.build ⟨w, m⟩ (by simp [FPT.concl]))).symm

/-- M2(b) backwards at a conjunction. -/
lemma NT.unm2and : NT (.and x (.mark (0::x) p) (.mark (1::x) q)) (.mark x (.and x p q)) := by
  intro h
  have w : (FPT.and x p q).WF := ⟨h.1.1.1, h.1.2.1.1, h.1.2.2⟩
  have m : (FPT.and x p q).concl x ≠ none := by
    simpa [FPT.concl] using andSeq_live h.1.1.2 h.1.2.1.2
  exact (L'Eq.fwd .m2and (h.build ⟨w, m⟩ rfl)).symm

/-- M1 backwards: drop the mark on the right conjunct. -/
lemma NT.unm1R : NT (.and x (.wk (0::x) A p) (.mark (1::x) q)) (.and x (.wk (0::x) A p) q) :=
  NT.back .m1R (fun h => ⟨h.1.1, h.1.2.1.1, h.1.2.2⟩) rfl

/-- M1 backwards: drop the mark on the left conjunct. -/
lemma NT.unm1L : NT (.and x (.mark (0::x) p) (.wk (1::x) B q)) (.and x p (.wk (1::x) B q)) :=
  NT.back .m1L (fun h => ⟨h.1.1.1, h.1.2.1, h.1.2.2⟩) rfl


/-! ## Weakening stacks with marked blocks -/

/-- A weakening at `x`, carrying its own mark when the flag is set. -/
def wkb : Bool → Addr → Formula → FPT → FPT
  | true, x, A, t => .mark x (.wk x A t)
  | false, x, A, t => .wk x A t

@[simp] lemma wkb_concl (b : Bool) : (wkb b x A t).concl = addRoot x A t.concl := by
  cases b <;> rfl

lemma wkb_wf (b : Bool) : (wkb b x A t).WF ↔ t.WF ∧ t.concl x = none := by
  cases b <;> simp [wkb, FPT.WF, FPT.concl, addRoot]

lemma FGood.ofWkb {b : Bool} (h : FGood (wkb b x A t)) : FGood t := by
  cases b
  · exact h.wk
  · exact h.mark.wk

lemma wkb_readdress (σ : Addr → Addr) (b : Bool) :
    (wkb b x A t).readdress σ = wkb b (σ x) A (t.readdress σ) := by
  cases b <;> rfl

lemma L'Eq.inWkb (b : Bool) (e : L'Eq p q) : L'Eq (wkb b x A p) (wkb b x A q) := by
  cases b
  · exact e.wk
  · exact e.wk.mark

lemma NT.inWkb (b : Bool) (e : NT p q) : NT (wkb b x A p) (wkb b x A q) := by
  cases b
  · exact e.wk
  · exact e.wk.mark

/-- Weakening stacks whose weakenings at addresses of `S` may carry their mark. -/
inductive MPads (S : Set Addr) (p : FPT) : FPT → Prop where
  | base : MPads S p p
  | cons {b : Bool} {x : Addr} {A : Formula} {t : FPT} (k : b = true → x ∈ S) :
      MPads S p t → MPads S p (wkb b x A t)

lemma MPads.of_pads (d : Pads p t) : MPads S p t := by
  induction d with
  | base => exact .base
  | wk _ ih => exact .cons (b := false) (fun e => by cases e) ih

lemma MPads.pads (d : MPads ∅ p t) : Pads p t := by
  induction d with
  | base => exact .base
  | @cons b x A t k _ ih =>
    cases b
    · exact .wk ih
    · exact (k rfl).elim

lemma MPads.sub (a : MPads S p t) (h : FGood t) (m : p.concl x ≠ none) :
    t.concl x = p.concl x := by
  induction a with
  | base => rfl
  | @cons b z A q _ _ i =>
    have c := i h.ofWkb
    have n : x ≠ z := by
      rintro rfl
      exact m (c.symm.trans ((wkb_wf b).mp h.1).2)
    simpa [addRoot, n] using c

lemma MPads.good (a : MPads S p t) (h : FGood t) : FGood p := by
  induction a with
  | base => exact h
  | cons _ _ i => exact i h.ofWkb

/-- A block is at an address absent from the base. -/
lemma MPads.no_wk {b : Bool} (d : MPads S p v) (h : FGood (wkb b y B v))
    (l : p.concl x ≠ none) : y ≠ x := by
  rintro rfl
  exact l ((d.sub h.ofWkb l).symm.trans ((wkb_wf b).mp h.1).2)

/-- Only the marked addresses that are roots and absent from the base matter. -/
lemma MPads.restrict (d : MPads S p t) (h : FGood t)
    (k : ∀ z ∈ S, t.concl z ≠ none → p.concl z = none → z ∈ T) : MPads T p t := by
  induction d with
  | base => exact .base
  | @cons b y A t m d ih =>
    have g := h.ofWkb
    refine .cons (fun e => k y (m e) (by simp [addRoot]) ?_) (ih g fun z hz c n => k z hz ?_ n)
    · by_contra n
      exact n ((d.sub g n).symm.trans ((wkb_wf b).mp h.1).2)
    · by_cases e : z = y
      · subst z; simp [addRoot]
      · simpa [addRoot, e] using c

lemma MPads.mono (d : MPads S p t) (c : S ⊆ T) : MPads T p t := by
  induction d with
  | base => exact .base
  | cons k _ ih => exact .cons (fun e => c (k e)) ih

lemma MPads.rename (σ : Addr → Addr) (d : MPads S p v) (h : FGood v)
    (k : ∀ z ∈ S, v.concl z ≠ none → σ z ∈ T) : MPads T (p.readdress σ) (v.readdress σ) := by
  induction d with
  | base => exact .base
  | @cons b y A t m d ih =>
    rw [wkb_readdress]
    refine .cons (fun e => k y (m e) (by simp [addRoot])) (ih h.ofWkb fun z hz c => k z hz ?_)
    by_cases e : z = y
    · subst z; simp [addRoot]
    · simpa [addRoot, e] using c

/-! ## Exchanging blocks -/

/-- Two blocks at different addresses exchange without M3. -/
lemma NT.swap {b c : Bool} {F C : Formula} (n : x ≠ y) :
    NT (wkb c y C (wkb b x F v)) (wkb b x F (wkb c y C v)) := by
  cases c <;> cases b
  · exact NT.single .ww
  · exact (NT.unwk n).trans (NT.single .ww).mark
  · exact (NT.single .ww).mark.trans (NT.single (.m2wk (Ne.symm n)))
  · exact ((NT.unwk n).mark.trans (NT.single .m2comm)).trans
      ((NT.single .ww).mark.mark.trans (NT.single (.m2wk (Ne.symm n))).mark)

/-- Bring the block at `x` to the top of the stack. -/
lemma MPads.expose (s : MPads S p t) (h : FGood t) (n : p.concl x = none)
    (m : t.concl x ≠ none) : ∃ b v, (b = true → x ∈ S) ∧ MPads S p v ∧
      L'Eq t (wkb b x ((t.concl x).getD (lit 0 false)) v) := by
  induction s with
  | base => exact (m n).elim
  | @cons c y C t k d i =>
    by_cases e : x = y
    · subst y
      refine ⟨c, t, k, d, ?_⟩
      simp only [wkb_concl, addRoot, ite_true, Option.getD_some]
      exact L'Eq.refl _
    have g : (wkb c y C t).concl x = t.concl x := by simp [addRoot, e]
    obtain ⟨b, v, kb, l, u⟩ := i h.ofWkb (g ▸ m)
    refine ⟨b, wkb c y C v, kb, .cons k l, ?_⟩
    rw [g]
    have f := u.inWkb c (x := y) (A := C)
    exact f.trans (NT.swap e (f.good h))

/-- Two plain stacks over the same base with the same conclusion are related. -/
lemma Pads.unique' (a : Pads p t) (b : Pads p q) (ht : FGood t) (hq : FGood q)
    (c : t.concl = q.concl) : L'Eq t q := by
  induction b generalizing t with
  | base =>
    cases a with
    | base => exact L'Eq.refl _
    | @wk x A v a =>
      have n : p.concl x ≠ none := by rw [← c]; simp [FPT.concl,addRoot]
      exact (n ((a.sub ht.wk n).symm.trans ht.1.2)).elim
  | @wk x A q b i =>
    have e : t.concl x = some A := by rw [c]; simp [FPT.concl,addRoot]
    have n : p.concl x = none := by
      by_contra m; exact m ((b.sub hq.wk m).symm.trans hq.1.2)
    obtain ⟨bb, v, kb, d, m⟩ := (MPads.of_pads (S := ∅) a).expose ht n (by simp [e])
    cases bb
    · rw [e,Option.getD_some] at m
      have w := m.good ht
      have f : v.concl = q.concl := by
        funext z
        by_cases l : z = x
        · subst z; exact w.1.2.trans hq.1.2.symm
        simpa [wkb, FPT.concl,addRoot,l] using congrFun (m.structural.2.symm.trans c) z
      exact m.trans (i d.pads w.wk hq.wk f).wk
    · exact (kb rfl).elim

/-! ## Normal forms modulo a stack with marked blocks -/

/-- `t` is equivalent, without M3, to a stack over `u` whose marked blocks lie in `S`. -/
def Normal' (S : Set Addr) (t u : FPT) := ∃ v, L'Eq t v ∧ MPads S u v

lemma Normal'.refl (t : FPT) : Normal' S t t := ⟨_, L'Eq.refl _, .base⟩
lemma Normal'.of_eq (e : L'Eq t p) : Normal' S t p := ⟨_, e, .base⟩
lemma Normal'.pre (e : L'Eq t p) (n : Normal' S p q) : Normal' S t q := by
  obtain ⟨v, b, a⟩ := n
  exact ⟨v, e.trans b, a⟩
lemma Normal'.addWkb {b : Bool} (k : b = true → x ∈ S) (n : Normal' S t p) :
    Normal' S (wkb b x A t) p := by
  obtain ⟨v, e, a⟩ := n
  exact ⟨_, e.inWkb b, .cons k a⟩

lemma Normal'.dead (n : Normal' S t p) (h : FGood t) (z : p.concl x = none)
    (m : t.concl x ≠ none) :
    ∃ b A v, (b = true → x ∈ S) ∧ L'Eq t (wkb b x A v) ∧ MPads S p v := by
  obtain ⟨v, e, a⟩ := n
  obtain ⟨b, w, k, d, f⟩ := a.expose (e.good h) z (by rw [← e.structural.2]; exact m)
  exact ⟨b, _, w, k, e.trans f, d⟩

/-- With the base fixed and no marked blocks, the stack is unique. -/
lemma Normal'.finish (n : Normal' ∅ t p) (h : FGood t) (d : Pads p q) (w : FGood q)
    (c : q.concl = t.concl) : L'Eq t q := by
  obtain ⟨v, b, a⟩ := n
  exact b.trans (a.pads.unique' d (b.good h) w (b.structural.2.symm.trans c.symm))

/-- Move every block of the stack through a rule. -/
lemma MPads.through (C : Context) (d : MPads S p v) (h : FGood (C.plug v))
    (step : ∀ (u : FPT) (b : Bool) (y : Addr) (B : Formula), MPads S p u →
      (b = true → y ∈ S) → NT (C.plug (wkb b y B u)) (wkb b y B (C.plug u)))
    (done : FGood (C.plug p) → Normal' S (C.plug p) t) : Normal' S (C.plug v) t := by
  induction d with
  | base => exact done h
  | @cons b y B u k d ih =>
    have e := step _ _ _ _ d k h
    exact Normal'.pre e ((ih (e.good h).ofWkb).addWkb k)

lemma NT.wkb_mixL (b : Bool) : NT (.mix (wkb b y B u) q) (wkb b y B (.mix u q)) := by
  cases b
  · exact NT.single .wmixL
  · exact NT.unmixL.trans (NT.single .wmixL).mark

lemma NT.wkb_mixR (b : Bool) : NT (.mix p (wkb b y B u)) (wkb b y B (.mix p u)) := by
  cases b
  · exact NT.single .wmixR
  · exact NT.unmixR.trans (NT.single .wmixR).mark

lemma NT.wkb_andL (b : Bool) (n : y ≠ 0::x) :
    NT (.and x (wkb b y B u) q) (wkb b y B (.and x u q)) := by
  cases b
  · exact NT.single (.wandL n)
  · exact (NT.unandL n).trans (NT.single (.wandL n)).mark

lemma NT.wkb_andR (b : Bool) (n : y ≠ 1::x) :
    NT (.and x p (wkb b y B u)) (wkb b y B (.and x p u)) := by
  cases b
  · exact NT.single (.wandR n)
  · exact (NT.unandR n).trans (NT.single (.wandR n)).mark

lemma NT.wkb_un (b : Bool) (i : y ∉ Inputs r x) :
    NT (.un r x (wkb b y B u)) (wkb b y B (.un r x u)) := by
  cases b
  · exact NT.single (.wun i)
  · intro h
    have n : y ≠ x := by
      rintro rfl
      exact absurd h.1.2.2 (by simp [addRoot])
    exact ((NT.unside n i).trans (NT.single (.wun i)).mark) h

lemma normal_mix' (h : FGood (.mix p q)) (s : Normal' S p (node a)) (d : Normal' S q (node b)) :
    Normal' S (.mix p q) (node (a.join b)) := by
  obtain ⟨v, e, l⟩ := s
  obtain ⟨w, f, r⟩ := d
  have c := (e.mixL (t := q)).trans (f.mixR (t := v))
  apply Normal'.pre c
  apply l.through (.mixL .hole w) (c.good h) (fun _ b _ _ _ _ => NT.wkb_mixL b)
  intro k
  apply r.through (.mixR (node a) .hole) k (fun _ b _ _ _ _ => NT.wkb_mixR b)
  intro z
  cases a with
  | zero => exact .of_eq (L'Eq.fwd .m5L z)
  | tree u j =>
    cases b with
    | zero => exact .of_eq (L'Eq.fwd .m5R z)
    | tree => exact Normal'.refl _

lemma normal_pair' (h : FGood (.and x p q)) (s : Normal' S p (node a)) (d : Normal' S q (node b))
    (ha : a.concl (0::x) ≠ none) (hb : b.concl (1::x) ≠ none) :
    Normal' S (.and x p q) (node (a.pair x b)) := by
  obtain ⟨v, e, l⟩ := s
  obtain ⟨w, f, r⟩ := d
  have c := (e.andL (t := q) (x := x)).trans (f.andR (t := v))
  apply Normal'.pre c
  apply l.through (.andL x .hole w) (c.good h)
    (fun u b y B k _ g => NT.wkb_andL b (k.no_wk (Context.good (C := .andL x .hole w) g)
      (by simpa using ha)) g)
  intro k
  apply r.through (.andR x (node a) .hole) k
    (fun u b y B k _ g => NT.wkb_andR b (k.no_wk (Context.good (C := .andR x (node a) .hole) g)
      (by simpa using hb)) g)
  intro _
  cases a with
  | zero => exact (ha rfl).elim
  | tree =>
    cases b with
    | zero => exact (hb rfl).elim
    | tree => exact Normal'.refl _

lemma normal_un' (h : FGood (.un r x p)) (s : Normal' S p (node a))
    (ha : ∀ z ∈ Inputs r x, a.concl z ≠ none) :
    Normal' S (.un r x p) (node (a.unary r x)) := by
  obtain ⟨v, e, l⟩ := s
  have c := e.un (r := r) (x := x)
  apply Normal'.pre c
  apply l.through (.un r x .hole) (c.good h)
    (fun u b y B k _ g => NT.wkb_un b (fun i => k.no_wk (Context.good (C := .un r x .hole) g)
      (by simpa using ha y i) rfl) g)
  intro w
  cases a with
  | zero =>
    have d := w.1.2.1
    cases r <;> exact (d rfl).elim
  | tree => exact Normal'.refl _

/-! ## A conjunction with both conjuncts dead -/

lemma MPads.not_root {b : Bool} (h : FGood (wkb b y B v)) : v.concl y = none :=
  ((wkb_wf b).mp h.1).2

/-- Both conjuncts expose a block; M1 or M2(b) backwards removes or merges their
marks, and O4 builds the weakening of the conjunction. -/
lemma normal_both' {S₀ S₁ : Set Addr} (h : FGood (.and x p q))
    (s : Normal' S₀ p (node a)) (d : Normal' S₁ q (node b))
    (ha : a.concl (0::x) = none) (hb : b.concl (1::x) = none)
    (k₀ : ∀ z ∈ S₀, z ≠ 0::x → z ∈ S) (k₁ : ∀ z ∈ S₁, z ≠ 1::x → z ∈ S)
    (hx : 0::x ∈ S₀ → 1::x ∈ S₁ → x ∈ S) :
    Normal' S (.and x p q) (node (a.join b)) := by
  obtain ⟨b0, A, v, m0, e, l⟩ := s.dead h.and.1 (by simpa using ha) h.and_facts.1
  obtain ⟨b1, B, w, m1, f, r⟩ := d.dead h.and.2 (by simpa using hb) h.and_facts.2.1
  have c := (e.andL (t := q) (x := x)).trans (f.andR (t := wkb b0 (0::x) A v))
  have g := c.good h
  have gv := g.and.1.ofWkb
  have gw := g.and.2.ofWkb
  have lS : MPads S (node a) v := l.restrict gv fun z hz hv _ =>
    k₀ z hz (by rintro rfl; exact hv (MPads.not_root g.and.1))
  have rS : MPads S (node b) w := r.restrict gw fun z hz hv _ =>
    k₁ z hz (by rintro rfl; exact hv (MPads.not_root g.and.2))
  have fin : ∀ (bb : Bool), (bb = true → x ∈ S) →
      NT (.and x (wkb b0 (0::x) A v) (wkb b1 (1::x) B w)) (wkb bb x (.conj A B) (.mix v w)) →
      Normal' S (.and x p q) (node (a.join b)) := by
    intro bb kb n
    have u := c.trans (n g)
    have gm : FGood (FPT.mix v w) := (u.good h).ofWkb
    exact .pre u ((normal_mix' gm ⟨_, L'Eq.refl _, lS⟩ ⟨_, L'Eq.refl _, rS⟩).addWkb kb)
  cases b0 <;> cases b1
  · exact fin false (fun e => by cases e) (NT.single .o4)
  · exact fin false (fun e => by cases e) (NT.unm1R.trans (NT.single .o4))
  · exact fin false (fun e => by cases e) (NT.unm1L.trans (NT.single .o4))
  · exact fin true (fun _ => hx (m0 rfl) (m1 rfl)) (NT.unm2and.trans (NT.single .o4).mark)

/-! ## Unary rules -/

lemma mem_pull_of_not (hx : x ∉ S) : z ∈ pull S r x ↔ z ∉ Inputs r x ∧ z ∈ S := by
  simp only [pull, Set.mem_ofPred_eq]
  split_ifs with i
  · exact ⟨fun k => (hx k).elim, fun k => (k.1 i).elim⟩
  · exact ⟨fun k => ⟨i, k⟩, And.right⟩

lemma pull_sub (hx : x ∉ S) : pull S r x ⊆ S := fun _ k => ((mem_pull_of_not hx).mp k).2

lemma mem_pull_of_mem (hz : z ∈ pull S r x) (n : z ∉ Inputs r x) : z ∈ S := by
  simp only [pull, Set.mem_ofPred_eq, n, ite_false] at hz
  exact hz

lemma Normal'.mono (n : Normal' T t u) (c : T ⊆ S) : Normal' S t u := by
  obtain ⟨v, e, d⟩ := n
  exact ⟨v, e, d.mono c⟩

/-- An exposed input of a rule at `x ∉ S` carries no mark. -/
lemma plain_input {b : Bool} (hx : x ∉ S) (k : b = true → z ∈ pull S r x)
    (i : z ∈ Inputs r x) : b = false := by
  cases b
  · rfl
  · exact (((mem_pull_of_not hx).mp (k rfl)).1 i).elim

lemma normal_or0' (h : FGood (.un (.or₀ B) x p)) (s : Normal' (pull S (.or₀ B) x) p (node a))
    (hx : x ∉ S) : Normal' S (.un (.or₀ B) x p) (node (a.rebuild (.or₀ B) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨b0, A, v, m0, e, l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    obtain rfl := plain_input hx m0 (by simp [Inputs, URule.digits])
    have c := e.un (r := .or₀ B) (x := x)
    exact .pre (c.trans (L'Eq.fwd .o3c (c.good h)))
      (Normal'.addWkb (b := false) (fun e => by cases e)
        (⟨_, L'Eq.refl _, l.mono (pull_sub hx)⟩ : Normal' S v (node a)))
  next n => exact normal_un' h (s.mono (pull_sub hx)) (by simpa [Inputs, URule.digits])

lemma normal_or1' (h : FGood (.un (.or₁ A) x p)) (s : Normal' (pull S (.or₁ A) x) p (node a))
    (hx : x ∉ S) : Normal' S (.un (.or₁ A) x p) (node (a.rebuild (.or₁ A) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨b1, B, v, m1, e, l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    obtain rfl := plain_input hx m1 (by simp [Inputs, URule.digits])
    have c := e.un (r := .or₁ A) (x := x)
    exact .pre (c.trans (L'Eq.fwd .o3d (c.good h)))
      (Normal'.addWkb (b := false) (fun e => by cases e)
        (⟨_, L'Eq.refl _, l.mono (pull_sub hx)⟩ : Normal' S v (node a)))
  next n => exact normal_un' h (s.mono (pull_sub hx)) (by simpa [Inputs, URule.digits])

lemma pull_or_sub (hx : x ∉ S) (r' : URule) (k : ∀ z ∈ Inputs r' x, z ∈ Inputs r x) :
    pull S r x ⊆ pull S r' x := by
  intro z m
  obtain ⟨i, zs⟩ := (mem_pull_of_not hx).mp m
  exact (mem_pull_of_not hx).mpr ⟨fun j => i (k z j), zs⟩

lemma normal_or2' (h : FGood (.un .or₂ x p)) (s : Normal' (pull S .or₂ x) p (node a))
    (hx : x ∉ S) : Normal' S (.un .or₂ x p) (node (a.rebuild .or₂ x p.concl)) := by
  by_cases n : a.concl (0::x) = none
  · obtain ⟨b0, A, v, m0, e, l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    obtain rfl := plain_input hx m0 (by simp [Inputs, URule.digits])
    have c := e.un (r := .or₂) (x := x)
    have m := c.trans (L'Eq.fwd .o3a (c.good h))
    apply Normal'.pre m
    have u := normal_or1' (m.good h) (a := a)
      ⟨_, L'Eq.refl _, l.mono (pull_or_sub hx (.or₁ A) (by simp [Inputs, URule.digits]))⟩ hx
    simpa [Part.rebuild, n, e.structural.2, FPT.concl, addRoot, wkb] using u
  by_cases k : a.concl (1::x) = none
  · obtain ⟨b1, B, v, m1, e, l⟩ := s.dead h.un (by simpa using k)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    obtain rfl := plain_input hx m1 (by simp [Inputs, URule.digits])
    have c := e.un (r := .or₂) (x := x)
    have m := c.trans (L'Eq.fwd .o3b (c.good h))
    apply Normal'.pre m
    have u := normal_or0' (m.good h) (a := a)
      ⟨_, L'Eq.refl _, l.mono (pull_or_sub hx (.or₀ B) (by simp [Inputs, URule.digits]))⟩ hx
    simpa [Part.rebuild, n, k, e.structural.2, FPT.concl, addRoot, wkb] using u
  simpa [Part.rebuild, n, k] using
    normal_un' h (s.mono (pull_sub hx)) (by simp [Inputs, URule.digits, n, k])

lemma MPads.principals (d : MPads S p t) (g : p.Principals y) : t.Principals y := by
  induction d with
  | base => exact g
  | @cons b _ _ _ _ _ ih => cases b <;> exact ih

lemma pads_drop' {c : ℕ} (h : FGood v) (s : Sole v.concl x c) (d : MPads T (node a) v)
    (k : ∀ z ∈ T, v.concl z ≠ none → dropCopy x c z ∈ S) :
    MPads S (node (if a.concl (c::x) = none then a else a.rise x c)) (v.readdress (dropCopy x c)) := by
  have ha := d.good h
  have root (z) (m : (node a).concl z ≠ none) : v.concl z ≠ none := (d.sub h m).symm ▸ m
  have R := d.rename (dropCopy x c) h k
  split
  next e =>
    have n : ∀ z, (node a).concl z ≠ none → ¬x <:+ z := by
      intro z m u
      rw [s.only z (root z m) u, node_concl, e] at m
      contradiction
    have e : (node a).readdress (dropCopy x c) = node a := by
      have k : ∀ y, (node a).Principals y → ∀ d, dropCopy x c (d::y) = d :: dropCopy x c y :=
        fun y u => drop_children h s y (d.principals u)
      have r := readdress_congr (τ := id) ha.1 k (by intros; rfl) (fun z m => drop_out (n z m))
      exact r.trans (readdress_id' _)
    exact e ▸ R
  next e =>
    rw [node_rise ha ⟨by simpa using e, fun z m => s.only z (root z m)⟩]
    exact R

lemma normal_copy' {c d : ℕ} (bc : Copies d c) (h : FGood (.un .ctr x p))
    (s : Normal' (pull S .ctr x) p (node a)) (hx : x ∉ S) (e : a.concl (d::x) = none) :
    Normal' S (.un .ctr x p) (node (if a.concl (c::x) = none then a else a.rise x c)) := by
  have di : d::x ∈ Inputs .ctr x := by
    rcases bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Inputs, URule.digits]
  obtain ⟨b0, A, v, m0, f, l⟩ := s.dead h.un (by simpa using e) (URule.finput_ne_none h.1.2.1 di)
  obtain rfl := plain_input hx m0 di
  have m := f.un (r := .ctr) (x := x)
  have w := m.good h
  have so := (only_copy bc w).1
  refine ⟨_, m.trans (L'Eq.fwd (.o2 bc) w), pads_drop' w.un.wk so l ?_⟩
  intro z hz hv
  obtain ⟨i, zs⟩ := (mem_pull_of_not hx).mp hz
  have nx : ¬ x <:+ z := by
    intro u
    apply i
    rw [so.only z hv u]
    rcases bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Inputs, URule.digits]
  rw [drop_out nx]
  exact zs

lemma normal_ctr' (h : FGood (.un .ctr x p)) (s : Normal' (pull S .ctr x) p (node a))
    (hx : x ∉ S) : Normal' S (.un .ctr x p) (node (a.rebuild .ctr x p.concl)) := by
  by_cases n : a.concl (2::x) = none
  · simpa only [Part.rebuild, ite_eq_left n] using normal_copy' (.inl ⟨rfl, rfl⟩) h s hx n
  by_cases k : a.concl (3::x) = none
  · simpa [Part.rebuild, n, k] using normal_copy' (.inr ⟨rfl, rfl⟩) h s hx k
  simpa [Part.rebuild, n, k] using
    normal_un' h (s.mono (pull_sub hx)) (by simp [Inputs, URule.digits, n, k])

/-! ## Unary rules at a dead address -/

lemma un_roots_incomp (h : FGood (.un r x p)) (hz : p.concl z ≠ none) (hi : z ∉ Inputs r x) :
    ¬ x <:+ z ∧ ¬ z <:+ x := by
  have zx : z ≠ x := fun e => hz (e ▸ h.1.2.2)
  have hu : (FPT.un r x p).concl z ≠ none := wconcl_un_ne_none_of hz hi h.1.2.2
  have hx : (FPT.un r x p).concl x ≠ none := h.un_seq
  exact ⟨fun k => zx (h.2 x z hx hu k).symm, fun k => zx (h.2 z x hu hx k)⟩

/-- `dropCopy` fixes a tree whose roots are incomparable with `x`. -/
lemma readdress_drop_fix {c : ℕ} (hw : u.WF)
    (hinc : ∀ z, u.concl z ≠ none → ¬ x <:+ z ∧ ¬ z <:+ x) : u.readdress (dropCopy x c) = u := by
  have nc : ∀ w, u.Occurs w → ¬ x <:+ w := by
    intro w o k
    obtain ⟨y, hy, yw⟩ := FPT.exists_root hw o
    rcases List.suffix_or_suffix_of_suffix k yw with k' | k'
    · exact (hinc y hy).1 k'
    · exact (hinc y hy).2 k'
  have pr : ∀ y, u.Principals y → ∀ d, dropCopy x c (d::y) = d :: dropCopy x c y := by
    intro y hy d
    have oy := FPT.occurs_of_principals hy
    have n2 : ¬ x <:+ d :: y := by
      intro k
      rcases List.suffix_cons_iff.mp k with e | k
      · obtain ⟨r, hr, ry⟩ := FPT.exists_root hw oy
        exact (hinc r hr).2 (ry.trans (by rw [e]; exact List.suffix_cons d y))
      · exact nc y oy k
    rw [drop_out n2, drop_out (nc y oy)]
  have r := readdress_congr (τ := _root_.id) hw pr (fun _ _ _ => rfl)
    (fun z hz => drop_out (hinc z hz).1)
  exact r.trans (readdress_id' _)

lemma rebuild_dead (hd : ∀ z ∈ Inputs r x, a.concl z = none) (Γ : ASeq) :
    a.rebuild r x Γ = a := by
  cases r <;> simp_all [Part.rebuild, Inputs, URule.digits]

/-- At `x ∈ S` every input of the rule is dead. Plain dead inputs are removed by O3
or O2; marked ones merge below the rule by M2(b) backwards, which leaves a marked
weakening at `x`. -/
lemma normal_dead (h : FGood (.un r x p)) (s : Normal' (pull S r x) p (node a)) (hx : x ∈ S)
    (hd : ∀ z ∈ Inputs r x, a.concl z = none) : Normal' S (.un r x p) (node a) := by
  have restr : ∀ {v : FPT}, FGood v → MPads (pull S r x) (node a) v →
      (∀ z ∈ Inputs r x, v.concl z = none) → MPads S (node a) v := fun gv l k =>
    l.restrict gv fun z hz hv _ => mem_pull_of_mem hz (fun i => hv (k z i))
  have fin : ∀ {v t : FPT} {F : Formula} (bb : Bool), MPads S (node a) v →
      L'Eq (.un r x p) t → (FGood t → L'Eq t (wkb bb x F v)) →
      Normal' S (.un r x p) (node a) := by
    intro v t F bb lS c n
    have N : Normal' S v (node a) := ⟨_, L'Eq.refl _, lS⟩
    exact .pre (c.trans (n (c.good h))) (N.addWkb (fun _ => hx))
  have two : ∀ {d₀ d₁ : ℕ}, d₀::x ∈ Inputs r x → d₁::x ∈ Inputs r x → d₀ ≠ d₁ →
      (∀ z ∈ Inputs r x, z = d₀::x ∨ z = d₁::x) →
      ∃ b0 b1 A B v, (b0 = true → d₀::x ∈ pull S r x) ∧ (b1 = true → d₁::x ∈ pull S r x) ∧
        L'Eq p (wkb b0 (d₀::x) A (wkb b1 (d₁::x) B v)) ∧ MPads S (node a) v ∧
        (∀ z, v.concl z ≠ none → ¬ x <:+ z ∧ ¬ z <:+ x) := by
    intro d₀ d₁ i0 i1 nd all
    obtain ⟨b0, A, v0, m0, e0, l0⟩ := s.dead h.un (by simpa using hd _ i0)
      (URule.finput_ne_none h.1.2.1 i0)
    have g0 := e0.good h.un
    have p1 : v0.concl (d₁::x) ≠ none := by
      have k := URule.finput_ne_none h.1.2.1 i1
      rw [e0.structural.2] at k
      simpa [addRoot, show d₁::x ≠ d₀::x by simp [Ne.symm nd]] using k
    have N0 : Normal' (pull S r x) v0 (node a) := ⟨_, L'Eq.refl _, l0⟩
    obtain ⟨b1, B, v, m1, e1, l1⟩ := N0.dead g0.ofWkb (by simpa using hd _ i1) p1
    have E := e0.trans (e1.inWkb b0)
    have g := E.good h.un
    have z0 : v.concl (d₀::x) = none := by
      have k := MPads.not_root g
      simpa [addRoot, show d₀::x ≠ d₁::x by simp [nd]] using k
    have z1 : v.concl (d₁::x) = none := MPads.not_root g.ofWkb
    have gv := g.ofWkb.ofWkb
    refine ⟨b0, b1, A, B, v, m0, m1, E, restr gv l1 ?_, ?_⟩
    · intro z i
      rcases all z i with rfl | rfl
      · exact z0
      · exact z1
    · intro z hz
      have pz : p.concl z ≠ none := by
        rw [E.structural.2]
        have a0 : z ≠ d₀::x := by rintro rfl; exact hz z0
        have a1 : z ≠ d₁::x := by rintro rfl; exact hz z1
        simpa [addRoot, a0, a1] using hz
      refine un_roots_incomp h pz ?_
      intro i
      rcases all z i with rfl | rfl
      · exact hz z0
      · exact hz z1
  cases r with
  | or₀ B =>
    have i0 : 0::x ∈ Inputs (.or₀ B) x := by simp [Inputs, URule.digits]
    obtain ⟨b0, A, v, m0, e, l⟩ := s.dead h.un (by simpa using hd _ i0)
      (URule.finput_ne_none h.1.2.1 i0)
    have c := e.un (r := .or₀ B) (x := x)
    have g := c.good h
    have lS := restr g.un.ofWkb l (by simpa [Inputs, URule.digits] using MPads.not_root g.un)
    cases b0
    · exact fin false lS c (NT.single .o3c)
    · exact fin true lS c ((NT.unm2un (r := .or₀ B) (x := x) (p := .wk (0::x) A v)).trans
        (NT.single .o3c).mark)
  | or₁ A =>
    have i1 : 1::x ∈ Inputs (.or₁ A) x := by simp [Inputs, URule.digits]
    obtain ⟨b1, B, v, m1, e, l⟩ := s.dead h.un (by simpa using hd _ i1)
      (URule.finput_ne_none h.1.2.1 i1)
    have c := e.un (r := .or₁ A) (x := x)
    have g := c.good h
    have lS := restr g.un.ofWkb l (by simpa [Inputs, URule.digits] using MPads.not_root g.un)
    cases b1
    · exact fin false lS c (NT.single .o3d)
    · exact fin true lS c ((NT.unm2un (r := .or₁ A) (x := x) (p := .wk (1::x) B v)).trans
        (NT.single .o3d).mark)
  | or₂ =>
    obtain ⟨b0, b1, A, B, v, -, -, E, lS, -⟩ := two (d₀ := 0) (d₁ := 1)
      (by simp [Inputs, URule.digits]) (by simp [Inputs, URule.digits]) (by decide)
      (by simp [Inputs, URule.digits])
    have c := E.un (r := .or₂) (x := x)
    have n10 : (1::x : Addr) ≠ 0::x := by simp
    cases b0 <;> cases b1
    · exact fin false lS c ((NT.single .o3a).trans (NT.single .o3d))
    · exact fin true lS c ((NT.single .o3a).trans
        ((NT.unm2un (r := .or₁ A) (x := x) (p := .wk (1::x) B v)).trans (NT.single .o3d).mark))
    · exact fin true lS c (((NT.swap (b := false) (c := true) (F := B) (C := A) (v := v)
        n10).un).trans ((NT.single .o3b).trans
        ((NT.unm2un (r := .or₀ B) (x := x) (p := .wk (0::x) A v)).trans (NT.single .o3c).mark)))
    · exact fin true lS c (((NT.unwk (A := A) (p := .wk (1::x) B v) n10).mark.un).trans
        ((NT.unm2un (r := .or₂) (x := x) (p := .wk (0::x) A (.wk (1::x) B v))).trans
          ((NT.single .o3a).trans (NT.single .o3d)).mark))
  | ctr =>
    obtain ⟨b0, b1, A, B, v, -, -, E, lS, inc⟩ := two (d₀ := 2) (d₁ := 3)
      (by simp [Inputs, URule.digits]) (by simp [Inputs, URule.digits]) (by decide)
      (by simp [Inputs, URule.digits])
    have c := E.un (r := .ctr) (x := x)
    have gv : v.WF := (E.good h.un).ofWkb.ofWkb.1
    have fx : ∀ c' : ℕ, v.readdress (dropCopy x c') = v := fun c' =>
      readdress_drop_fix gv inc
    have dr : ∀ c' : ℕ, dropCopy x c' (c'::x) = x := fun c' => drop_append x c' []
    have n32 : (3::x : Addr) ≠ 2::x := by simp
    cases b0
    · have k : (wkb b1 (3::x) B v).readdress (dropCopy x 3) = wkb b1 x B v := by
        rw [wkb_readdress, dr, fx]
      refine fin (F := B) b1 lS c ?_
      rw [← k]
      exact NT.single (.o2 (.inl ⟨rfl, rfl⟩))
    cases b1
    · have k : (wkb true (2::x) A v).readdress (dropCopy x 2) = wkb true x A v := by
        rw [wkb_readdress, dr, fx]
      refine fin (F := A) true lS c ((NT.swap (b := false) (c := true) (F := B) (C := A) (v := v)
        n32).un.trans ?_)
      rw [← k]
      exact NT.single (.o2 (.inr ⟨rfl, rfl⟩))
    · have k : (FPT.wk (3::x) B v).readdress (dropCopy x 3) = .wk x B v := by
        change (wkb false (3::x) B v).readdress (dropCopy x 3) = wkb false x B v
        rw [wkb_readdress, dr, fx]
      refine fin (F := B) true lS c (((NT.unwk (A := A) (p := .wk (3::x) B v) n32).mark.un).trans
        ((NT.unm2un (r := .ctr) (x := x) (p := .wk (2::x) A (.wk (3::x) B v))).trans ?_))
      have o : NT (.un .ctr x (.wk (2::x) A (.wk (3::x) B v))) (.wk x B v) := by
        rw [← k]; exact NT.single (.o2 (.inl ⟨rfl, rfl⟩))
      exact o.mark

/-- Rebuilding a unary rule, without M3. -/
lemma normal_rebuild' (h : FGood (.un r x p)) (s : Normal' (pull S r x) p (node a))
    (hd : x ∈ S → ∀ z ∈ Inputs r x, a.concl z = none) :
    Normal' S (.un r x p) (node (a.rebuild r x p.concl)) := by
  by_cases hx : x ∈ S
  · rw [rebuild_dead (hd hx)]
    exact normal_dead h s hx (hd hx)
  cases r with
  | or₀ => exact normal_or0' h s hx
  | or₁ => exact normal_or1' h s hx
  | or₂ => exact normal_or2' h s hx
  | ctr => exact normal_ctr' h s hx

end PWS.LKStar.Weak.Full
