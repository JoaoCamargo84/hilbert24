import ProofsWithoutSyntax.LKStarFBin

/-! # Checks for G5e

* `idt_eta`: an identity on any formula reaches its η-expansion `etaW` (G5_FULL §1)
  by one layer of E per edge, so `ident_laxEq` identifies the direct drawing
  `idPos`/`idNeg` with the lax drawing of the η-expansion.
* `Tests.marked_identity`: M4 on a compound identity, for both ports, as single
  steps from good sources.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

/-- The η-expansion of an identity, as an LK*W proof (G5_FULL §1). -/
def etaW (p q : Addr) : Formula → WPT
  | .lit a false => .ax p q a
  | .lit a true => .ax q p a
  | .conj A B => .un .or₂ q (.and p (etaW (0::p) (0::q) A) (etaW (1::p) (1::q) B))
  | .disj A B => .un .or₂ p (.and q (etaW (0::p) (0::q) A) (etaW (1::p) (1::q) B))

/-- An identity reaches its η-expansion by normalization edges. -/
theorem idt_eta : ∀ (A : Formula) {p q : Addr}, FGood (idt p q A) →
    NWalk (idt p q A) (ofW (etaW p q A))
  | .lit a false, p, q, _ => NWalk.refl _
  | .lit a true, p, q, _ => NWalk.refl _
  | .conj A B, p, q, h => by
    have E : NWalk (.ident p q (.conj A B))
        (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) :=
      NWalk.plaw .eConj plaw_eConj h trivial ⟨idt_ordinary _ _ _, idt_ordinary _ _ _⟩
        (by simp [fMixes, idt_mixes])
    have g := E.good h
    have K₁ := ((idt_eta A g.un.and.1).andL (x := p) (idt_ordinary (1::p) (1::q) B)).un
      (r := .or₂) (x := q)
    have K₂ := ((idt_eta B (K₁.good g).un.and.2).andR (x := p)
      (ofW_ordinary (etaW (0::p) (0::q) A))).un (r := .or₂) (x := q)
    exact E.trans (K₁.trans K₂)
  | .disj A B, p, q, h => by
    have E : NWalk (.ident p q (.disj A B))
        (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) :=
      NWalk.plaw .eDisj plaw_eDisj h trivial ⟨idt_ordinary _ _ _, idt_ordinary _ _ _⟩
        (by simp [fMixes, idt_mixes])
    have g := E.good h
    have K₁ := ((idt_eta A g.un.and.1).andL (x := q) (idt_ordinary (1::p) (1::q) B)).un
      (r := .or₂) (x := p)
    have K₂ := ((idt_eta B (K₁.good g).un.and.2).andR (x := q)
      (ofW_ordinary (etaW (0::p) (0::q) A))).un (r := .or₂) (x := p)
    exact E.trans (K₁.trans K₂)

/-- The direct drawing of a compound identity is the lax drawing of its
η-expansion, up to a bijection of wires. -/
theorem ident_laxEq {p q : Addr} {A : Formula} (h : FGood (.ident p q A)) :
    LaxEq (.ident p q A) (ofW (etaW p q A)) := by
  have c : Compound A := h.1.1
  cases A with
  | lit => exact c.elim
  | conj A B => exact (idt_eta (.conj A B) h).inv.2.2
  | disj A B => exact (idt_eta (.disj A B) h).inv.2.2

lemma incomp_axOp {α : Type} {p q : Addr} (I : Indep p q) (u v : α) : Incomp (axOp p q u v) := by
  intro y z a b s
  simp only [axOp, ne_eq] at a b
  split_ifs at a b with h1 h2 h3 h4 <;> subst_vars <;> first
    | rfl | exact absurd s I.1 | exact absurd s I.2 | exact absurd rfl a | exact absurd rfl b

namespace Tests

/-- `a ∧ ¬b` at `[0]` and `¬a ∨ b` at `[1]`. -/
def F : Formula := .conj (.lit 0 false) (.lit 1 true)

lemma indep01 : Indep ([0] : Addr) [1] := ⟨by decide, by decide⟩

lemma good_ident : FGood (.ident [0] [1] F) :=
  ⟨⟨trivial, by simp⟩, incomp_axOp indep01 _ _⟩

/-- M4 on a marked compound identity, at either port, is a single step. -/
theorem marked_identity {z : Addr} (b : z = [0] ∨ z = [1]) :
    MarkedEq (.mark z (.ident [0] [1] F)) (idPad [0] [1] F) := by
  refine MarkedEq.one (.localRule (.m4id b) ⟨⟨good_ident.1, ?_⟩, good_ident.2⟩)
  rcases b with rfl | rfl <;> simp [FPT.concl, axOp]

/-- Both ports kill every wire: the hub of the marked identity is that of two
weakenings over the empty proof. -/
theorem marked_identity_iso {z : Addr} (b : z = [0] ∨ z = [1]) :
    Iso (.mark z (.ident [0] [1] F)) (idPad [0] [1] F) := by
  refine (marked_identity b).sound ⟨⟨good_ident.1, ?_⟩, good_ident.2⟩
  rcases b with rfl | rfl <;> simp [FPT.concl, axOp]

/-- The identity on `F` normalizes to its η-expansion. -/
theorem ident_F : LaxEq (.ident [0] [1] F) (ofW (etaW [0] [1] F)) := ident_laxEq good_ident

end Tests

end PWS.LKStar.Weak.Full
