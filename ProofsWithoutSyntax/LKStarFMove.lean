import ProofsWithoutSyntax.LKStarFDE

/-! # Marked moves for full unit-free LK (G5e, milestone C)

`Rule` lists finite root patterns with arbitrary well-typed full proof holes:
O1–O4, M1–M5 as in G5d with O2 and M2(b) on contraction of any formula, M4 on
compound identities, the two shapes of E and the binary instance of D.
`Step` adds the 24 rotation families and closure under all marked contexts.
`MFStep` adds the two G5-MF equations. Every step is sound in every context
(`Step.law`, `MFStep.sound`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

inductive Rule : FPT → FPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : FPT} {d c : ℕ} (b : Copies d c) :
      Rule (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x : Addr} {y : Addr} {A : Formula} {B : Formula} {p : FPT} :
      Rule (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x : Addr} {y : Addr} {A : Formula} {r : URule} {p : FPT} (b : y ∉ Inputs r x) :
      Rule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      Rule (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      Rule (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x : Addr} {y : Addr} {A : Formula} {p : FPT} {q : FPT} (b : y ≠ 0::x) :
      Rule (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x : Addr} {y : Addr} {B : Formula} {p : FPT} {q : FPT} (b : y ≠ 1::x) :
      Rule (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o4 {x : Addr} {A : Formula} {B : Formula} {p : FPT} {q : FPT} :
      Rule (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o3a {x : Addr} {A : Formula} {p : FPT} :
      Rule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : FPT} :
      Rule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A : Formula} {B : Formula} {p : FPT} :
      Rule (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A : Formula} {B : Formula} {p : FPT} :
      Rule (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : FPT} :
      Rule (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x : Addr} {y : Addr} {r : URule} {p : FPT} (n : y ≠ x) :
      Rule (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x : Addr} {y : Addr} {A : Formula} {p : FPT} (n : y ≠ x) :
      Rule (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p : FPT} {q : FPT} :
      Rule (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2mixL {y : Addr} {p : FPT} {q : FPT} (a : p.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix (.mark y p) q)
  | m2mixR {y : Addr} {p : FPT} {q : FPT} (a : q.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix p (.mark y q))
  | m2andL {x : Addr} {y : Addr} {p : FPT} {q : FPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      Rule (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x : Addr} {y : Addr} {p : FPT} {q : FPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      Rule (.mark y (.and x p q)) (.and x p (.mark y q))
  | m2comm {x : Addr} {y : Addr} {p : FPT} :
      Rule (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x : Addr} {p : FPT} :
      Rule (.mark x (.mark x p)) (.mark x p)
  | m3 {x : Addr} {A : Formula} {p : FPT} :
      Rule (.mark x (.wk x A p)) (.wk x A p)
  | m5L {p : FPT} :
      Rule (.mix .star p) p
  | m5R {p : FPT} :
      Rule (.mix p .star) p
  | m1R {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      Rule (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p : FPT} {q : FPT} :
      Rule (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | m4 {x : Addr} {y : Addr} {z : Addr} {n : ℕ} (b : z = x ∨ z = y) :
      Rule (.mark z (.ax x y n)) (axPad x y n)
  | m4id {x : Addr} {y : Addr} {z : Addr} {A : Formula} (b : z = x ∨ z = y) :
      Rule (.mark z (.ident x y A)) (idPad x y A)
  | eConj {p q : Addr} {A B : Formula} :
      Rule (.ident p q (.conj A B))
        (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | eDisj {p q : Addr} {A B : Formula} :
      Rule (.ident p q (.disj A B))
        (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | d {x : Addr} {ρ : FPT} :
      Rule (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))
        (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))))

theorem Rule.law (a : Rule p q) : Law p q := by
  cases a with
  | o2 b => exact law_o2 b
  | ww => exact law_ww
  | wun b => exact law_wun b
  | wmixL => exact law_wmixL
  | wmixR => exact law_wmixR
  | wandL b => exact law_wandL b
  | wandR b => exact law_wandR b
  | o4 => exact law_o4
  | o3a => exact law_o3a
  | o3b => exact law_o3b
  | o3c => exact law_o3c
  | o3d => exact law_o3d
  | m2un => exact law_m2un
  | m2side n => exact law_m2side n
  | m2wk n => exact law_m2wk n
  | m2and => exact law_m2and
  | m2mixL a => exact law_m2mixL a
  | m2mixR a => exact law_m2mixR a
  | m2andL a n => exact law_m2andL a n
  | m2andR a n => exact law_m2andR a n
  | m2comm => exact law_m2comm
  | m2idem => exact law_m2idem
  | m3 => exact law_m3
  | m5L => exact law_m5L
  | m5R => exact law_m5R
  | m1R => exact law_m1R
  | m1L => exact law_m1L
  | m4 b => exact law_m4 b
  | m4id b => exact law_m4id b
  | eConj => exact law_eConj
  | eDisj => exact law_eDisj
  | d => exact law_d

/-- Rules, rotations and closure under marked contexts. -/
inductive Step : FPT → FPT → Prop where
  | localRule {p q : FPT} : Rule p q → FGood p → Step p q
  | perm {p q : FPT} : Rotation p q → Step p q
  | ctx {p q : FPT} (C : Context) : Step p q → Step (C.plug p) (C.plug q)

lemma Step.structural (a : Step p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction a with
  | localRule m h => exact ⟨iff_of_true h.1 (m.law h).1,(m.law h).2.1.symm⟩
  | perm h => exact ⟨iff_of_true h.sound.1.1 h.good.1,h.sound.2.2.concl.symm⟩
  | ctx C _ ih => exact ⟨plug_wf C ih.2 ih.1,plug_concl C ih.2⟩

/-- **Proposition S_F.** Every step is sound, in arbitrary marked contexts. -/
theorem Step.law (a : Step p q) : Law p q := by
  induction a with
  | localRule m _ => exact m.law
  | perm m => exact law_rot m
  | ctx C _ ih => exact ih.context C

/-- Marked equivalence of full proofs: the equivalence closure of `Step`. -/
def MarkedEq : FPT → FPT → Prop := Relation.EqvGen Step

namespace MarkedEq

lemma one (a : Step p q) : MarkedEq p q := .rel _ _ a
lemma refl (p : FPT) : MarkedEq p p := Relation.EqvGen.refl _
lemma symm (a : MarkedEq p q) : MarkedEq q p := Relation.EqvGen.symm _ _ a
lemma trans (a : MarkedEq p q) (d : MarkedEq q t) : MarkedEq p t :=
  Relation.EqvGen.trans _ _ _ a d

lemma ctx (C : Context) (a : MarkedEq p q) : MarkedEq (C.plug p) (C.plug q) := by
  induction a with
  | rel _ _ m => exact one (.ctx C m)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma structural (a : MarkedEq p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction a with
  | rel _ _ m => exact m.structural
  | refl => exact ⟨Iff.rfl,rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm,i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩

lemma good (a : MarkedEq p q) (h : FGood p) : FGood q :=
  ⟨a.structural.1.mp h.1,by rw [← a.structural.2]; exact h.2⟩

theorem sound (a : MarkedEq p q) (h : FGood p) : Iso p q := by
  induction a with
  | rel _ _ m => exact (m.law h).2.2
  | refl => exact Iso.refl _
  | symm _ _ e i => exact (i ((MarkedEq.symm e).good h)).symm
  | trans _ _ _ e _ i j => exact (i h).trans (j (good e h))

end MarkedEq

end PWS.LKStar.Weak.Full
