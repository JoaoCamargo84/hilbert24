import ProofsWithoutSyntax.LKStarMMark

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-! Single root patterns O1–O4 and M1–M5. The two binary side conditions
only specify which premise contains the marked occurrence. -/

inductive Rule : MPT → MPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : MPT} {d c : ℕ} (b : Copies d c) :
      Rule (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x : Addr} {y : Addr} {A : Formula} {B : Formula} {p : MPT} :
      Rule (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x : Addr} {y : Addr} {A : Formula} {r : URule} {p : MPT} (b : y ∉ Inputs r x) :
      Rule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p : MPT} {q : MPT} :
      Rule (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p : MPT} {q : MPT} :
      Rule (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x : Addr} {y : Addr} {A : Formula} {p : MPT} {q : MPT} (b : y ≠ 0::x) :
      Rule (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x : Addr} {y : Addr} {B : Formula} {p : MPT} {q : MPT} (b : y ≠ 1::x) :
      Rule (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o4 {x : Addr} {A : Formula} {B : Formula} {p : MPT} {q : MPT} :
      Rule (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o3a {x : Addr} {A : Formula} {p : MPT} :
      Rule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : MPT} :
      Rule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A : Formula} {B : Formula} {p : MPT} :
      Rule (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A : Formula} {B : Formula} {p : MPT} :
      Rule (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : MPT} :
      Rule (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x : Addr} {y : Addr} {r : URule} {p : MPT} (n : y ≠ x) :
      Rule (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x : Addr} {y : Addr} {A : Formula} {p : MPT} (n : y ≠ x) :
      Rule (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p : MPT} {q : MPT} :
      Rule (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2mixL {y : Addr} {p : MPT} {q : MPT} (a : p.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix (.mark y p) q)
  | m2mixR {y : Addr} {p : MPT} {q : MPT} (a : q.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix p (.mark y q))
  | m2andL {x : Addr} {y : Addr} {p : MPT} {q : MPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      Rule (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x : Addr} {y : Addr} {p : MPT} {q : MPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      Rule (.mark y (.and x p q)) (.and x p (.mark y q))
  | m2comm {x : Addr} {y : Addr} {p : MPT} :
      Rule (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x : Addr} {p : MPT} :
      Rule (.mark x (.mark x p)) (.mark x p)
  | m3 {x : Addr} {A : Formula} {p : MPT} :
      Rule (.mark x (.wk x A p)) (.wk x A p)
  | m5L {p : MPT} :
      Rule (.mix .star p) p
  | m5R {p : MPT} :
      Rule (.mix p .star) p
  | m1R {x : Addr} {A : Formula} {p : MPT} {q : MPT} :
      Rule (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p : MPT} {q : MPT} :
      Rule (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | m4 {x : Addr} {y : Addr} {z : Addr} {n : ℕ} (b : z = x ∨ z = y) :
      Rule (.mark z (.ax x y n)) (axPad x y n)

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

/-- With the flag off we have precisely the moves used in Lemma R.
With it on we also admit all the rotation families. -/
inductive Step : Bool → MPT → MPT → Prop where
  | localRule {b : Bool} {p q : MPT} : Rule p q → MGood p → Step b p q
  | perm {p q : MPT} : Rotation p q → Step true p q
  | ctx {b : Bool} {p q : MPT} (C : Context) : Step b p q → Step b (C.plug p) (C.plug q)

variable {b : Bool}

lemma Step.structural (a : Step b p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction a with
  | localRule m h => exact ⟨iff_of_true h.1 (m.law h).1,(m.law h).2.1.symm⟩
  | perm h => exact ⟨iff_of_true h.sound.1.1 h.good.1,h.sound.2.2.concl.symm⟩
  | ctx C _ ih => exact ⟨plug_wf C ih.2 ih.1,plug_concl C ih.2⟩

/-- Proposition S. The result includes arbitrary marked contexts. -/
theorem propositionS (a : Step b p q) : Law p q := by
  induction a with
  | localRule m _ => exact m.law
  | perm m => exact law_rot m
  | ctx C _ ih => exact ih.context C

def Steps (b : Bool) : MPT → MPT → Prop := Relation.EqvGen (Step b)
abbrev LocalEq := Steps false
abbrev MarkedEq := Steps true

namespace Steps

lemma one (a : Step b p q) : Steps b p q := .rel _ _ a
lemma refl (p : MPT) : Steps b p p := Relation.EqvGen.refl _
lemma symm (a : Steps b p q) : Steps b q p := Relation.EqvGen.symm _ _ a
lemma trans (a : Steps b p q) (d : Steps b q t) : Steps b p t := Relation.EqvGen.trans _ _ _ a d

lemma ctx (C : Context) (a : Steps b p q) : Steps b (C.plug p) (C.plug q) := by
  induction a with
  | rel _ _ m => exact one (.ctx C m)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma structural (a : Steps b p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction a with
  | rel _ _ m => exact m.structural
  | refl => exact ⟨Iff.rfl,rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm,i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩

lemma good (a : Steps b p q) (h : MGood p) : MGood q :=
  ⟨a.structural.1.mp h.1,by rw [← a.structural.2]; exact h.2⟩

theorem sound (a : Steps b p q) (h : MGood p) : Iso p q := by
  induction a with
  | rel _ _ m => exact (propositionS m h).2.2
  | refl => exact Iso.refl _
  | symm _ _ e i => exact (i ((Steps.symm e).good h)).symm
  | trans _ _ _ e _ i j => exact (i h).trans (j (good e h))

lemma promote (a : Steps false p q) : Steps true p q := by
  have lift {b : Bool} {t u : MPT} (a : Step b t u) : Step true t u := by
    induction a with
    | localRule m h => exact .localRule m h
    | perm m => exact .perm m
    | ctx C _ i => exact .ctx C i
  induction a with
  | rel _ _ m => exact one (lift m)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end Steps

/-- A local derivation applicable to every well-formed instance of its source. -/
def Travel (p q : MPT) : Prop := MGood p → LocalEq p q

lemma Travel.single (m : Rule p q) : Travel p q := fun h => Steps.one (.localRule m h)
lemma Travel.trans (a : Travel p q) (d : Travel q t) : Travel p t :=
  fun h => (a h).trans (d ((a h).good h))
lemma Travel.ctx (C : Context) (a : Travel p q) : Travel (C.plug p) (C.plug q) :=
  fun h => (a (Context.good h)).ctx C
lemma Travel.wk (a : Travel p q) : Travel (.wk x A p) (.wk x A q) := a.ctx (.wk x A .hole)
lemma Travel.andL (a : Travel p q) : Travel (.and x p t) (.and x q t) := a.ctx (.andL x .hole t)
lemma Travel.andR (a : Travel p q) : Travel (.and x t p) (.and x t q) := a.ctx (.andR x t .hole)

/-! O5 is derived, including both orientations of the axiom. -/

theorem derive_m4at (b : Bool) (n : ℕ) : Travel (.mark x (axAt x y n b))
    (.wk x (lit n b) (.wk y (lit n (!b)) .star)) := by
  cases b
  · exact Travel.single (.m4 (.inl rfl))
  exact (Travel.single (.m4 (.inr rfl))).trans (Travel.single .ww)

theorem derive_o5R (b : Bool) (n : ℕ) :
    Travel (.and x (.wk (0::x) A p) (axAt (1::x) y n b))
      (.wk x (.conj A (lit n b)) (.wk y (lit n (!b)) p)) := by
  apply (Travel.single .m1R).trans
  apply ((derive_m4at b n).andR).trans
  apply (Travel.single .o4).trans
  apply (Travel.single .wmixR).wk.trans
  exact (Travel.single .m5R).wk.wk

theorem derive_o5L (b : Bool) (n : ℕ) :
    Travel (.and x (axAt (0::x) y n b) (.wk (1::x) B q))
      (.wk x (.conj (lit n b) B) (.wk y (lit n (!b)) q)) := by
  apply (Travel.single .m1L).trans
  apply ((derive_m4at b n).andL).trans
  apply (Travel.single .o4).trans
  apply (Travel.single .wmixL).wk.trans
  exact (Travel.single .m5L).wk.wk
