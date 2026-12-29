import ProofsWithoutSyntax.LKStarUnitSchema

/-! # Linear marked rules without the empty proof, with units

`FRule` of `LKStarG9Linear` with a marked truth axiom `†_x ⊤` beside the marked literal axiom.
Three rules are new: `exchT` and `exchTT` exchange a dead truth axiom with another dead axiom
beside a weakened ⊤, and `absorbT` removes one under Mix. All rules are sound for both policies
of contraction. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked.Free

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Marked
open PWS.LKStar.Units.Structural.Syn (starFree_readdress)
open PWS.LKStar.Graph

variable {ι κ : Type} {p q t u v w : MPT} {x y z a b c : Addr} {A B : Formula} {r : URule}
  {n m : ℕ}

/-- A marked axiom: the smallest dead derivation without `∗`. -/
def dax (x y : Addr) (n : ℕ) : MPT := .mark x (.ax x y n)

/-- A marked truth axiom. -/
def dt (x : Addr) : MPT := .mark x (.one x)

/-- Linear local rules without `∗`. -/
inductive FRule : MPT → MPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : MPT} {d c : ℕ} (b : Copies d c) :
      FRule (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x : Addr} {y : Addr} {A : Formula} {B : Formula} {p : MPT} :
      FRule (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x : Addr} {y : Addr} {A : Formula} {r : URule} {p : MPT} (b : y ∉ Inputs r x) :
      FRule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p : MPT} {q : MPT} :
      FRule (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p : MPT} {q : MPT} :
      FRule (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x : Addr} {y : Addr} {A : Formula} {p : MPT} {q : MPT} (b : y ≠ 0::x) :
      FRule (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x : Addr} {y : Addr} {B : Formula} {p : MPT} {q : MPT} (b : y ≠ 1::x) :
      FRule (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o4 {x : Addr} {A : Formula} {B : Formula} {p : MPT} {q : MPT} :
      FRule (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o3a {x : Addr} {A : Formula} {p : MPT} :
      FRule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : MPT} :
      FRule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A : Formula} {B : Formula} {p : MPT} :
      FRule (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A : Formula} {B : Formula} {p : MPT} :
      FRule (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : MPT} :
      FRule (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x : Addr} {y : Addr} {r : URule} {p : MPT} (n : y ≠ x) :
      FRule (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x : Addr} {y : Addr} {A : Formula} {p : MPT} (n : y ≠ x) :
      FRule (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p : MPT} {q : MPT} :
      FRule (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2mixL {y : Addr} {p : MPT} {q : MPT} (a : p.concl y ≠ none) :
      FRule (.mark y (.mix p q)) (.mix (.mark y p) q)
  | m2mixR {y : Addr} {p : MPT} {q : MPT} (a : q.concl y ≠ none) :
      FRule (.mark y (.mix p q)) (.mix p (.mark y q))
  | m2andL {x : Addr} {y : Addr} {p : MPT} {q : MPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      FRule (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x : Addr} {y : Addr} {p : MPT} {q : MPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      FRule (.mark y (.and x p q)) (.and x p (.mark y q))
  | m2comm {x : Addr} {y : Addr} {p : MPT} :
      FRule (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x : Addr} {p : MPT} :
      FRule (.mark x (.mark x p)) (.mark x p)
  | m3 {x : Addr} {A : Formula} {p : MPT} :
      FRule (.mark x (.wk x A p)) (.wk x A p)
  | m1R {x : Addr} {A : Formula} {p : MPT} {q : MPT} :
      FRule (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p : MPT} {q : MPT} :
      FRule (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | flip {x y : Addr} {n : ℕ} : FRule (.mark y (.ax x y n)) (dax x y n)
  | exch {a b x y : Addr} {m n : ℕ} :
      FRule (.wk a (.lit m false) (.wk b (.lit m true) (dax x y n)))
        (.wk x (.lit n false) (.wk y (.lit n true) (dax a b m)))
  | absorb {x y : Addr} {n : ℕ} {p : MPT} :
      FRule (.mix (dax x y n) p) (.wk x (.lit n false) (.wk y (.lit n true) p))
  | exchT {a x y : Addr} {n : ℕ} :
      FRule (.wk a .top (dax x y n)) (.wk x (.lit n false) (.wk y (.lit n true) (dt a)))
  | exchTT {a b : Addr} : FRule (.wk a .top (dt b)) (.wk b .top (dt a))
  | absorbT {x : Addr} {p : MPT} : FRule (.mix (dt x) p) (.wk x .top p)
  | m6R {x : Addr} {p q : MPT} :
      FRule (.and x (.mark (0::x) p) q) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m6L {x : Addr} {p q : MPT} :
      FRule (.and x p (.mark (1::x) q)) (.and x (.mark (0::x) p) (.mark (1::x) q))

/-! ## Soundness -/

lemma marked_slot {l : p.Wire → ι} {K : Set ι} {g : Graph ι} (v : Accept (.mark x p) l K)
    (s : At p l x A g) : ¬(keep K g).Active := by
  rintro ⟨u, m⟩
  obtain ⟨m, k⟩ := keep_token.mp m
  exact v.2 (.inr ((endsAt_of_some s.2).symm ▸ m)) k

theorem law_m6R : Law (.and x (.mark (0::x) p) q) (.and x (.mark (0::x) p) (.mark (1::x) q)) := by
  intro h
  obtain ⟨a, b, l, r, w⟩ := h.1
  refine ⟨⟨a, ⟨b, r⟩, l, r, w⟩, rfl, iso_step rfl (l := id) (j := id)
    Function.injective_id Function.injective_id rfl ?_⟩
  intro K
  constructor
  · intro v
    obtain ⟨_, _, e⟩ := slot_of a (id ∘ Sum.inl : p.Wire → p.Wire ⊕ q.Wire) l
    obtain ⟨_, _, d⟩ := slot_of b (id ∘ Sum.inr : q.Wire → p.Wire ⊕ q.Wire) r
    have k := ((valid_and h Function.injective_id e d).mp v.1).2.2
    have n := marked_slot (accept_and h Function.injective_id v).1 e
    refine ⟨v.1, ?_⟩
    rintro u (m | m | m)
    · exact v.2 (.inl m)
    · exact v.2 (.inr m)
    exact clear_slot d (fun i => n (k.mpr i)) m
  rintro ⟨v, s⟩
  refine ⟨v, ?_⟩
  rintro u (m | m)
  · exact s (.inl m)
  exact s (.inr (.inl m))

theorem law_m6L : Law (.and x p (.mark (1::x) q)) (.and x (.mark (0::x) p) (.mark (1::x) q)) := by
  intro h
  obtain ⟨a, b, l, r, w⟩ := h.1
  refine ⟨⟨⟨a, l⟩, b, l, r, w⟩, rfl, iso_step rfl (l := id) (j := id)
    Function.injective_id Function.injective_id rfl ?_⟩
  intro K
  constructor
  · intro v
    obtain ⟨_, _, e⟩ := slot_of a (id ∘ Sum.inl : p.Wire → p.Wire ⊕ q.Wire) l
    obtain ⟨_, _, d⟩ := slot_of b (id ∘ Sum.inr : q.Wire → p.Wire ⊕ q.Wire) r
    have k := ((valid_and h Function.injective_id e d).mp v.1).2.2
    have n := marked_slot (accept_and h Function.injective_id v).2 d
    refine ⟨v.1, ?_⟩
    rintro u ((m | m) | m)
    · exact v.2 (.inl m)
    · exact clear_slot e (fun i => n (k.mp i)) m
    exact v.2 (.inr m)
  rintro ⟨v, s⟩
  refine ⟨v, ?_⟩
  rintro u (m | m)
  · exact s (.inl (.inl m))
  exact s (.inr m)

/-- Every rule is a marked law: same conclusion and isomorphic combinatorial proofs. -/
theorem FRule.law (s : FRule p q) : Law p q := by
  have single {p q : MPT} (m : Rule p q) : Law p q := m.law
  cases s with
  | o2 b => exact single (.o2 b)
  | ww => exact single (.ww)
  | wun b => exact single (.wun b)
  | wmixL => exact single (.wmixL)
  | wmixR => exact single (.wmixR)
  | wandL b => exact single (.wandL b)
  | wandR b => exact single (.wandR b)
  | o4 => exact single (.o4)
  | o3a => exact single (.o3a)
  | o3b => exact single (.o3b)
  | o3c => exact single (.o3c)
  | o3d => exact single (.o3d)
  | m2un => exact single (.m2un)
  | m2side n => exact single (.m2side n)
  | m2wk n => exact single (.m2wk n)
  | m2and => exact single (.m2and)
  | m2mixL a => exact single (.m2mixL a)
  | m2mixR a => exact single (.m2mixR a)
  | m2andL a n => exact single (.m2andL a n)
  | m2andR a n => exact single (.m2andR a n)
  | m2comm => exact single (.m2comm)
  | m2idem => exact single (.m2idem)
  | m3 => exact single (.m3)
  | m1R => exact single (.m1R)
  | m1L => exact single (.m1L)
  | m6R => exact law_m6R
  | m6L => exact law_m6L
  | @flip x y n =>
    intro h
    have d : MGood (dax x y n) := ⟨⟨h.1.1, by simp [MPT.concl, axOp]⟩, h.2⟩
    exact ⟨d.1, rfl, (single (.m4 (.inr rfl)) h).2.2.trans (single (.m4 (.inl rfl)) d).2.2.symm⟩
  | @exch a b x y m n =>
    intro h
    have e₁ : Travel (.wk a (.lit m false) (.wk b (.lit m true) (dax x y n)))
        (.wk a (.lit m false) (.wk b (.lit m true) (axPad x y n))) :=
      ((Travel.single (.m4 (.inl rfl))).wk).wk
    have e₂ : Travel (.wk a (.lit m false) (.wk b (.lit m true) (axPad x y n)))
        (.wk x (.lit n false) (.wk y (.lit n true) (axPad a b m))) :=
      ((Travel.single .ww).wk.trans ((Travel.single .ww).wk.wk)).trans
        ((Travel.single .ww).trans (Travel.single .ww).wk)
    have g := (e₁.trans e₂ h).good h
    have hab : a ≠ b := by
      intro e; subst e; exact h.1.2 |> fun k => by simp [MPT.concl, addRoot] at k
    have d : MGood (.wk x (.lit n false) (.wk y (.lit n true) (dax a b m))) := by
      have c : (dax a b m).concl = (axPad a b m).concl := rfl
      exact (plug_good (.wk x (.lit n false) (.wk y (.lit n true) .hole)) c
        (iff_of_true ⟨hab, by simp [MPT.concl, axOp]⟩ g.wk.wk.1)).mpr g
    have e₃ : Travel (.wk x (.lit n false) (.wk y (.lit n true) (dax a b m)))
        (.wk x (.lit n false) (.wk y (.lit n true) (axPad a b m))) :=
      ((Travel.single (.m4 (.inl rfl))).wk).wk
    have e := (e₁.trans e₂ h).trans (e₃ d).symm
    exact ⟨d.1, e.structural.2.symm, e.sound h⟩
  | @exchT a x y n =>
    intro h
    have e₁ : Travel (.wk a .top (dax x y n)) (.wk a .top (axPad x y n)) :=
      (Travel.single (.m4 (.inl rfl))).wk
    have e₂ : Travel (.wk a .top (axPad x y n))
        (.wk x (.lit n false) (.wk y (.lit n true) (.wk a .top .star))) :=
      (Travel.single .ww).trans (Travel.single .ww).wk
    have g := (e₁.trans e₂ h).good h
    have d : MGood (.wk x (.lit n false) (.wk y (.lit n true) (dt a))) := by
      have c : (dt a).concl = (MPT.wk a .top .star).concl := rfl
      exact (plug_good (.wk x (.lit n false) (.wk y (.lit n true) .hole)) c
        (iff_of_true ⟨trivial, by simp [MPT.concl, oneOp]⟩ g.wk.wk.1)).mpr g
    have e₃ : Travel (.wk x (.lit n false) (.wk y (.lit n true) (dt a)))
        (.wk x (.lit n false) (.wk y (.lit n true) (.wk a .top .star))) :=
      ((Travel.single .mTruth).wk).wk
    have e := (e₁.trans e₂ h).trans (e₃ d).symm
    exact ⟨d.1, e.structural.2.symm, e.sound h⟩
  | @exchTT a b =>
    intro h
    have e₁ : Travel (.wk a .top (dt b)) (.wk b .top (.wk a .top .star)) :=
      ((Travel.single .mTruth).wk).trans (Travel.single .ww)
    have g := (e₁ h).good h
    have d : MGood (.wk b .top (dt a)) := by
      have c : (dt a).concl = (MPT.wk a .top .star).concl := rfl
      exact (plug_good (.wk b .top .hole) c
        (iff_of_true ⟨trivial, by simp [MPT.concl, oneOp]⟩ g.wk.1)).mpr g
    have e₃ : Travel (.wk b .top (dt a)) (.wk b .top (.wk a .top .star)) :=
      (Travel.single .mTruth).wk
    have e := (e₁ h).trans (e₃ d).symm
    exact ⟨d.1, e.structural.2.symm, e.sound h⟩
  | @absorbT x p =>
    intro h
    have e : Travel (.mix (dt x) p) (.wk x .top p) :=
      (((Travel.single .mTruth).ctx (.mixL .hole p)).trans
        (Travel.single .wmixL)).trans (Travel.single .m5L).wk
    have k := e h
    exact ⟨(k.good h).1, k.structural.2.symm, k.sound h⟩
  | @absorb x y n p =>
    intro h
    have e : Travel (.mix (dax x y n) p) (.wk x (.lit n false) (.wk y (.lit n true) p)) :=
      (((Travel.single (.m4 (.inl rfl))).ctx (.mixL .hole p)).trans
        (Travel.single .wmixL)).trans
        (((Travel.single .wmixL).trans (Travel.single .m5L).wk).wk)
    have k := e h
    exact ⟨(k.good h).1, k.structural.2.symm, k.sound h⟩

/-! ## The relation without `∗` -/

/-- One rule or rotation in an arbitrary marked context. -/
inductive FStep : MPT → MPT → Prop where
  | rule {p q : MPT} : FRule p q → MGood p → FStep p q
  | perm {p q : MPT} : Rotation p q → FStep p q
  | ctx {p q : MPT} (C : Context) : FStep p q → FStep (C.plug p) (C.plug q)

lemma FStep.structural (s : FStep p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction s with
  | rule m h => exact ⟨iff_of_true h.1 (m.law h).1, (m.law h).2.1.symm⟩
  | perm h => exact ⟨iff_of_true h.sound.1.1 h.good.1, h.sound.2.2.concl.symm⟩
  | ctx C _ ih => exact ⟨plug_wf C ih.2 ih.1, plug_concl C ih.2⟩

/-- Contextual soundness, for every filling and every marked context. -/
theorem FStep.law (s : FStep p q) : Law p q := by
  induction s with
  | rule m _ => exact m.law
  | perm m => exact law_rot m
  | ctx C _ ih => exact ih.context C

@[simp] lemma starFree_marks (l : List Addr) (t : MPT) : (marks l t).StarFree ↔ t.StarFree := by
  induction l <;> simp_all [marks, MPT.StarFree]

lemma embed_starFree (w : WPT) : (embed w).StarFree := by
  induction w <;> simp_all [embed, MPT.StarFree]

lemma FRule.starFree (s : FRule p q) : p.StarFree ↔ q.StarFree := by
  cases s <;> simp [MPT.StarFree, dax, dt]

lemma _root_.PWS.LKStar.Units.Structural.Weak.Marked.Rotation.starFree (s : Rotation p q) : p.StarFree ↔ q.StarFree := by
  cases s <;> simp [MPT.StarFree] <;> tauto

/-- No step introduces or removes `∗`. -/
lemma FStep.starFree (s : FStep p q) : p.StarFree ↔ q.StarFree := by
  induction s with
  | rule m _ => exact m.starFree
  | perm m => exact m.starFree
  | ctx C _ ih => induction C <;> simp_all [Context.plug, MPT.StarFree]

/-- The equivalence generated without `∗`. -/
def FEq : MPT → MPT → Prop := Relation.EqvGen FStep

namespace FEq

lemma one (s : FStep p q) : FEq p q := .rel _ _ s
lemma refl (p : MPT) : FEq p p := Relation.EqvGen.refl _
lemma symm (e : FEq p q) : FEq q p := Relation.EqvGen.symm _ _ e
lemma trans (e : FEq p q) (d : FEq q t) : FEq p t := Relation.EqvGen.trans _ _ _ e d
lemma single (m : FRule p q) (h : MGood p) : FEq p q := one (.rule m h)
lemma rot (m : Rotation p q) : FEq p q := one (.perm m)

lemma ctx (C : Context) (e : FEq p q) : FEq (C.plug p) (C.plug q) := by
  induction e with
  | rel _ _ s => exact one (.ctx C s)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma wk (e : FEq p q) : FEq (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : FEq p q) : FEq (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : FEq p q) : FEq (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : FEq p q) : FEq (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : FEq p q) : FEq (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : FEq p q) : FEq (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : FEq p q) : FEq (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)

lemma structural (e : FEq p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | rel _ _ s => exact s.structural
  | refl => exact ⟨Iff.rfl, rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm, i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1, i.2.trans j.2⟩

lemma good (e : FEq p q) (h : MGood p) : MGood q :=
  ⟨e.structural.1.mp h.1, by rw [← e.structural.2]; exact h.2⟩

lemma starFree (e : FEq p q) : p.StarFree ↔ q.StarFree := by
  induction e with
  | rel _ _ s => exact s.starFree
  | refl => exact Iff.rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem sound (e : FEq p q) (h : MGood p) : Iso p q := by
  induction e with
  | rel _ _ s => exact (s.law h).2.2
  | refl => exact Iso.refl _
  | symm _ _ e i => exact (i ((FEq.symm e).good h)).symm
  | trans _ _ _ e _ i j => exact (i h).trans (j (good e h))

end FEq

end PWS.LKStar.Units.Structural.Weak.Marked.Free
