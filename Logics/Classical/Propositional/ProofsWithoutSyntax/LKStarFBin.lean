import ProofsWithoutSyntax.LKStarFCanon

/-! # Only binary disjunction (G5e, milestone D)

`bin` expands the default rules: `∨₀[B]_x ρ ↦ ∨_x(W[B]_{1::x} ρ)` and
`∨₁[A]_x ρ ↦ ∨_x(W[A]_{0::x} ρ)`. It fixes proofs with only binary disjunction
and preserves the conclusion, marks, the Mix count and the marked semantics.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {ι : Type} {Γ : ASeq} {p q t u v a b P Q T : FPT} {x y z : Addr} {A B D E : Formula}
  {r s : URule}

/-- The binary rule underlying a unary rule. -/
def core : URule → URule
  | .or₀ _ | .or₁ _ => .or₂
  | .or₂ => .or₂
  | .ctr => .ctr

/-- The weakening supplying the missing input of a default rule. -/
def pad : URule → Addr → FPT → FPT
  | .or₀ B, x, t => .wk (1::x) B t
  | .or₁ A, x, t => .wk (0::x) A t
  | .or₂, _, t => t
  | .ctr, _, t => t

def binU (r : URule) (x : Addr) (t : FPT) : FPT := .un (core r) x (pad r x t)

/-- No default disjunction rule anywhere. -/
def FPT.Binary : FPT → Prop
  | .un r _ t => core r = r ∧ t.Binary
  | .and _ s t | .mix s t => s.Binary ∧ t.Binary
  | .wk _ _ t | .mark _ t => t.Binary
  | .ax .. | .ident .. | .star => True

/-- Expand both default disjunction rules everywhere. -/
def bin : FPT → FPT
  | .un r x t => binU r x (bin t)
  | .and x s t => .and x (bin s) (bin t)
  | .mix s t => .mix (bin s) (bin t)
  | .wk x A t => .wk x A (bin t)
  | .mark x t => .mark x (bin t)
  | .ax p q a => .ax p q a
  | .ident p q A => .ident p q A
  | .star => .star

@[simp] lemma core_core (r : URule) : core (core r) = core r := by cases r <;> rfl

lemma pad_binary (r : URule) (x : Addr) (h : t.Binary) : (pad r x t).Binary := by
  cases r <;> exact h

lemma bin_binary (t : FPT) : (bin t).Binary := by
  induction t with
  | un r x t ih => exact ⟨core_core r, pad_binary r x ih⟩
  | and _ _ _ i j | mix _ _ i j => exact ⟨i, j⟩
  | wk _ _ _ ih | mark _ _ ih => exact ih
  | ax | ident | star => trivial

lemma binU_of_core (h : core r = r) (t : FPT) : binU r x t = .un r x t := by
  cases r <;> simp_all [binU, core, pad]

/-- The translation fixes proofs with only binary disjunction. -/
theorem bin_of_binary (h : t.Binary) : bin t = t := by
  induction t with
  | un r x t ih => simp only [bin, ih h.2, binU_of_core h.1]
  | and _ _ _ i j => simp only [bin, i h.1, j h.2]
  | mix _ _ i j => simp only [bin, i h.1, j h.2]
  | wk _ _ _ ih | mark _ _ ih => simp only [bin, ih h]
  | ax | ident | star => rfl

@[simp] lemma fMixes_pad (r : URule) (x : Addr) (t : FPT) : fMixes (pad r x t) = fMixes t := by
  cases r <;> rfl

/-- The Mix count is preserved. -/
@[simp] theorem fMixes_bin (t : FPT) : fMixes (bin t) = fMixes t := by
  induction t <;> simp [bin, binU, fMixes, *]

lemma pad_ordinary (r : URule) (x : Addr) (h : t.Ordinary) : (pad r x t).Ordinary := by
  cases r <;> exact h

lemma bin_ordinary (h : t.Ordinary) : (bin t).Ordinary := by
  induction t with
  | un r x t ih => exact pad_ordinary r x (ih h)
  | and _ _ _ i j | mix _ _ i j => exact ⟨i h.1, j h.2⟩
  | wk _ _ _ ih => exact ih h
  | mark | star => exact h.elim
  | ax | ident => trivial

/-- Marks are carried along. -/
lemma bin_marks (l : List Addr) (t : FPT) : bin (marks l t) = marks l (bin t) := by
  induction l <;> simp [marks, bin, *]

/-- The translation commutes with readdressing that respects the principal addresses. -/
lemma bin_readdress (σ : Addr → Addr) (t : FPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) :
    bin (t.readdress σ) = (bin t).readdress σ := by
  induction t with
  | un r x t ih =>
    have e := ih (fun y m => hσ y (.inr m))
    cases r <;> simp [bin, binU, core, pad, FPT.readdress, e, hσ x (.inl rfl)]
  | and x s t i j =>
    simp [bin, FPT.readdress, i (fun y m => hσ y (.inr (.inl m))),
      j (fun y m => hσ y (.inr (.inr m)))]
  | mix s t i j =>
    simp [bin, FPT.readdress, i (fun y m => hσ y (.inl m)), j (fun y m => hσ y (.inr m))]
  | wk x A t ih => simp [bin, FPT.readdress, ih hσ]
  | mark x t ih => simp [bin, FPT.readdress, ih hσ]
  | ax | ident | star => rfl

/-! ## Conclusion, well-formedness and semantics -/

/-- Below a good unary rule nothing remains at the other child. -/
lemma FGood.default_child (h : FGood (.un r x t)) (d : ℕ) (hd : d ∉ r.digits) :
    t.concl (d::x) = none := by
  have c := h.child_none h.un_seq d
  simp only [FPT.concl] at c
  rwa [unOp_of_ne _ _ (cons_ne_self d x) (by simpa [mem_inputs] using hd)] at c

lemma binU_good {t' : FPT} (h : FGood (.un r x t)) (g : FGood t') (c : t'.concl = t.concl) :
    FGood (binU r x t') ∧ (binU r x t').concl = (FPT.un r x t).concl := by
  have hs := h.1.2.1
  have hx := h.1.2.2
  have fin (e : (binU r x t').concl = (FPT.un r x t).concl) (w : (binU r x t').WF) :
      FGood (binU r x t') ∧ (binU r x t').concl = (FPT.un r x t).concl :=
    ⟨⟨w, by rw [e]; exact h.2⟩, e⟩
  cases r with
  | or₂ | ctr =>
    exact fin (by simp [binU, core, pad, FPT.concl, c])
      ⟨g.1, by simpa [pad, core, c] using hs, by simpa [pad, c] using hx⟩
  | or₀ B =>
    have n1 : t.concl (1::x) = none := h.default_child 1 (by simp [URule.digits])
    obtain ⟨A, a0⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none hs (z := 0::x) (by simp [URule.digits]))
    refine fin ?_ ⟨⟨g.1, by rw [c, n1]⟩, by simp [URule.fseq, core, pad, FPT.concl, addRoot, c, a0],
      by simp [pad, FPT.concl, addRoot, c, hx]⟩
    funext z
    simp only [binU, core, pad, FPT.concl, c]
    by_cases zx : z = x
    · subst zx; simp [unOp, URule.fseq, addRoot, a0]
    by_cases z0 : z = 0::x
    · subst z0; simp [unOp, URule.digits]
    by_cases z1 : z = 1::x
    · subst z1; simp [unOp, URule.digits, n1]
    simp [unOp, URule.digits, addRoot, zx, z0, z1]
  | or₁ A =>
    have n0 : t.concl (0::x) = none := h.default_child 0 (by simp [URule.digits])
    obtain ⟨B, a1⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none hs (z := 1::x) (by simp [URule.digits]))
    refine fin ?_ ⟨⟨g.1, by rw [c, n0]⟩, by simp [URule.fseq, core, pad, FPT.concl, addRoot, c, a1],
      by simp [pad, FPT.concl, addRoot, c, hx]⟩
    funext z
    simp only [binU, core, pad, FPT.concl, c]
    by_cases zx : z = x
    · subst zx; simp [unOp, URule.fseq, addRoot, a1]
    by_cases z0 : z = 0::x
    · subst z0; simp [unOp, URule.digits, n0]
    by_cases z1 : z = 1::x
    · subst z1; simp [unOp, URule.digits]
    simp [unOp, URule.digits, addRoot, zx, z0, z1]

theorem bin_good : ∀ {t : FPT}, FGood t → FGood (bin t) ∧ (bin t).concl = t.concl
  | .ax p q a, h => ⟨h, rfl⟩
  | .ident p q A, h => ⟨h, rfl⟩
  | .star, h => ⟨h, rfl⟩
  | .mark x t, h => by
    obtain ⟨g, c⟩ := bin_good h.mark
    exact ⟨⟨⟨g.1, by rw [c]; exact h.1.2⟩, by simpa [bin, FPT.concl, c] using h.2⟩,
      by simp [bin, FPT.concl, c]⟩
  | .wk x A t, h => by
    obtain ⟨g, c⟩ := bin_good h.wk
    have e : (bin (.wk x A t)).concl = (FPT.wk x A t).concl := by simp [bin, FPT.concl, c]
    exact ⟨⟨⟨g.1, by rw [c]; exact h.1.2⟩, by rw [e]; exact h.2⟩, e⟩
  | .mix s t, h => by
    obtain ⟨g, c⟩ := bin_good h.mix.1
    obtain ⟨k, d⟩ := bin_good h.mix.2
    have e : (bin (.mix s t)).concl = (FPT.mix s t).concl := by simp [bin, FPT.concl, c, d]
    exact ⟨⟨⟨g.1, k.1, by rw [c, d]; exact h.1.2.2⟩, by rw [e]; exact h.2⟩, e⟩
  | .and x s t, h => by
    obtain ⟨g, c⟩ := bin_good h.and.1
    obtain ⟨k, d⟩ := bin_good h.and.2
    have e : (bin (.and x s t)).concl = (FPT.and x s t).concl := by simp [bin, FPT.concl, c, d]
    obtain ⟨_, _, a0, a1, a2, a3, a4⟩ := h.1
    exact ⟨⟨⟨g.1, k.1, by rw [c]; exact a0, by rw [d]; exact a1, by rw [c]; exact a2,
      by rw [d]; exact a3, by rw [c, d]; exact a4⟩, by rw [e]; exact h.2⟩, e⟩
  | .un r x t, h => by
    obtain ⟨g, c⟩ := bin_good h.un
    exact binU_good h g c

/-- The translation keeps the wires. -/
def binWire : (t : FPT) → (bin t).Wire ≃ t.Wire
  | .un (.or₀ _) _ t | .un (.or₁ _) _ t | .un .or₂ _ t | .un .ctr _ t => binWire t
  | .and _ s t | .mix s t => Equiv.sumCongr (binWire s) (binWire t)
  | .wk _ _ t | .mark _ t => binWire t
  | .ax .. | .ident .. | .star => Equiv.refl _

theorem bin_lax : ∀ {t : FPT}, FGood t → ∀ (f : t.Wire → ι),
    lax (bin t) (f ∘ binWire t) = lax t f
  | .ax .., _, _ | .ident .., _, _ | .star, _, _ => rfl
  | .mark x t, h, f => bin_lax (t := t) h.mark f
  | .wk x A t, h, f => by
    change t.Wire → ι at f
    change addRoot x Graph.empty (lax (bin t) (f ∘ binWire t)) = addRoot x Graph.empty (lax t f)
    rw [bin_lax h.wk f]
  | .mix s t, h, f => by
    change mixOp (lax (bin s) ((f ∘ Sum.inl) ∘ binWire s)) (lax (bin t) ((f ∘ Sum.inr) ∘ binWire t))
      = mixOp (lax s (f ∘ Sum.inl)) (lax t (f ∘ Sum.inr))
    rw [bin_lax h.mix.1, bin_lax h.mix.2]
  | .and x s t, h, f => by
    change andOp x (andV (Graph.fork true) x (lax (bin s) ((f ∘ Sum.inl) ∘ binWire s))
        (lax (bin t) ((f ∘ Sum.inr) ∘ binWire t))) (lax (bin s) ((f ∘ Sum.inl) ∘ binWire s))
        (lax (bin t) ((f ∘ Sum.inr) ∘ binWire t)) =
      andOp x (andV (Graph.fork true) x (lax s (f ∘ Sum.inl)) (lax t (f ∘ Sum.inr)))
        (lax s (f ∘ Sum.inl)) (lax t (f ∘ Sum.inr))
    rw [bin_lax h.and.1, bin_lax h.and.2]
  | .un r x t, h, f => by
    change t.Wire → ι at f
    have i := bin_lax h.un f
    cases r with
    | or₂ | ctr =>
      change unOp _ x (URule.graph x (lax (bin t) (f ∘ binWire t)) _) (lax (bin t) (f ∘ binWire t))
        = _
      rw [i]; rfl
    | or₀ B =>
      change unOp .or₂ x (URule.graph x (addRoot (1::x) Graph.empty (lax (bin t) (f ∘ binWire t)))
          .or₂) (addRoot (1::x) Graph.empty (lax (bin t) (f ∘ binWire t))) =
        unOp (.or₀ B) x (URule.graph x (lax t f) (.or₀ B)) (lax t f)
      rw [i]
      have n1 : lax t f (1::x) = none :=
        (lax_none h.un.1).mpr (h.default_child 1 (by simp [URule.digits]))
      obtain ⟨g, a0⟩ := Option.ne_none_iff_exists'.mp (fun e =>
        URule.finput_ne_none h.1.2.1 (z := 0::x) (by simp [URule.digits])
          ((lax_none (f := f) h.un.1).mp e))
      funext z
      by_cases zx : z = x
      · subst zx; simp [unOp, URule.graph, addRoot, a0]
      by_cases z0 : z = 0::x
      · subst z0; simp [unOp, URule.digits]
      by_cases z1 : z = 1::x
      · subst z1; simp [unOp, URule.digits, n1]
      simp [unOp, URule.digits, addRoot, zx, z0, z1]
    | or₁ A =>
      change unOp .or₂ x (URule.graph x (addRoot (0::x) Graph.empty (lax (bin t) (f ∘ binWire t)))
          .or₂) (addRoot (0::x) Graph.empty (lax (bin t) (f ∘ binWire t))) =
        unOp (.or₁ A) x (URule.graph x (lax t f) (.or₁ A)) (lax t f)
      rw [i]
      have n0 : lax t f (0::x) = none :=
        (lax_none h.un.1).mpr (h.default_child 0 (by simp [URule.digits]))
      obtain ⟨g, a1⟩ := Option.ne_none_iff_exists'.mp (fun e =>
        URule.finput_ne_none h.1.2.1 (z := 1::x) (by simp [URule.digits])
          ((lax_none (f := f) h.un.1).mp e))
      funext z
      by_cases zx : z = x
      · subst zx; simp [unOp, URule.graph, addRoot, a1]
      by_cases z0 : z = 0::x
      · subst z0; simp [unOp, URule.digits, n0]
      by_cases z1 : z = 1::x
      · subst z1; simp [unOp, URule.digits]
      simp [unOp, URule.digits, addRoot, zx, z0, z1]

theorem bin_forced : ∀ {t : FPT}, FGood t → ∀ (f : t.Wire → ι),
    forced (bin t) (f ∘ binWire t) = forced t f
  | .ax .., _, _ | .ident .., _, _ | .star, _, _ => rfl
  | .wk x A t, h, f => bin_forced (t := t) h.wk f
  | .mix s t, h, f =>
    congrArg₂ (· ∪ ·) (bin_forced h.mix.1 (f ∘ Sum.inl)) (bin_forced h.mix.2 (f ∘ Sum.inr))
  | .and x s t, h, f =>
    congrArg₂ (· ∪ ·) (bin_forced h.and.1 (f ∘ Sum.inl)) (bin_forced h.and.2 (f ∘ Sum.inr))
  | .mark x t, h, f => by
    change t.Wire → ι at f
    change forced (bin t) (f ∘ binWire t) ∪ {u | u ∈ endsAt (lax (bin t) (f ∘ binWire t)) x} =
      forced t f ∪ {u | u ∈ endsAt (lax t f) x}
    rw [bin_forced h.mark f, bin_lax h.mark f]
  | .un r x t, h, f => by
    cases r <;> exact bin_forced (t := t) h.un f

/-- The translation preserves the marked semantics. -/
theorem bin_iso (h : FGood t) : Iso t (bin t) :=
  iso_raw (bin_good h).2.symm Function.injective_id (binWire t).injective
    (bin_lax h _root_.id).symm (bin_forced h _root_.id).symm

/-! ## Binary-only steps -/

/-- Binary-only local steps: all full Mix-free steps, and the collapse of a binary
disjunction of two weakened inputs to one weakening, the translation of O3. -/
inductive BStep : FPT → FPT → Prop where
  | mf {p q : FPT} : MFStep p q → BStep p q
  | collapse {x : Addr} {A B : Formula} {p : FPT} :
      FGood (.un .or₂ x (.wk (1::x) B (.wk (0::x) A p))) →
      BStep (.un .or₂ x (.wk (1::x) B (.wk (0::x) A p))) (.wk x (.disj A B) p)
  | ctx {p q : FPT} (C : Context) : BStep p q → BStep (C.plug p) (C.plug q)

/-- Mix-free paths whose vertices use only binary disjunction. -/
def BPath (Γ : ASeq) : FPT → FPT → Prop :=
  PathIn (fun a => FProves a Γ ∧ fMixes a = 0 ∧ a.Binary) BStep

theorem BStep.sound (e : BStep p q) : MarkedEq p q := by
  induction e with
  | mf a => exact a.sound
  | collapse h =>
    exact (MarkedEq.one (.localRule .o3b h)).trans
      (MarkedEq.one (.localRule .o3c (Law.good law_o3b h)))
  | ctx C _ i => exact i.ctx C

theorem BPath.sound (e : BPath Γ p q) : MarkedEq p q := by
  have a := PathIn.forget e
  clear e
  induction a with
  | rel _ _ h => exact h.sound
  | refl => exact MarkedEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

def Context.Binary : Context → Prop
  | .hole => True
  | .un r _ C => core r = r ∧ C.Binary
  | .wk _ _ C | .mark _ C => C.Binary
  | .andL _ C q | .mixL C q => C.Binary ∧ q.Binary
  | .andR _ p C | .mixR p C => p.Binary ∧ C.Binary

lemma Context.binary_plug {C : Context} (o : C.Binary) : (C.plug p).Binary ↔ p.Binary := by
  induction C with
  | hole => rfl
  | un _ _ _ ih => simp only [Context.plug, FPT.Binary, ih o.2, o.1, true_and]
  | wk _ _ _ ih | mark _ _ ih => exact ih o
  | andL _ _ _ ih | mixL _ _ ih => simp only [Context.plug, FPT.Binary, ih o.1, o.2, and_true]
  | andR _ _ _ ih | mixR _ _ ih => simp only [Context.plug, FPT.Binary, ih o.2, o.1, true_and]

/-- Binary edges with equal Mix count. -/
def BWalk : FPT → FPT → Prop :=
  Relation.EqvGen (fun a b => BStep a b ∧ fMixes a = fMixes b ∧ a.Binary ∧ b.Binary)

namespace BWalk

lemma refl (p : FPT) : BWalk p p := Relation.EqvGen.refl _
lemma symm (e : BWalk p q) : BWalk q p := Relation.EqvGen.symm _ _ e
lemma trans (e : BWalk p q) (d : BWalk q t) : BWalk p t := Relation.EqvGen.trans _ _ _ e d

lemma sound (e : BWalk p q) : MarkedEq p q := by
  induction e with
  | rel _ _ h => exact h.1.sound
  | refl => exact MarkedEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma good (e : BWalk p q) (h : FGood p) : FGood q := e.sound.good h

lemma ctx {C : Context} (o : C.Binary) (e : BWalk p q) : BWalk (C.plug p) (C.plug q) := by
  induction e with
  | rel a b h =>
    exact .rel _ _ ⟨.ctx C h.1, by rw [C.mixes (p := a), C.mixes (p := b), h.2.1],
      (C.binary_plug o).mpr h.2.2.1, (C.binary_plug o).mpr h.2.2.2⟩
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma rule (m : Rule p q) (h : FGood p) (bp : p.Binary) (bq : q.Binary)
    (c : fMixes p = fMixes q := by simp [fMixes]) : BWalk p q :=
  .rel _ _ ⟨.mf (.old (.localRule m h)), c, bp, bq⟩

lemma rot (m : Rotation p q) (bp : p.Binary) (bq : q.Binary) : BWalk p q :=
  .rel _ _ ⟨.mf (.old (.perm m)), m.mixes, bp, bq⟩

lemma path (e : BWalk p q) (h : FProves p Γ) (m : fMixes p = 0) (b : p.Binary) :
    BPath Γ p q := by
  have a := PathIn.of_eqvGen (ok := fun u => FProves u Γ ∧ fMixes u = 0 ∧ u.Binary) e (by
    rintro a b ⟨s,c,ba,bb⟩
    obtain ⟨w,l⟩ := s.sound.structural
    simp only [FProves, w, l, c, iff_of_true ba bb]) ⟨h,m,b⟩
  exact a.map _root_.id (fun _ x => x) (fun k => k.1)

end BWalk

/-! ## Moving an inserted weakening -/

lemma good_un_wk (h : FGood (.wk y A (.un r x p))) (d : Indep y x) :
    FGood (.un r x (.wk y A p)) := by
  have n := h.1.2
  simp only [FPT.concl,unOp_of_ne _ _ d.ne (d.not_mem_inputs r)] at n
  have c := r.fseq_congr (x:=x) (Γ:=(FPT.wk y A p).concl) (Γ':=p.concl)
    (fun i _ => by simp [FPT.concl,addRoot,(d.ne_cons i).symm])
  refine h.build ⟨⟨h.wk.1.1,n⟩,by rw [c]; exact h.wk.1.2.1,
    by simp [FPT.concl,addRoot,d.ne.symm,h.wk.1.2.2]⟩ ?_
  funext z
  simp only [FPT.concl] at c ⊢
  rw [c]
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ d.ne (d.not_mem_inputs r)]; simp [addRoot]
  simp [addRoot,unOp,k]

lemma pad_binary_iff (r : URule) (x : Addr) : (pad r x t).Binary ↔ t.Binary := by
  cases r <;> rfl

lemma indep_child (I : Indep x z) (d : ℕ) : Indep (d::x) z :=
  Marked.deeper I (List.suffix_cons d x)

/-- Pull a padding out past a binary unary rule at an independent address. -/
lemma bw_padOut {u : URule} (cu : core u = u) (I : Indep x z) (bT : T.Binary)
    (h : FGood (pad r x (.un u z T))) : BWalk (pad r x (.un u z T)) (.un u z (pad r x T)) := by
  cases r with
  | or₂ | ctr => exact BWalk.refl _
  | or₀ B =>
    exact (BWalk.rule (.wun ((indep_child I 1).not_mem_inputs u)) (good_un_wk h (indep_child I 1))
      ⟨cu, bT⟩ ⟨cu, bT⟩).symm
  | or₁ A =>
    exact (BWalk.rule (.wun ((indep_child I 0).not_mem_inputs u)) (good_un_wk h (indep_child I 0))
      ⟨cu, bT⟩ ⟨cu, bT⟩).symm

/-- Push a padding in front of a binary unary rule at an independent address. -/
lemma bw_padIn {u : URule} (cu : core u = u) (I : Indep x z) (bT : T.Binary)
    (h : FGood (.un u z (pad r x T))) : BWalk (.un u z (pad r x T)) (pad r x (.un u z T)) := by
  cases r with
  | or₂ | ctr => exact BWalk.refl _
  | or₀ B => exact BWalk.rule (.wun ((indep_child I 1).not_mem_inputs u)) h ⟨cu, bT⟩ ⟨cu, bT⟩
  | or₁ A => exact BWalk.rule (.wun ((indep_child I 0).not_mem_inputs u)) h ⟨cu, bT⟩ ⟨cu, bT⟩

lemma bw_padSwap (bT : T.Binary) (h : FGood (pad r x (pad s y T))) :
    BWalk (pad r x (pad s y T)) (pad s y (pad r x T)) := by
  cases r <;> cases s <;> first | exact BWalk.refl _ | exact BWalk.rule .ww h bT bT

lemma bw_padAndL (I : Indep z y) (bP : P.Binary) (bQ : Q.Binary)
    (h : FGood (.and z (pad s y P) Q)) : BWalk (.and z (pad s y P) Q) (pad s y (.and z P Q)) := by
  cases s with
  | or₂ | ctr => exact BWalk.refl _
  | or₀ B => exact BWalk.rule (.wandL (I.symm.cons_ne_cons 1 0)) h ⟨bP, bQ⟩ ⟨bP, bQ⟩
  | or₁ A => exact BWalk.rule (.wandL (I.symm.cons_ne_cons 0 0)) h ⟨bP, bQ⟩ ⟨bP, bQ⟩

lemma bw_padAndR (I : Indep z y) (bP : P.Binary) (bQ : Q.Binary)
    (h : FGood (.and z P (pad s y Q))) : BWalk (.and z P (pad s y Q)) (pad s y (.and z P Q)) := by
  cases s with
  | or₂ | ctr => exact BWalk.refl _
  | or₀ B => exact BWalk.rule (.wandR (I.symm.cons_ne_cons 1 1)) h ⟨bP, bQ⟩ ⟨bP, bQ⟩
  | or₁ A => exact BWalk.rule (.wandR (I.symm.cons_ne_cons 0 1)) h ⟨bP, bQ⟩ ⟨bP, bQ⟩

lemma bw_padMixL (bP : P.Binary) (bQ : Q.Binary)
    (h : FGood (.mix (pad s y P) Q)) : BWalk (.mix (pad s y P) Q) (pad s y (.mix P Q)) := by
  cases s with
  | or₂ | ctr => exact BWalk.refl _
  | or₀ B | or₁ A => exact BWalk.rule .wmixL h ⟨bP, bQ⟩ ⟨bP, bQ⟩

lemma bw_padMixR (bP : P.Binary) (bQ : Q.Binary)
    (h : FGood (.mix P (pad s y Q))) : BWalk (.mix P (pad s y Q)) (pad s y (.mix P Q)) := by
  cases s with
  | or₂ | ctr => exact BWalk.refl _
  | or₀ B | or₁ A => exact BWalk.rule .wmixR h ⟨bP, bQ⟩ ⟨bP, bQ⟩

/-! ## Translating the generators -/

lemma bin_un (r : URule) (x : Addr) (t : FPT) :
    bin (.un r x t) = .un (core r) x (pad r x (bin t)) := rfl

lemma commMap_principal {t : FPT} (hg : FGood (.un .ctr x t)) :
    ∀ y, t.Principals y → ∀ d, commMap x (d :: y) = d :: commMap x y := by
  intro y hy d
  have hy' := hg.not_principal_above (d := 2) (by simp [URule.digits]) hy
  refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
    (fun h => hy' (h ▸ List.suffix_cons d y))
  intro h0
  rw [List.reverse_eq_nil_iff] at h0
  subst h0
  exact hy' (by simp [hw])

lemma assocMap_principal {t : FPT} (hg : FGood (.un .ctr x (.un .ctr (2 :: x) t))) :
    ∀ y, t.Principals y → ∀ d, assocMap x (d :: y) = d :: assocMap x y := by
  have hgS := hg.un
  intro y hy d
  have hy' := hgS.not_principal_above (d := 2) (by simp [URule.digits]) hy
  refine stemMap_cons x assocR y d (fun w hw => assocR_append _ d ?_ ?_)
    (fun h => hy' ((h ▸ List.suffix_cons d y).trans (List.suffix_cons 2 x)))
  · intro h0
    rw [List.reverse_eq_nil_iff] at h0
    subst h0
    exact hy' (by simp [hw])
  · intro h0
    have : w = [2] := by simpa using congrArg List.reverse h0
    subst this
    exact hy' (by simp [hw])

/-- Every rotation translates to a finite binary-only path. -/
theorem Rotation.bwalk {a b : FPT} (m : Rotation a b) : BWalk (bin a) (bin b) := by
  have g := (bin_good m.sound.1).1
  have Ba := bin_binary a
  have Bb := bin_binary b
  cases m with
  | @uu r s x y t I hg =>
    have bT := bin_binary t
    have W1 : BWalk (bin (.un r x (.un s y t)))
        (.un (core r) x (.un (core s) y (pad r x (pad s y (bin t))))) :=
      (bw_padOut (u := core s) (r := r) (core_core s) I (pad_binary s y bT)
        (Context.good (C := .un (core r) x .hole) g)).ctx (C := .un (core r) x .hole)
        ⟨core_core r, trivial⟩
    have g1 := W1.good g
    have W2 : BWalk (.un (core r) x (.un (core s) y (pad r x (pad s y (bin t)))))
        (.un (core s) y (.un (core r) x (pad r x (pad s y (bin t))))) :=
      BWalk.rot (.uu I g1) ⟨core_core r, core_core s, pad_binary r x (pad_binary s y bT)⟩
        ⟨core_core s, core_core r, pad_binary r x (pad_binary s y bT)⟩
    have g2 := W2.good g1
    have W3 : BWalk (.un (core s) y (.un (core r) x (pad r x (pad s y (bin t)))))
        (.un (core s) y (.un (core r) x (pad s y (pad r x (bin t))))) :=
      (bw_padSwap bT (Context.good (C := .un (core s) y (.un (core r) x .hole)) g2)).ctx
        (C := .un (core s) y (.un (core r) x .hole)) ⟨core_core s, core_core r, trivial⟩
    have g3 := W3.good g2
    have W4 : BWalk (.un (core s) y (.un (core r) x (pad s y (pad r x (bin t)))))
        (.un (core s) y (pad s y (.un (core r) x (pad r x (bin t))))) :=
      (bw_padIn (u := core r) (core_core r) I.symm (pad_binary r x bT)
        (Context.good (C := .un (core s) y .hole) g3)).ctx (C := .un (core s) y .hole)
        ⟨core_core s, trivial⟩
    exact W1.trans (W2.trans (W3.trans W4))
  | @mixL s y P Q hg =>
    have bP := bin_binary P
    have bQ := bin_binary Q
    have W1 : BWalk (bin (.mix (.un s y P) Q)) (.un (core s) y (.mix (pad s y (bin P)) (bin Q))) :=
      BWalk.rot (.mixL g) Ba ⟨core_core s, pad_binary s y bP, bQ⟩
    have W2 := (bw_padMixL (s := s) (y := y) bP bQ
      (Context.good (C := .un (core s) y .hole) (W1.good g))).ctx
      (C := .un (core s) y .hole) ⟨core_core s, trivial⟩
    exact W1.trans W2
  | @mixR s y P Q hg =>
    have bP := bin_binary P
    have bQ := bin_binary Q
    have W1 : BWalk (bin (.mix P (.un s y Q))) (.un (core s) y (.mix (bin P) (pad s y (bin Q)))) :=
      BWalk.rot (.mixR g) Ba ⟨core_core s, bP, pad_binary s y bQ⟩
    have W2 := (bw_padMixR (s := s) (y := y) bP bQ
      (Context.good (C := .un (core s) y .hole) (W1.good g))).ctx
      (C := .un (core s) y .hole) ⟨core_core s, trivial⟩
    exact W1.trans W2
  | @andL s x y P Q I hg =>
    have bP := bin_binary P
    have bQ := bin_binary Q
    have W1 : BWalk (bin (.and x (.un s y P) Q))
        (.un (core s) y (.and x (pad s y (bin P)) (bin Q))) :=
      BWalk.rot (.andL I g) Ba ⟨core_core s, pad_binary s y bP, bQ⟩
    have W2 := (bw_padAndL (s := s) I bP bQ
      (Context.good (C := .un (core s) y .hole) (W1.good g))).ctx
      (C := .un (core s) y .hole) ⟨core_core s, trivial⟩
    exact W1.trans W2
  | @andR s x y P Q I hg =>
    have bP := bin_binary P
    have bQ := bin_binary Q
    have W1 : BWalk (bin (.and x P (.un s y Q)))
        (.un (core s) y (.and x (bin P) (pad s y (bin Q)))) :=
      BWalk.rot (.andR I g) Ba ⟨core_core s, bP, pad_binary s y bQ⟩
    have W2 := (bw_padAndR (s := s) I bP bQ
      (Context.good (C := .un (core s) y .hole) (W1.good g))).ctx
      (C := .un (core s) y .hole) ⟨core_core s, trivial⟩
    exact W1.trans W2
  | @aa00 x y P Q R I d hg =>
    exact BWalk.rot (.aa00 I (by rw [(bin_good hg.and.1.and.1).2]; exact d) g) Ba Bb
  | @aa01 x y P Q R I d hg =>
    exact BWalk.rot (.aa01 I (by rw [(bin_good hg.and.1.and.2).2]; exact d) g) Ba Bb
  | @aa10 x y P Q R I d hg =>
    exact BWalk.rot (.aa10 I (by rw [(bin_good hg.and.2.and.1).2]; exact d) g) Ba Bb
  | @aa11 x y P Q R I d hg =>
    exact BWalk.rot (.aa11 I (by rw [(bin_good hg.and.2.and.2).2]; exact d) g) Ba Bb
  | ma00 hg => exact BWalk.rot (.ma00 g) Ba Bb
  | ma01 hg => exact BWalk.rot (.ma01 g) Ba Bb
  | ma10 hg => exact BWalk.rot (.ma10 g) Ba Bb
  | ma11 hg => exact BWalk.rot (.ma11 g) Ba Bb
  | mixComm hg => exact BWalk.rot (.mixComm g) Ba Bb
  | mixAssoc hg => exact BWalk.rot (.mixAssoc g) Ba Bb
  | @ctrComm x t hg =>
    have e := bin_readdress (commMap x) t (commMap_principal hg)
    have Bb' : (FPT.un .ctr x ((bin t).readdress (commMap x))).Binary := by
      rw [← e]; exact Bb
    rw [show bin (.un .ctr x (t.readdress (commMap x))) =
      .un .ctr x ((bin t).readdress (commMap x)) by rw [bin_un, ← e]; rfl]
    exact BWalk.rot (.ctrComm g) Ba Bb'
  | @ctrAssoc x t hg =>
    have e := bin_readdress (assocMap x) t (assocMap_principal hg)
    have Bb' : (FPT.un .ctr x (.un .ctr (3 :: x) ((bin t).readdress (assocMap x)))).Binary := by
      rw [← e]; exact Bb
    rw [show bin (.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x)))) =
      .un .ctr x (.un .ctr (3 :: x) ((bin t).readdress (assocMap x))) by
        rw [bin_un, bin_un, ← e]; rfl]
    exact BWalk.rot (.ctrAssoc g) Ba Bb'

lemma binary_marks (l : List Addr) (t : FPT) : (marks l t).Binary ↔ t.Binary := by
  induction l <;> simp [marks, FPT.Binary, *]

lemma bin_idt (p q : Addr) (A : Formula) : bin (idt p q A) = idt p q A := by
  cases A with
  | lit a b => cases b <;> rfl
  | conj | disj => rfl

lemma live_ne {t : FPT} {y z : Addr} (a : t.concl y ≠ none) (b : t.concl z = none) : y ≠ z := by
  rintro rfl; exact a b

/-- Every rule with equal Mix counts translates to a finite binary-only path.
The default instances of O3, O1, M2 and the rotations become short paths using the
inserted weakening. -/
theorem Rule.bwalk {a b : FPT} (m : Rule a b) (h : FGood a) (c : fMixes a = fMixes b) :
    BWalk (bin a) (bin b) := by
  have g := (bin_good h).1
  have B1 := bin_binary a
  have B2 := bin_binary b
  have c' : fMixes (bin a) = fMixes (bin b) := by simp [c]
  cases m with
  | @o2 x A p d k bc =>
    obtain ⟨sole, -⟩ := only_copy bc h
    have e := bin_readdress (dropCopy x k) p (drop_children h.un.wk sole)
    rw [e] at B2 c' ⊢
    exact BWalk.rule (.o2 bc) g B1 B2 c'
  | ww => exact BWalk.rule .ww g B1 B2 c'
  | @wun x y A r p bw =>
    have bp := bin_binary p
    have ya : (FPT.un r x (.wk y A p)).concl y ≠ none := by
      have k : (FPT.wk y A p).concl y ≠ none := by simp [FPT.concl, addRoot]
      have ny : y ≠ x := live_ne k h.1.2.2
      simpa [FPT.concl, unOp_of_ne _ _ ny bw] using k
    cases r with
    | or₂ | ctr => exact BWalk.rule (.wun bw) g B1 B2 c'
    | or₀ D =>
      have n1 := live_ne ya (h.child_none h.un_seq 1)
      have n0 : y ≠ 0::x := fun e => bw (by simp [Inputs, URule.digits, e])
      have W1 : BWalk (bin (.un (.or₀ D) x (.wk y A p)))
          (.un .or₂ x (.wk y A (.wk (1::x) D (bin p)))) :=
        (BWalk.rule .ww (Context.good (C := .un .or₂ x .hole) g) bp bp).ctx
          (C := .un .or₂ x .hole) ⟨rfl, trivial⟩
      exact W1.trans (BWalk.rule (.wun (by simp [Inputs, URule.digits, n0, n1]))
        (W1.good g) ⟨rfl, bp⟩ ⟨rfl, bp⟩)
    | or₁ D =>
      have n0 := live_ne ya (h.child_none h.un_seq 0)
      have n1 : y ≠ 1::x := fun e => bw (by simp [Inputs, URule.digits, e])
      have W1 : BWalk (bin (.un (.or₁ D) x (.wk y A p)))
          (.un .or₂ x (.wk y A (.wk (0::x) D (bin p)))) :=
        (BWalk.rule .ww (Context.good (C := .un .or₂ x .hole) g) bp bp).ctx
          (C := .un .or₂ x .hole) ⟨rfl, trivial⟩
      exact W1.trans (BWalk.rule (.wun (by simp [Inputs, URule.digits, n0, n1]))
        (W1.good g) ⟨rfl, bp⟩ ⟨rfl, bp⟩)
  | wmixL => exact BWalk.rule .wmixL g B1 B2 c'
  | wmixR => exact BWalk.rule .wmixR g B1 B2 c'
  | wandL bw => exact BWalk.rule (.wandL bw) g B1 B2 c'
  | wandR bw => exact BWalk.rule (.wandR bw) g B1 B2 c'
  | o4 => simp [fMixes] at c
  | o3a => exact BWalk.refl _
  | o3b => exact BWalk.refl _
  | o3c => exact .rel _ _ ⟨.collapse g, c', B1, B2⟩
  | @o3d x A B p =>
    have bp := bin_binary p
    have W1 : BWalk (bin (.un (.or₁ A) x (.wk (1::x) B p)))
        (.un .or₂ x (.wk (1::x) B (.wk (0::x) A (bin p)))) :=
      (BWalk.rule .ww (Context.good (C := .un .or₂ x .hole) g) bp bp).ctx
        (C := .un .or₂ x .hole) ⟨rfl, trivial⟩
    exact W1.trans (.rel _ _ ⟨.collapse (W1.good g), by simp [fMixes], ⟨rfl, bp⟩, bp⟩)
  | @m2un x r p =>
    have bp := bin_binary p
    cases r with
    | or₂ =>
      rw [show bin (.un .or₂ x (marks (Inputs .or₂ x) p)) =
        .un .or₂ x (marks (Inputs .or₂ x) (bin p)) by
          simp [bin, binU, core, pad, bin_marks]] at B2 c' ⊢
      exact BWalk.rule .m2un g B1 B2 c'
    | ctr =>
      rw [show bin (.un .ctr x (marks (Inputs .ctr x) p)) =
        .un .ctr x (marks (Inputs .ctr x) (bin p)) by
          simp [bin, binU, core, pad, bin_marks]] at B2 c' ⊢
      exact BWalk.rule .m2un g B1 B2 c'
    | or₀ D =>
      rw [show bin (.un (.or₀ D) x (marks (Inputs (.or₀ D) x) p)) =
        .un .or₂ x (.wk (1::x) D (.mark (0::x) (bin p))) by
          simp [bin, binU, core, pad, Inputs, URule.digits, marks]]
      have W1 : BWalk (bin (.mark x (.un (.or₀ D) x p)))
          (.un .or₂ x (.mark (0::x) (.mark (1::x) (.wk (1::x) D (bin p))))) :=
        BWalk.rule .m2un g B1 ⟨rfl, bp⟩ (by simp [fMixes])
      have g1 := W1.good g
      have W2 : BWalk (.un .or₂ x (.mark (0::x) (.mark (1::x) (.wk (1::x) D (bin p)))))
          (.un .or₂ x (.mark (0::x) (.wk (1::x) D (bin p)))) :=
        (BWalk.rule .m3 (Context.good (C := .un .or₂ x (.mark (0::x) .hole)) g1) bp bp).ctx
          (C := .un .or₂ x (.mark (0::x) .hole)) ⟨rfl, trivial⟩
      have W3 : BWalk (.un .or₂ x (.mark (0::x) (.wk (1::x) D (bin p))))
          (.un .or₂ x (.wk (1::x) D (.mark (0::x) (bin p)))) :=
        (BWalk.rule (.m2wk (by simp)) (Context.good (C := .un .or₂ x .hole) (W2.good g1))
          bp bp).ctx (C := .un .or₂ x .hole) ⟨rfl, trivial⟩
      exact W1.trans (W2.trans W3)
    | or₁ D =>
      rw [show bin (.un (.or₁ D) x (marks (Inputs (.or₁ D) x) p)) =
        .un .or₂ x (.wk (0::x) D (.mark (1::x) (bin p))) by
          simp [bin, binU, core, pad, Inputs, URule.digits, marks]]
      have W1 : BWalk (bin (.mark x (.un (.or₁ D) x p)))
          (.un .or₂ x (.mark (0::x) (.mark (1::x) (.wk (0::x) D (bin p))))) :=
        BWalk.rule .m2un g B1 ⟨rfl, bp⟩ (by simp [fMixes])
      have g1 := W1.good g
      have W2 : BWalk (.un .or₂ x (.mark (0::x) (.mark (1::x) (.wk (0::x) D (bin p)))))
          (.un .or₂ x (.mark (0::x) (.wk (0::x) D (.mark (1::x) (bin p))))) :=
        (BWalk.rule (.m2wk (by simp)) (Context.good (C := .un .or₂ x (.mark (0::x) .hole)) g1)
          bp bp).ctx (C := .un .or₂ x (.mark (0::x) .hole)) ⟨rfl, trivial⟩
      have W3 : BWalk (.un .or₂ x (.mark (0::x) (.wk (0::x) D (.mark (1::x) (bin p)))))
          (.un .or₂ x (.wk (0::x) D (.mark (1::x) (bin p)))) :=
        (BWalk.rule .m3 (Context.good (C := .un .or₂ x .hole) (W2.good g1)) bp bp).ctx
          (C := .un .or₂ x .hole) ⟨rfl, trivial⟩
      exact W1.trans (W2.trans W3)
  | @m2side x y r p n =>
    have bp := bin_binary p
    cases r with
    | or₂ | ctr => exact BWalk.rule (.m2side n) g B1 B2 c'
    | or₀ D =>
      have ny := live_ne h.1.2 (h.mark.child_none h.mark.un_seq 1)
      have W1 : BWalk (bin (.mark y (.un (.or₀ D) x p)))
          (.un .or₂ x (.mark y (.wk (1::x) D (bin p)))) :=
        BWalk.rule (.m2side n) g B1 ⟨rfl, bp⟩
      exact W1.trans ((BWalk.rule (.m2wk ny) (Context.good (C := .un .or₂ x .hole) (W1.good g))
        bp bp).ctx (C := .un .or₂ x .hole) ⟨rfl, trivial⟩)
    | or₁ D =>
      have ny := live_ne h.1.2 (h.mark.child_none h.mark.un_seq 0)
      have W1 : BWalk (bin (.mark y (.un (.or₁ D) x p)))
          (.un .or₂ x (.mark y (.wk (0::x) D (bin p)))) :=
        BWalk.rule (.m2side n) g B1 ⟨rfl, bp⟩
      exact W1.trans ((BWalk.rule (.m2wk ny) (Context.good (C := .un .or₂ x .hole) (W1.good g))
        bp bp).ctx (C := .un .or₂ x .hole) ⟨rfl, trivial⟩)
  | m2wk n => exact BWalk.rule (.m2wk n) g B1 B2 c'
  | m2and => exact BWalk.rule .m2and g B1 B2 c'
  | m2mixL a => exact BWalk.rule (.m2mixL (by rw [(bin_good h.mark.mix.1).2]; exact a)) g B1 B2 c'
  | m2mixR a => exact BWalk.rule (.m2mixR (by rw [(bin_good h.mark.mix.2).2]; exact a)) g B1 B2 c'
  | m2andL a n =>
    exact BWalk.rule (.m2andL (by rw [(bin_good h.mark.and.1).2]; exact a) n) g B1 B2 c'
  | m2andR a n =>
    exact BWalk.rule (.m2andR (by rw [(bin_good h.mark.and.2).2]; exact a) n) g B1 B2 c'
  | m2comm => exact BWalk.rule .m2comm g B1 B2 c'
  | m2idem => exact BWalk.rule .m2idem g B1 B2 c'
  | m3 => exact BWalk.rule .m3 g B1 B2 c'
  | m5L => simp [fMixes] at c
  | m5R => simp [fMixes] at c
  | m1R => exact BWalk.rule .m1R g B1 B2 c'
  | m1L => exact BWalk.rule .m1L g B1 B2 c'
  | m4 bb => exact BWalk.rule (.m4 bb) g B1 B2 c'
  | m4id bb => exact BWalk.rule (.m4id bb) g B1 B2 c'
  | @eConj p q A B =>
    rw [show bin (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) =
      .un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)) by
        simp [bin, binU, core, pad, bin_idt]] at B2 c' ⊢
    exact BWalk.rule .eConj g B1 B2 c'
  | @eDisj p q A B =>
    rw [show bin (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) =
      .un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)) by
        simp [bin, binU, core, pad, bin_idt]] at B2 c' ⊢
    exact BWalk.rule .eDisj g B1 B2 c'
  | @d x ρ =>
    obtain ⟨A, B, D⟩ := h.dRedex
    have e := bin_readdress (dMap x) ρ D.principal
    rw [show bin (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x))))) =
      .un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) ((bin ρ).readdress (dMap x)))) by
        simp [bin, binU, core, pad, e]] at B2 c' ⊢
    exact BWalk.rule .d g B1 B2 c'

/-! ## Translated contexts and paths -/

def padC : URule → Addr → Context → Context
  | .or₀ B, x, C => .wk (1::x) B C
  | .or₁ A, x, C => .wk (0::x) A C
  | .or₂, _, C => C
  | .ctr, _, C => C

/-- The translation of a context. -/
def binC : Context → Context
  | .hole => .hole
  | .un r x C => .un (core r) x (padC r x (binC C))
  | .wk x A C => .wk x A (binC C)
  | .mark x C => .mark x (binC C)
  | .andL x C q => .andL x (binC C) (bin q)
  | .andR x p C => .andR x (bin p) (binC C)
  | .mixL C q => .mixL (binC C) (bin q)
  | .mixR p C => .mixR (bin p) (binC C)

lemma bin_plug (C : Context) (t : FPT) : bin (C.plug t) = (binC C).plug (bin t) := by
  induction C with
  | hole => rfl
  | un r x C ih =>
    cases r <;> simp [Context.plug, binC, padC, bin, binU, core, pad, ih]
  | wk _ _ _ ih | mark _ _ ih => simp [Context.plug, binC, bin, ih]
  | andL _ _ _ ih | andR _ _ _ ih | mixL _ _ ih | mixR _ _ ih =>
    simp [Context.plug, binC, bin, ih]

lemma binC_binary (C : Context) : (binC C).Binary := by
  induction C with
  | hole => trivial
  | un r x C ih => cases r <;> exact ⟨rfl, ih⟩
  | wk _ _ _ ih | mark _ _ ih => exact ih
  | andL _ _ q ih | mixL _ q ih => exact ⟨ih, bin_binary q⟩
  | andR _ p _ ih | mixR p _ ih => exact ⟨bin_binary p, ih⟩

/-- **Each generator translates to a finite binary-only path**, in every
translated context. -/
theorem Step.bwalk {a b : FPT} (e : Step a b) (h : FGood a) (c : fMixes a = fMixes b) :
    BWalk (bin a) (bin b) := by
  induction e with
  | localRule m _ => exact Rule.bwalk m h c
  | perm m => exact Rotation.bwalk m
  | @ctx p q C _ ih =>
    rw [bin_plug, bin_plug]
    have c' : fMixes p = fMixes q := by
      have := C.mixes (p := p); have := C.mixes (p := q); omega
    exact (ih (Context.good h) c').ctx (binC_binary C)

theorem MFStep.bwalk {a b : FPT} (e : MFStep a b) (h : FGood a) (c : fMixes a = fMixes b) :
    BWalk (bin a) (bin b) := by
  induction e with
  | old s => exact Step.bwalk s h c
  | @left x A B p g =>
    exact .rel _ _ ⟨.mf (.left (bin_good g).1), by simp [K, bin, fMixes],
      bin_binary _, bin_binary (.wk x (.conj A B) p)⟩
  | @right x A B p g =>
    exact .rel _ _ ⟨.mf (.right (bin_good g).1), by simp [K, bin, fMixes],
      bin_binary _, bin_binary (.wk x (.conj A B) p)⟩
  | @ctx p q C _ ih =>
    rw [bin_plug, bin_plug]
    have c' : fMixes p = fMixes q := by
      have := C.mixes (p := p); have := C.mixes (p := q); omega
    exact (ih (Context.good h) c').ctx (binC_binary C)

/-- Translate a whole Mix-free path. Every vertex of the result uses only binary
disjunction. -/
theorem MFPath.bwalk (e : MFPath Γ p q) : BWalk (bin p) (bin q) := by
  obtain ⟨_, _, r⟩ := e
  suffices ∀ a b : Subtype (fun a => FProves a Γ ∧ fMixes a = 0),
      Relation.EqvGen (fun a b : Subtype (fun a => FProves a Γ ∧ fMixes a = 0) =>
        MFStep a.val b.val) a b → BWalk (bin a.val) (bin b.val) from this _ _ r
  intro a b r
  induction r with
  | rel a b s => exact MFStep.bwalk s a.property.1.good (a.property.2.trans b.property.2.symm)
  | refl => exact BWalk.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- **G5e with only binary disjunction, without Mix.** Ordinary Mix-free proofs of
`Γ` using only binary disjunction have isomorphic hubs iff they are related by
single binary-only local steps through Mix-free proofs of `Γ` using only binary
disjunction. -/
theorem hubIso_iff_bPath {p q : FPT} (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (mp : fMixes p = 0) (mq : fMixes q = 0)
    (bp : p.Binary) (bq : q.Binary) : HubIso p q ↔ BPath Γ p q := by
  constructor
  · intro iso
    have w := MFPath.bwalk ((hubIso_iff_mfPath hp hq op oq mp mq).mp iso)
    rw [bin_of_binary bp, bin_of_binary bq] at w
    exact w.path hp mp bp
  · intro e
    exact (hubIso_iff_markedEq hp hq op oq).mpr e.sound

/-- **Fixed-target Annals version with only binary disjunction, without Mix.** -/
theorem annalsIso_iff_bPath {p q : FPT} (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (mp : fMixes p = 0) (mq : fMixes q = 0)
    (bp : p.Binary) (bq : q.Binary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      BPath Γ p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (hubIso_iff_bPath hp hq op oq mp mq bp bq)

end PWS.LKStar.Weak.Full
