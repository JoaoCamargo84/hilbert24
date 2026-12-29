import ProofsWithoutSyntax.LKStarG11TopRule

/-! # Collection without the empty proof when ⊤ can be contracted

The port of `LKStarG9LinearSlide`. The dead part beside `ρ` slides to an axiom of `ρ`, whose
ports are contracted with weakened copies. For a truth axiom this contracts ⊤ (`split_one`), which
is the only use of `pol.wide = true`. -/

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

variable {ι κ : Type} {t p q u v w : MPT} {x y z : Addr} {A B : Formula} {r : URule}
  {a b : Part ι} {S : Set Addr} {l : List Addr}

/-- A weakening stack, from its base to its outside. -/
inductive Pads (p : MPT) : MPT → Prop where
  | base : Pads p p
  | wk {x : Addr} {A : Formula} {t : MPT} : Pads p t → Pads p (.wk x A t)

lemma Pads.sub (a : Pads p t) (h : MGood t) (m : p.concl x ≠ none) : t.concl x = p.concl x := by
  induction a with
  | base => rfl
  | @wk z A q _ i =>
    have c := i h.wk
    have n : x ≠ z := by rintro rfl; exact m (c.symm.trans h.1.2)
    simpa [MPT.concl,addRoot,n] using c

lemma Pads.good (a : Pads p t) (h : MGood t) : MGood p := by
  induction a with
  | base => exact h
  | wk _ i => exact i h.wk

lemma Pads.expose (s : Pads p t) (h : MGood t) (n : p.concl x = none)
    (m : t.concl x ≠ none) : ∃ v, Pads p v ∧ FEq t (.wk x ((t.concl x).getD (lit 0 false)) v) := by
  induction s with
  | base => exact (m n).elim
  | @wk y A t d i =>
    by_cases e : x = y
    · subst y
      refine ⟨t,d,?_⟩
      simp only [MPT.concl,addRoot,ite_true,Option.getD_some]
      exact FEq.refl _
    have c : (MPT.wk y A t).concl x = t.concl x := by simp [MPT.concl,addRoot,e]
    obtain ⟨v,l,u⟩ := i h.wk (c ▸ m)
    refine ⟨.wk y A v,.wk l,?_⟩
    rw [c]
    have f := u.wk (x:=y) (A:=A)
    exact f.trans (FEq.single .ww (f.good h))

lemma Pads.unique (a : Pads p t) (b : Pads p q) (ht : MGood t) (hq : MGood q)
    (c : t.concl = q.concl) : FEq t q := by
  induction b generalizing t with
  | base =>
    cases a with
    | base => exact FEq.refl _
    | @wk x A v a =>
      have n : p.concl x ≠ none := by rw [← c]; simp [MPT.concl,addRoot]
      exact (n ((a.sub ht.wk n).symm.trans ht.1.2)).elim
  | @wk x A q b i =>
    have e : t.concl x = some A := by rw [c]; simp [MPT.concl,addRoot]
    have n : p.concl x = none := by
      by_contra m; exact m ((b.sub hq.wk m).symm.trans hq.1.2)
    obtain ⟨v,d,m⟩ := a.expose ht n (by simp [e])
    rw [e,Option.getD_some] at m
    have w := m.good ht
    have f : v.concl = q.concl := by
      funext z
      by_cases l : z = x
      · subst z; exact w.1.2.trans hq.1.2.symm
      simpa [MPT.concl,addRoot,l] using congrFun (m.structural.2.symm.trans c) z
    exact m.trans (i d w.wk hq.wk f).wk

def Normal (t u : MPT) := ∃ v, FEq t v ∧ Pads u v

lemma Normal.refl (t : MPT) : Normal t t := ⟨_,FEq.refl _,.base⟩
lemma Normal.of_eq (e : FEq t p) : Normal t p := ⟨_,e,.base⟩
lemma Normal.pre (e : FEq t p) (n : Normal p q) : Normal t q := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨v,e.trans b,a⟩
lemma Normal.wk (n : Normal t p) : Normal (.wk x A t) p := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨_,b.wk,.wk a⟩

lemma Normal.finish (n : Normal t p) (h : MGood t) (d : Pads p q) (w : MGood q)
    (c : q.concl = t.concl) : FEq t q := by
  obtain ⟨v,b,a⟩ := n
  exact b.trans (a.unique d (b.good h) w (b.structural.2.symm.trans c.symm))

lemma Normal.dead (n : Normal t p) (h : MGood t) (z : p.concl x = none)
    (m : t.concl x ≠ none) :
    ∃ A v, FEq t (.wk x A v) ∧ Pads p v := by
  obtain ⟨v,b,a⟩ := n
  obtain ⟨w,d,e⟩ := a.expose (b.good h) z (by rw [← b.structural.2]; exact m)
  exact ⟨_,w,b.trans e,d⟩
/-- Move every outer weakening through a rule, stopping at its specified base. -/
lemma Pads.through (C : Context) (d : Pads p v) (h : MGood (C.plug v))
    (step : ∀ (u : MPT) (y : Addr) (B : Formula), Pads p u → MGood (C.plug (.wk y B u)) →
      FRule (C.plug (.wk y B u)) (.wk y B (C.plug u)))
    (done : MGood (C.plug p) → Normal (C.plug p) t) : Normal (C.plug v) t := by
  induction d with
  | base => exact done h
  | wk d ih =>
    have e := FEq.single (step _ _ _ d h) h
    exact Normal.pre e (ih (e.good h).wk).wk

lemma Pads.no_wk (d : Pads p v) (h : MGood (.wk y B v)) (l : p.concl x ≠ none) : y ≠ x := by
  rintro rfl
  exact l ((d.sub h.wk l).symm.trans h.1.2)

lemma Pads.rename (σ : Addr → Addr) (a : Pads p v) :
    Pads (p.readdress σ) (v.readdress σ) := by
  induction a with
  | base => exact .base
  | wk _ ih => exact .wk ih


/-- A weakening below a stack may be moved to its base. -/
lemma swap_in (l : Pads p v) (h : MGood (.wk y A v)) :
    ∃ w, FEq (.wk y A v) w ∧ Pads (.wk y A p) w := by
  induction l with
  | base => exact ⟨_, FEq.refl _, .base⟩
  | @wk x B t l ih =>
    have m := FEq.single (.ww (x := x) (y := y) (A := B) (B := A) (p := t)) h
    obtain ⟨w, e, k⟩ := ih (m.good h).wk
    exact ⟨_, m.trans e.wk, .wk k⟩

/-! ## Dead subproofs and their removal -/

lemma single_layer (C : Context) (d : Pads p v) (h : MGood (C.plug v))
    (step : ∀ (u : MPT) (y : Addr) (B : Formula), Pads p u → MGood (C.plug (.wk y B u)) →
      FRule (C.plug (.wk y B u)) (.wk y B (C.plug u))) : Normal (C.plug v) (C.plug p) :=
  d.through C h step (fun _ => .refl _)

lemma Pads.append (d : Pads p u) (e : Pads u v) : Pads p v := by
  induction e with
  | base => exact d
  | wk _ ih => exact .wk ih

lemma Normal.trans (n : Normal t p) (d : Pads q p) : Normal t q := by
  obtain ⟨v, e, l⟩ := n
  exact ⟨v, e, d.append l⟩

lemma Normal.under_wk (n : Normal t p) : Normal (.wk x A t) (.wk x A p) → Normal (.wk x A t) p :=
  fun _ => n.wk

/-- O2 on a stack whose base does not have the discarded copy. -/
lemma pads_copy {c d : ℕ} (b : Copies d c) (h : MGood (.un .ctr x v)) (l : Pads u v)
    (e : u.concl (d::x) = none) : Normal (.un .ctr x v) (u.readdress (dropCopy x c)) := by
  obtain ⟨w, k, f⟩ := l.expose h.un e
    (URule.input_ne_none h.1.2.1 (by rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [URule.digits]))
  have m := f.un (r := .ctr) (x := x)
  exact ⟨_, m.trans (FEq.single (.o2 b) (m.good h)), k.rename _⟩

/-- Two fresh literals turn the dead `t` into weakenings over a marked axiom. -/
def Supply (t : MPT) : Prop := ∀ (a b : Addr) (n : ℕ),
  MGood (.wk a (.lit n false) (.wk b (.lit n true) t)) →
    Normal (.wk a (.lit n false) (.wk b (.lit n true) t)) (dax a b n)

/-- A fresh ⊤ turns the dead `t` into weakenings over a marked truth axiom. -/
def SupplyT (t : MPT) : Prop := ∀ a : Addr, MGood (.wk a .top t) → Normal (.wk a .top t) (dt a)

/-- The substitute for a reduction to `∗`. -/
def Zero (t : MPT) : Prop :=
  (∀ y, t.concl y ≠ none → FEq t (.mark y t)) ∧ Supply t ∧ SupplyT t

lemma Zero.pre (e : FEq t p) (g : MGood t) (n : Zero p) : Zero t := by
  refine ⟨fun y m => ?_, fun a b n' h => ?_, fun a h => ?_⟩
  · exact (e.trans (n.1 y (by rwa [← e.structural.2]))).trans e.symm.mark
  · have k := (e.wk (x := b) (A := .lit n' true)).wk (x := a) (A := .lit n' false)
    exact .pre k (n.2.1 a b n' (k.good h))
  · have k := e.wk (x := a) (A := .top)
    exact .pre k (n.2.2 a (k.good h))

/-- Two copies of the ports of an axiom, one of them weakened. -/
lemma split_ax {a b : Addr} {n : ℕ} (h : MGood (.ax a b n)) :
    MGood (.un .ctr a (.un .ctr b (.wk (3::a) (.lit n false) (.wk (3::b) (.lit n true)
      (.ax (2::a) (2::b) n))))) ∧
    FEq (.un .ctr a (.un .ctr b (.wk (3::a) (.lit n false) (.wk (3::b) (.lit n true)
      (.ax (2::a) (2::b) n))))) (.ax a b n) := by
  have ne : a ≠ b := h.1
  have ha : (MPT.ax a b n).concl a ≠ none := by simp [MPT.concl, axOp]
  have hb : (MPT.ax a b n).concl b ≠ none := by simp [MPT.concl, axOp, ne.symm]
  have nab : ¬ a <:+ b := fun e => ne (h.2 a b ha hb e)
  have nba : ¬ b <:+ a := fun e => ne (h.2 b a hb ha e).symm
  have ca (c : ℕ) : b ≠ c::a := fun e => nab (e ▸ List.suffix_cons c a)
  have cb (c : ℕ) : a ≠ c::b := fun e => nba (e ▸ List.suffix_cons c b)
  have s (c : ℕ) : c::a ≠ a := by simp
  have s' (c : ℕ) : c::b ≠ b := by simp
  have cc (c d : ℕ) : c::a ≠ d::b := fun e => ne (List.cons.inj e).2
  have g : MGood (.un .ctr a (.un .ctr b (.wk (3::a) (.lit n false) (.wk (3::b) (.lit n true)
      (.ax (2::a) (2::b) n))))) := by
    have e : (MPT.un .ctr a (.un .ctr b (.wk (3::a) (.lit n false) (.wk (3::b) (.lit n true)
      (.ax (2::a) (2::b) n))))).concl = (MPT.ax a b n).concl := by
      funext z
      by_cases za : z = a
      · subst za
        simp [MPT.concl, unOp, URule.digits, URule.seq, addRoot, axOp, contractible, cb, s, cc,
          (cc _ _).symm, ne, (ca _).symm]
      by_cases zb : z = b
      · subst zb
        simp [MPT.concl, unOp, URule.digits, URule.seq, addRoot, axOp, contractible, ca, s', cc,
          (cc _ _).symm, ne.symm]
      by_cases z2 : z = 2::a <;> by_cases z3 : z = 3::a <;> by_cases w2 : z = 2::b <;>
        by_cases w3 : z = 3::b <;>
        simp_all [MPT.concl, unOp, URule.digits, URule.seq, addRoot, axOp]
    refine ⟨?_, by rw [e]; exact h.2⟩
    simp [MPT.WF, MPT.concl, unOp, URule.digits, URule.seq, addRoot, axOp, contractible, cb, ca, s,
      s', cc, (cc _ _).symm, ne, ne.symm, (ca _).symm, fun c => (ca c).symm, fun c => (s c).symm, fun c => (s' c).symm]
  refine ⟨g, ?_⟩
  have m₁ : FEq (.un .ctr b (.wk (3::a) (.lit n false) (.wk (3::b) (.lit n true)
      (.ax (2::a) (2::b) n)))) (.wk (3::a) (.lit n false) (.un .ctr b (.wk (3::b) (.lit n true)
      (.ax (2::a) (2::b) n)))) :=
    FEq.single (.wun (by simp [Inputs, URule.digits, cc])) g.un
  have g₁ := m₁.un (r := .ctr) (x := a) |>.good g
  have m₂ := FEq.single (.o2 (.inr ⟨rfl, rfl⟩)) g₁.un.wk
  have r₂ : (MPT.ax (2::a) (2::b) n).readdress (dropCopy b 2) = .ax (2::a) b n := by
    have : ¬ b <:+ 2::a := fun e => (List.suffix_cons_iff.mp e).elim (ca 2) nba
    simp only [MPT.readdress, drop_out this, show dropCopy b 2 (2::b) = b from drop_append b 2 []]
  rw [r₂] at m₂
  have M₂ := (m₂.wk (x := 3::a) (A := .lit n false)).un (r := .ctr) (x := a)
  have g₂ := M₂.good g₁
  have m₃ := FEq.single (.o2 (.inr ⟨rfl, rfl⟩)) g₂
  have r₃ : (MPT.ax (2::a) b n).readdress (dropCopy a 2) = .ax a b n := by
    simp only [MPT.readdress, drop_out nab, show dropCopy a 2 (2::a) = a from drop_append a 2 []]
  rw [r₃] at m₃
  exact ((m₁.un).trans M₂).trans m₃

/-- Two copies of a truth axiom, one of them weakened. This needs the contraction of ⊤. -/
lemma split_one (wid : pol.wide = true) {a : Addr} (h : MGood (.one a)) :
    MGood (.un .ctr a (.wk (3::a) .top (.one (2::a)))) ∧
    FEq (.un .ctr a (.wk (3::a) .top (.one (2::a)))) (.one a) := by
  have s (c : ℕ) : c::a ≠ a := by simp
  have g : MGood (.un .ctr a (.wk (3::a) .top (.one (2::a)))) := by
    have e : (MPT.un .ctr a (.wk (3::a) .top (.one (2::a)))).concl = (MPT.one a).concl := by
      funext z
      by_cases za : z = a
      · subst za
        simp [MPT.concl, unOp, URule.digits, URule.seq, addRoot, oneOp, contractible, wid]
      by_cases z2 : z = 2::a <;> by_cases z3 : z = 3::a <;>
        simp_all [MPT.concl, unOp, URule.digits, URule.seq, addRoot, oneOp]
    refine ⟨?_, by rw [e]; exact h.2⟩
    simp [MPT.WF, MPT.concl, unOp, URule.digits, URule.seq, addRoot, oneOp, contractible, wid, s,
      fun c => (s c).symm]
  refine ⟨g, ?_⟩
  have m := FEq.single (.o2 (.inr ⟨rfl, rfl⟩)) g
  rwa [show (MPT.one (2::a)).readdress (dropCopy a 2) = .one a by
    simp only [MPT.readdress, show dropCopy a 2 (2::a) = a from drop_append a 2 []]] at m

/-- A context operation that commutes with every rule above it. -/
structure Slider (F : MPT → MPT) : Prop where
  good : ∀ {t}, MGood (F t) → MGood t
  map : ∀ {t t'}, FEq t t' → FEq (F t) (F t')
  wk : ∀ {y A t}, MGood (F (.wk y A t)) → FEq (F (.wk y A t)) (.wk y A (F t))
  un : ∀ {r y t}, MGood (F (.un r y t)) → FEq (F (.un r y t)) (.un r y (F t))
  mark : ∀ {y t}, MGood (F (.mark y t)) → FEq (F (.mark y t)) (.mark y (F t))
  mix : ∀ {t s}, MGood (F (.mix t s)) → FEq (F (.mix t s)) (.mix (F t) s)
  and : ∀ {y t s}, MGood (F (.and y t s)) → FEq (F (.and y t s)) (.and y (F t) s)
  /-- Two weakened literals beside the operation are used by its dead part. -/
  base : ∀ {a b n ρ}, MGood (.wk a (.lit n false) (.wk b (.lit n true) (F ρ))) →
    Normal (.wk a (.lit n false) (.wk b (.lit n true) (F ρ))) ρ
  /-- So is a weakened ⊤. -/
  baseT : ∀ {a ρ}, MGood (.wk a .top (F ρ)) → Normal (.wk a .top (F ρ)) ρ

/-- **The dead part beside `ρ` is replaced by weakenings.** -/
theorem leaf_slide (wid : pol.wide = true) {F : MPT → MPT} (s : Slider F) {ρ : MPT} (o : ρ.StarFree) (h : MGood (F ρ)) :
    Normal (F ρ) ρ := by
  induction ρ with
  | star => exact o.elim
  | one a =>
    obtain ⟨-, e⟩ := split_one wid (s.good h)
    have E := s.map e.symm
    have g := E.good h
    apply Normal.pre E
    have m₁ := s.un g
    have g₁ := m₁.good g
    have m₂ := s.wk g₁.un
    have g₂ := m₂.good g₁.un
    have M := m₁.trans m₂.un
    have G := M.good g
    apply Normal.pre M
    obtain ⟨v, e₅, l⟩ := s.baseT g₂
    have M₅ := e₅.un (r := .ctr) (x := a)
    have g₅ := M₅.good G
    apply Normal.pre M₅
    have k := pads_copy (c := 2) (d := 3) (.inr ⟨rfl, rfl⟩) g₅ l (by simp [MPT.concl, oneOp])
    rwa [show (MPT.one (2::a)).readdress (dropCopy a 2) = .one a by
      simp only [MPT.readdress, show dropCopy a 2 (2::a) = a from drop_append a 2 []]] at k
  | ax a b n =>
    obtain ⟨-, e⟩ := split_ax (s.good h)
    have E := s.map e.symm
    have g := E.good h
    apply Normal.pre E
    have m₁ := s.un g
    have g₁ := m₁.good g
    have m₂ := s.un g₁.un
    have g₂ := m₂.good g₁.un
    have m₃ := s.wk g₂.un
    have g₃ := m₃.good g₂.un
    have m₄ := (s.wk g₃.wk).wk (x := 3::a) (A := .lit n false)
    have g₄ := m₄.good g₃
    have M := m₁.trans ((m₂.trans ((m₃.trans m₄).un)).un)
    have G := M.good g
    apply Normal.pre M
    obtain ⟨v, e₅, l⟩ := s.base g₄
    have M₅ := (e₅.un (r := .ctr) (x := b)).un (r := .ctr) (x := a)
    have g₅ := M₅.good G
    apply Normal.pre M₅
    have hg := s.good h
    have ne : a ≠ b := hg.1
    have ha : (MPT.ax a b n).concl a ≠ none := by simp [MPT.concl, axOp]
    have hb : (MPT.ax a b n).concl b ≠ none := by simp [MPT.concl, axOp, ne.symm]
    have nab : ¬ a <:+ b := fun e => ne (hg.2 a b ha hb e)
    have nba : ¬ b <:+ a := fun e => ne (hg.2 b a hb ha e).symm
    have x₁ : ¬ b <:+ 2::a := fun e => (List.suffix_cons_iff.mp e).elim
      (fun e => nab (e ▸ List.suffix_cons 2 a)) nba
    obtain ⟨w, e₆, l₆⟩ := pads_copy (c := 2) (d := 3) (.inr ⟨rfl, rfl⟩) g₅.un l
      (by simp [MPT.concl, axOp, ne.symm])
    rw [show (MPT.ax (2::a) (2::b) n).readdress (dropCopy b 2) = .ax (2::a) b n by
      simp only [MPT.readdress, drop_out x₁, show dropCopy b 2 (2::b) = b from drop_append b 2 []]]
      at l₆
    have M₆ := e₆.un (r := .ctr) (x := a)
    apply Normal.pre M₆
    have k := pads_copy (c := 2) (d := 3) (.inr ⟨rfl, rfl⟩) (M₆.good g₅) l₆
      (by
        have : (3::a : Addr) ≠ b := fun e => nab (e ▸ List.suffix_cons 3 a)
        simp [MPT.concl, axOp, this])
    rwa [show (MPT.ax (2::a) b n).readdress (dropCopy a 2) = .ax a b n by
      simp only [MPT.readdress, drop_out nab, show dropCopy a 2 (2::a) = a from drop_append a 2 []]]
      at k
  | wk y A t ih =>
    have m := s.wk h
    have g := m.good h
    obtain ⟨v, e, l⟩ := ih o g.wk
    have M := m.trans e.wk
    -- keep the weakening at `y` in the base
    have gv := M.good h
    obtain ⟨w, e', l'⟩ := swap_in l gv
    exact ⟨w, M.trans e', l'⟩
  | un r y t ih =>
    have m := s.un h
    have g := m.good h
    obtain ⟨v, e, l⟩ := ih o g.un
    have M := m.trans e.un
    have ht := (s.good h)
    apply Normal.pre M
    exact single_layer (.un r y .hole) l (M.good h) (fun u z B k w =>
      .wun (fun b => k.no_wk w.un (URule.input_ne_none ht.1.2.1 b) rfl))
  | mark y t ih =>
    have m := s.mark h
    have g := m.good h
    obtain ⟨v, e, l⟩ := ih o g.mark
    have M := m.trans e.mark
    have ht := (s.good h)
    apply Normal.pre M
    exact single_layer (.mark y .hole) l (M.good h) (fun u z B k w =>
      .m2wk (Ne.symm (k.no_wk w.mark ht.1.2)))
  | mix t t' ih _ =>
    have m := s.mix h
    have g := m.good h
    obtain ⟨v, e, l⟩ := ih o.1 g.mix.1
    have M := m.trans e.mixL
    apply Normal.pre M
    exact single_layer (.mixL .hole t') l (M.good h) (fun _ _ _ _ _ => .wmixL)
  | and y t t' ih _ =>
    have m := s.and h
    have g := m.good h
    obtain ⟨v, e, l⟩ := ih o.1 g.and.1
    have M := m.trans e.andL
    have ht := (s.good h)
    apply Normal.pre M
    exact single_layer (.andL y .hole t') l (M.good h) (fun _ _ _ k w =>
      .wandL (k.no_wk w.and.1 ht.1.2.2.1))

end PWS.LKStar.Units.Structural.Weak.Marked.Free
