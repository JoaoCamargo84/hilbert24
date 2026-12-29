import ProofsWithoutSyntax.LKStarWCollect

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-! Typed traces for the rotation proofs. The two projections are exactly
the conclusion and the lax graph. This makes the G4 forest identities
applicable even at a weakened slot. -/

abbrev Ink (ι : Type) := Formula × Graph ι

def sumInk (v w : Ink ι) : Option (Ink ι) :=
  if w.1 = v.1 ∧ contractible v.1 then some (v.1,merge v.2 w.2) else none

def combineInk (v w : Ink ι) : Ink ι := (.conj v.1 w.1,fork true v.2 w.2)

def _root_.PWS.LKStar.Perm.URule.ink (x : Addr) (N : Addr → Option (Ink ι)) :
    URule → Option (Ink ι)
  | .or₀ B => (N (0 :: x)).map (fun v => (disj v.1 B, fork false v.2 empty))
  | .or₁ A => (N (1 :: x)).map (fun v => (disj A v.1, fork false empty v.2))
  | .or₂ => match N (0 :: x), N (1 :: x) with
    | some v, some w => some (disj v.1 w.1, fork false v.2 w.2)
    | _, _ => none
  | .ctr => match N (2 :: x), N (3 :: x) with
    | some v, some w => sumInk v w
    | _, _ => none

def inkAnd (x : Addr) (L R : Addr → Option (Ink ι)) := andV combineInk x L R

def paint : (t : WPT) → (t.Wire → ι) → Addr → Option (Ink ι)
  | .ax p q a, f => axOp p q (lit a false,point (f ()) false) (lit a true,point (f ()) true)
  | .un r x t, f => unOp r x (r.ink x (paint t f)) (paint t f)
  | .and x p q, f => andOp x (inkAnd x (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr)))
      (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .mix p q, f => mixOp (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .wk x A t, f => addRoot x (A,empty) (paint t f)

lemma fst_sumInk (v w : Ink ι) :
    (sumInk v w).map Prod.fst =
      if w.1 = v.1 ∧ contractible v.1 = true then some v.1 else none := by
  unfold sumInk; split <;> rfl


lemma fst_ink (r : URule) (x : Addr) (N : Addr → Option (Ink ι)) :
    (r.ink x N).map Prod.fst = r.seq x (fun z => (N z).map Prod.fst) := by
  cases r with
  | or₀ B => simp [URule.ink, URule.seq, Option.map_map, Function.comp_def]
  | or₁ A => simp [URule.ink, URule.seq, Option.map_map, Function.comp_def]
  | or₂ =>
    simp only [URule.ink, URule.seq]
    cases N (0 :: x) <;> cases N (1 :: x) <;> rfl
  | ctr =>
    simp only [URule.ink, URule.seq]
    cases N (2 :: x) <;> cases N (3 :: x) <;> simp [fst_sumInk]

lemma fst_inkAnd (x : Addr) (L R : Addr → Option (Ink ι)) :
    (inkAnd x L R).map Prod.fst =
      andSeq x (fun z => (L z).map Prod.fst) (fun z => (R z).map Prod.fst) := by
  simp only [inkAnd, andSeq, andV]
  cases L (0 :: x) <;> cases R (1 :: x) <;> rfl
theorem fst_paint (t : WPT) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.fst = t.concl z := by
  induction t generalizing z with
  | ax p q a => simp only [paint, WPT.concl, map_axOp]
  | un r x t ih =>
    have h : (fun z => (paint t f z).map Prod.fst) = t.concl := funext (ih f)
    simp only [paint, WPT.concl, map_unOp, fst_ink, h]
  | and x t₁ t₂ ih₁ ih₂ =>
    simp only [paint, WPT.concl, map_andOp, fst_inkAnd, ih₁, ih₂]
  | mix t₁ t₂ ih₁ ih₂ =>
    simp only [paint, WPT.concl, map_mixOp, ih₁, ih₂]
  | wk x A t ih =>
    by_cases e : z = x
    · simp [paint,WPT.concl,addRoot,e]
    simp only [paint,WPT.concl,addRoot,ite_eq_right e]
    exact ih f z

lemma paint_eq_none {t : WPT} {f : t.Wire → ι} {z : Addr} :
    paint t f z = none ↔ t.concl z = none := by
  rw [← fst_paint t f z, Option.map_eq_none_iff]
lemma _root_.PWS.LKStar.Perm.URule.ink_congr (r : URule) {x : Addr} {N N' : Addr → Option (Ink ι)}
    (h : ∀ d ∈ r.digits, N (d :: x) = N' (d :: x)) : r.ink x N = r.ink x N' := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.ink, h]
def PaintEq (t t' : WPT) : Prop :=
  ∃ e : t.Wire ≃ t'.Wire, ∀ (ι : Type) (f : t'.Wire → ι), paint t' f = paint t (f ∘ e)
lemma _root_.PWS.LKStar.Perm.URule.ink_shift {ι : Type} (r : URule) {x x' : Addr} {N N' : Addr → Option (Ink ι)}
    (h : ∀ d ∈ r.digits, N' (d :: x') = N (d :: x)) : r.ink x' N' = r.ink x N := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.ink, h]
lemma paint_congr {ι : Type} {t : WPT} {f g : t.Wire → ι} (h : ∀ w, f w = g w) :
    paint t f = paint t g := by
  rw [funext h]


lemma snd_ink (r : URule) (x : Addr) (N : Addr → Option (Ink ι))
    (e : r.ink x N ≠ none) :
    (r.ink x N).map Prod.snd = r.graph x (fun z => (N z).map Prod.snd) := by
  cases r with
  | or₀ B => cases k : N (0::x) <;> simp [URule.ink,URule.graph,k]
  | or₁ A => cases k : N (1::x) <;> simp [URule.ink,URule.graph,k]
  | or₂ =>
    cases l : N (0::x) <;> cases k : N (1::x) <;> simp [URule.ink,URule.graph,k,l]
  | ctr =>
    cases l : N (2::x) <;> cases k : N (3::x) <;> simp [URule.ink,URule.graph,k,l] at e ⊢
    unfold sumInk at e ⊢
    split <;> simp_all

lemma snd_inkAnd (x : Addr) (L R : Addr → Option (Ink ι)) :
    (inkAnd x L R).map Prod.snd =
      andV (fork true) x (fun z => (L z).map Prod.snd) (fun z => (R z).map Prod.snd) := by
  simp only [inkAnd,andV]
  cases L (0::x) <;> cases R (1::x) <;> rfl

theorem snd_paint (h : t.WF) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.snd = lax t f z := by
  induction t generalizing z with
  | ax p q n => simp only [paint,lax,map_axOp]
  | wk x A t ih =>
    by_cases e : z = x
    · simp [paint,lax,addRoot,e]
    simp only [paint,lax,addRoot,ite_eq_right e]
    exact ih h.1 f z
  | un r x t ih =>
    change t.Wire → ι at f
    have eq : (fun z => (paint t f z).map Prod.snd) = lax t f := funext (ih h.1 f)
    have m : r.ink x (paint t f) ≠ none := by
      intro n
      have e := fst_ink r x (paint t f)
      simp only [fst_paint,n,Option.map_none] at e
      exact h.2.1 e.symm
    simp only [paint,lax,map_unOp,snd_ink _ _ _ m,eq]
  | and x p q l r =>
    simp only [paint,lax,map_andOp,snd_inkAnd,l h.1,r h.2.1]
  | mix p q l r => simp only [paint,lax,map_mixOp,l h.1,r h.2.1]

def WPT.readdress (σ : Addr → Addr) : WPT → WPT
  | .ax p q a => .ax (σ p) (σ q) a
  | .un r x t => .un r (σ x) (t.readdress σ)
  | .and x t₁ t₂ => .and (σ x) (t₁.readdress σ) (t₂.readdress σ)
  | .mix t₁ t₂ => .mix (t₁.readdress σ) (t₂.readdress σ)
  | .wk x A t => .wk (σ x) A (t.readdress σ)

/-- Readdressing keeps the wires. -/
def WPT.readdressWire (σ : Addr → Addr) : (t : WPT) → (t.readdress σ).Wire ≃ t.Wire
  | .ax _ _ _ => Equiv.refl Unit
  | .un _ _ t => WPT.readdressWire σ t
  | .and _ t₁ t₂ => Equiv.sumCongr (WPT.readdressWire σ t₁) (WPT.readdressWire σ t₂)
  | .mix t₁ t₂ => Equiv.sumCongr (WPT.readdressWire σ t₁) (WPT.readdressWire σ t₂)
  | .wk _ _ t => WPT.readdressWire σ t

lemma un_shift_gen {ι : Type} (σ : Addr ≃ Addr) (r : URule) (x : Addr)
    (N : Addr → Option (Ink ι)) (hx : ∀ d, σ (d :: x) = d :: σ x) :
    unOp r (σ x) (r.ink (σ x) (fun w => N (σ.symm w))) (fun w => N (σ.symm w)) =
      fun w => unOp r x (r.ink x N) N (σ.symm w) := by
  rw [r.ink_shift (x := x) (N := N) (fun d _ => by rw [← hx d, Equiv.symm_apply_apply])]
  exact unOp_shift σ r x _ _ hx

lemma and_shift_gen {ι : Type} (σ : Addr ≃ Addr) (x : Addr) (N₁ N₂ : Addr → Option (Ink ι))
    (hx : ∀ d, σ (d :: x) = d :: σ x) :
    andOp (σ x) (inkAnd (σ x) (fun w => N₁ (σ.symm w)) (fun w => N₂ (σ.symm w)))
        (fun w => N₁ (σ.symm w)) (fun w => N₂ (σ.symm w)) =
      fun w => andOp x (inkAnd x N₁ N₂) N₁ N₂ (σ.symm w) := by
  rw [inkAnd, inkAnd, andV_shift (x := x) combineInk (L := N₁) (R := N₂)
    (by rw [← hx, Equiv.symm_apply_apply]) (by rw [← hx, Equiv.symm_apply_apply])]
  exact andOp_shift σ x _ _ _ hx

/-- Readdressing preserves the typed trace. -/
theorem paint_readdress {ι : Type} (σ : Addr ≃ Addr) (t : WPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) :
    paint (t.readdress σ) f =
      fun w => paint t (f ∘ (WPT.readdressWire σ t).symm) (σ.symm w) := by
  induction t with
  | ax p q a =>
    simp only [WPT.readdress, paint]
    exact axOp_shift σ p q _ _
  | un r x t ih =>
    have e := ih (fun y hy => hσ y (.inr hy)) f
    exact (congrArg (fun M => unOp r (σ x) (r.ink (σ x) M) M) e).trans
      (un_shift_gen σ r x _ (hσ x (.inl rfl)))
  | and x t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun y hy => hσ y (.inr (.inl hy))) (f ∘ Sum.inl)
    have e₂ := ih₂ (fun y hy => hσ y (.inr (.inr hy))) (f ∘ Sum.inr)
    exact (congrArg₂ (fun M₁ M₂ => andOp (σ x) (inkAnd (σ x) M₁ M₂) M₁ M₂) e₁ e₂).trans
      (and_shift_gen σ x _ _ (hσ x (.inl rfl)))
  | mix t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun y hy => hσ y (.inl hy)) (f ∘ Sum.inl)
    have e₂ := ih₂ (fun y hy => hσ y (.inr hy)) (f ∘ Sum.inr)
    exact congrArg₂ (fun M₁ M₂ => mixOp M₁ M₂) e₁ e₂
  | wk x A t ih =>
    have e := ih hσ f
    refine (congrArg (addRoot (σ x) (A,empty)) e).trans ?_
    funext z
    simp only [addRoot,← Equiv.symm_apply_eq]
    rfl

lemma concl_readdress (σ : Addr ≃ Addr) (t : WPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) (w : Addr) :
    (t.readdress σ).concl w = t.concl (σ.symm w) := by
  rw [← fst_paint (t.readdress σ) (fun _ => ()) w, paint_readdress σ t hσ,
    fst_paint]
lemma wf_readdress (σ : Addr ≃ Addr) (t : WPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) :
    (t.readdress σ).WF ↔ t.WF := by
  induction t with
  | ax p q a => exact σ.injective.ne_iff
  | un r x t ih =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc := funext (concl_readdress σ t (fun y hy => hσ y (.inr hy)))
    simp only [WPT.readdress, WPT.WF, ih (fun y hy => hσ y (.inr hy)), hc, Equiv.symm_apply_apply]
    rw [r.seq_shift (x := x) (Γ := t.concl) (fun d _ => by simp only [hx'])]
  | and x t₁ t₂ ih₁ ih₂ =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inr (.inl hy))))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr (.inr hy))))
    simp only [WPT.readdress, WPT.WF, ih₁ (fun y hy => hσ y (.inr (.inl hy))),
      ih₂ (fun y hy => hσ y (.inr (.inr hy))), hc₁, hc₂, hx', Equiv.symm_apply_apply, disj_shift]
  | mix t₁ t₂ ih₁ ih₂ =>
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inl hy)))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr hy)))
    simp only [WPT.readdress, WPT.WF, ih₁ (fun y hy => hσ y (.inl hy)),
      ih₂ (fun y hy => hσ y (.inr hy)), hc₁, hc₂, disj_shift]
  | wk x A t ih =>
    simp only [WPT.readdress,WPT.WF,ih hσ,concl_readdress σ t hσ,Equiv.symm_apply_apply]

def ctrInk (a b : Option (Ink ι)) : Option (Ink ι) :=
  match a, b with
  | some v, some w => sumInk v w
  | _, _ => none

lemma ink_ctr (x : Addr) (N : Addr → Option (Ink ι)) :
    URule.ctr.ink x N = ctrInk (N (2 :: x)) (N (3 :: x)) := rfl

@[simp] lemma ctrInk_none_left (b : Option (Ink ι)) : ctrInk none b = none := rfl

@[simp] lemma ctrInk_none_right (a : Option (Ink ι)) : ctrInk a none = none := by
  cases a <;> rfl

lemma ctrInk_comm (a b : Option (Ink ι)) : ctrInk a b = ctrInk b a := by
  rcases a with _|⟨A,g⟩ <;> rcases b with _|⟨B,k⟩ <;> try rfl
  by_cases n : B = A
  · subst B
    simp [ctrInk,sumInk,merge,add_comm]
  simp [ctrInk,sumInk,n,Ne.symm n]

lemma ctrInk_assoc (a b c : Option (Ink ι)) :
    ctrInk (ctrInk a b) c = ctrInk a (ctrInk b c) := by
  rcases a with _|⟨A,g⟩
  · simp
  rcases b with _|⟨B,k⟩
  · simp
  rcases c with _|⟨C,m⟩
  · simp
  by_cases n : B = A
  · subst B
    by_cases e : C = A
    · subst C
      cases h : contractible A <;> simp [ctrInk,sumInk,h,merge,add_assoc]
    cases h : contractible A <;> simp [ctrInk,sumInk,h,e]
  by_cases e : C = B
  · subst C
    cases h : contractible B <;> simp [ctrInk,sumInk,n,h]
  simp [ctrInk,sumInk,n,e]

lemma PaintEq.concl {t' : WPT} (h : PaintEq t t') : t'.concl = t.concl := by
  obtain ⟨e, he⟩ := h
  funext z
  rw [← fst_paint t' id z, he, fst_paint]

lemma PaintEq.lax_eq (h : PaintEq p q) (hp : p.WF) (hq : q.WF) :
    ∃ e : p.Wire ≃ q.Wire, ∀ (ι : Type) (f : q.Wire → ι), lax q f = lax p (f ∘ e) := by
  obtain ⟨e,l⟩ := h
  refine ⟨e,fun ι f => ?_⟩
  funext z
  rw [← snd_paint hq,← snd_paint hp,l]
