import ProofsWithoutSyntax.LKStarFIso

/-! # Typed traces and readdressing for the full syntax

`URule.fink` is `URule.ink` with the full contraction typing. A compound
identity paints its two typed η-graphs. These projections are exactly the
conclusion and the lax drawing, so the forest identities of G4 apply.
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

def fsumInk (v w : Ink ι) : Option (Ink ι) :=
  if w.1 = v.1 then some (v.1,merge v.2 w.2) else none

def _root_.PWS.LKStar.Perm.URule.fink (x : Addr) (N : Addr → Option (Ink ι)) :
    URule → Option (Ink ι)
  | .or₀ B => (N (0 :: x)).map (fun v => (disj v.1 B, fork false v.2 empty))
  | .or₁ A => (N (1 :: x)).map (fun v => (disj A v.1, fork false empty v.2))
  | .or₂ => match N (0 :: x), N (1 :: x) with
    | some v, some w => some (disj v.1 w.1, fork false v.2 w.2)
    | _, _ => none
  | .ctr => match N (2 :: x), N (3 :: x) with
    | some v, some w => fsumInk v w
    | _, _ => none

lemma fst_fsumInk (v w : Ink ι) :
    (fsumInk v w).map Prod.fst = if w.1 = v.1 then some v.1 else none := by
  unfold fsumInk; split <;> rfl

lemma fst_fink (r : URule) (x : Addr) (N : Addr → Option (Ink ι)) :
    (r.fink x N).map Prod.fst = r.fseq x (fun z => (N z).map Prod.fst) := by
  cases r with
  | or₀ B => simp [URule.fink, URule.fseq, Option.map_map, Function.comp_def]
  | or₁ A => simp [URule.fink, URule.fseq, Option.map_map, Function.comp_def]
  | or₂ =>
    simp only [URule.fink, URule.fseq]
    cases N (0 :: x) <;> cases N (1 :: x) <;> rfl
  | ctr =>
    simp only [URule.fink, URule.fseq]
    cases N (2 :: x) <;> cases N (3 :: x) <;> simp [fst_fsumInk]

lemma _root_.PWS.LKStar.Perm.URule.fink_congr (r : URule) {x : Addr}
    {N N' : Addr → Option (Ink ι)}
    (h : ∀ d ∈ r.digits, N (d :: x) = N' (d :: x)) : r.fink x N = r.fink x N' := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.fink, h]

lemma _root_.PWS.LKStar.Perm.URule.fink_shift {ι : Type} (r : URule) {x x' : Addr}
    {N N' : Addr → Option (Ink ι)}
    (h : ∀ d ∈ r.digits, N' (d :: x') = N (d :: x)) : r.fink x' N' = r.fink x N := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.fink, h]

lemma snd_fink (r : URule) (x : Addr) (N : Addr → Option (Ink ι))
    (e : r.fink x N ≠ none) :
    (r.fink x N).map Prod.snd = r.graph x (fun z => (N z).map Prod.snd) := by
  cases r with
  | or₀ B => cases k : N (0::x) <;> simp [URule.fink,URule.graph,k]
  | or₁ A => cases k : N (1::x) <;> simp [URule.fink,URule.graph,k]
  | or₂ =>
    cases l : N (0::x) <;> cases k : N (1::x) <;> simp [URule.fink,URule.graph,k,l]
  | ctr =>
    cases l : N (2::x) <;> cases k : N (3::x) <;> simp [URule.fink,URule.graph,k,l] at e ⊢
    unfold fsumInk at e ⊢
    split <;> simp_all

lemma fun_shift_gen {ι : Type} (σ : Addr ≃ Addr) (r : URule) (x : Addr)
    (N : Addr → Option (Ink ι)) (hx : ∀ d, σ (d :: x) = d :: σ x) :
    unOp r (σ x) (r.fink (σ x) (fun w => N (σ.symm w))) (fun w => N (σ.symm w)) =
      fun w => unOp r x (r.fink x N) N (σ.symm w) := by
  rw [r.fink_shift (x := x) (N := N) (fun d _ => by rw [← hx d, Equiv.symm_apply_apply])]
  exact unOp_shift σ r x _ _ hx

def fctrInk (a b : Option (Ink ι)) : Option (Ink ι) :=
  match a, b with
  | some v, some w => fsumInk v w
  | _, _ => none

lemma fink_ctr (x : Addr) (N : Addr → Option (Ink ι)) :
    URule.ctr.fink x N = fctrInk (N (2 :: x)) (N (3 :: x)) := rfl

@[simp] lemma fctrInk_none_left (b : Option (Ink ι)) : fctrInk none b = none := rfl

@[simp] lemma fctrInk_none_right (a : Option (Ink ι)) : fctrInk a none = none := by
  cases a <;> rfl

lemma fctrInk_comm (a b : Option (Ink ι)) : fctrInk a b = fctrInk b a := by
  rcases a with _|⟨A,g⟩ <;> rcases b with _|⟨B,k⟩ <;> try rfl
  by_cases n : B = A
  · subst B
    simp [fctrInk,fsumInk,merge,add_comm]
  simp [fctrInk,fsumInk,n,Ne.symm n]

lemma fctrInk_assoc (a b c : Option (Ink ι)) :
    fctrInk (fctrInk a b) c = fctrInk a (fctrInk b c) := by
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
      simp [fctrInk,fsumInk,merge,add_assoc]
    simp [fctrInk,fsumInk,e]
  by_cases e : C = B
  · subst C
    simp [fctrInk,fsumInk,n]
  simp [fctrInk,fsumInk,n,e]

def paint : (t : FPT) → (t.Wire → ι) → Addr → Option (Ink ι)
  | .ax p q a, f => axOp p q (lit a false,point (f ()) false) (lit a true,point (f ()) true)
  | .ident p q A, f => axOp p q (A, idPos A f) (A.dual, idNeg A f)
  | .un r x t, f => unOp r x (r.fink x (paint t f)) (paint t f)
  | .and x p q, f => andOp x (inkAnd x (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr)))
      (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .mix p q, f => mixOp (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .wk x A t, f => addRoot x (A,empty) (paint t f)
  | .star,_ => fun _ => none
  | .mark _ t,f => paint t f

theorem fst_paint (t : FPT) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.fst = t.concl z := by
  induction t generalizing z with
  | star => rfl
  | mark _ _ ih => exact ih f z
  | ax p q a => simp only [paint, FPT.concl, map_axOp]
  | ident p q A => simp only [paint, FPT.concl, map_axOp]
  | un r x t ih =>
    have h : (fun z => (paint t f z).map Prod.fst) = t.concl := funext (ih f)
    simp only [paint, FPT.concl, map_unOp, fst_fink, h]
  | and x t₁ t₂ ih₁ ih₂ =>
    simp only [paint, FPT.concl, map_andOp, fst_inkAnd, ih₁, ih₂]
  | mix t₁ t₂ ih₁ ih₂ =>
    simp only [paint, FPT.concl, map_mixOp, ih₁, ih₂]
  | wk x A t ih =>
    by_cases e : z = x
    · simp [paint,FPT.concl,addRoot,e]
    simp only [paint,FPT.concl,addRoot,ite_eq_right e]
    exact ih f z

lemma paint_eq_none {t : FPT} {f : t.Wire → ι} {z : Addr} :
    paint t f z = none ↔ t.concl z = none := by
  rw [← fst_paint t f z, Option.map_eq_none_iff]

def PaintEq (t t' : FPT) : Prop :=
  ∃ e : t.Wire ≃ t'.Wire, (∀ (ι : Type) (f : t'.Wire → ι), paint t' f = paint t (f ∘ e)) ∧
    ∀ (ι : Type) (f : t'.Wire → ι), forced t' f = forced t (f ∘ e)

lemma paint_congr {ι : Type} {t : FPT} {f g : t.Wire → ι} (h : ∀ w, f w = g w) :
    paint t f = paint t g := by
  rw [funext h]

theorem snd_paint (h : t.WF) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.snd = lax t f z := by
  induction t generalizing z with
  | ax p q n => simp only [paint,lax,map_axOp]
  | ident p q A => simp only [paint,lax,map_axOp]
  | wk x A t ih =>
    by_cases e : z = x
    · simp [paint,lax,addRoot,e]
    simp only [paint,lax,addRoot,ite_eq_right e]
    exact ih h.1 f z
  | un r x t ih =>
    change t.Wire → ι at f
    have eq : (fun z => (paint t f z).map Prod.snd) = lax t f := funext (ih h.1 f)
    have m : r.fink x (paint t f) ≠ none := by
      intro n
      have e := fst_fink r x (paint t f)
      simp only [fst_paint,n,Option.map_none] at e
      exact h.2.1 e.symm
    simp only [paint,lax,map_unOp,snd_fink _ _ _ m,eq]
  | and x p q l r =>
    simp only [paint,lax,map_andOp,snd_inkAnd,l h.1,r h.2.1]
  | mix p q l r => simp only [paint,lax,map_mixOp,l h.1,r h.2.1]
  | star => rfl
  | mark _ _ ih => exact ih h.1 f z

def FPT.readdress (σ : Addr → Addr) : FPT → FPT
  | .ax p q a => .ax (σ p) (σ q) a
  | .ident p q A => .ident (σ p) (σ q) A
  | .un r x t => .un r (σ x) (t.readdress σ)
  | .and x t₁ t₂ => .and (σ x) (t₁.readdress σ) (t₂.readdress σ)
  | .mix t₁ t₂ => .mix (t₁.readdress σ) (t₂.readdress σ)
  | .wk x A t => .wk (σ x) A (t.readdress σ)
  | .star => .star
  | .mark x t => .mark (σ x) (t.readdress σ)

/-- Readdressing keeps the wires. -/
def FPT.readdressWire (σ : Addr → Addr) : (t : FPT) → (t.readdress σ).Wire ≃ t.Wire
  | .ax _ _ _ => Equiv.refl Unit
  | .ident _ _ A => Equiv.refl (Leaf A)
  | .un _ _ t => FPT.readdressWire σ t
  | .and _ t₁ t₂ => Equiv.sumCongr (FPT.readdressWire σ t₁) (FPT.readdressWire σ t₂)
  | .mix t₁ t₂ => Equiv.sumCongr (FPT.readdressWire σ t₁) (FPT.readdressWire σ t₂)
  | .wk _ _ t => FPT.readdressWire σ t
  | .star => Equiv.refl Empty
  | .mark _ t => FPT.readdressWire σ t

theorem paint_readdress {ι : Type} (σ : Addr ≃ Addr) (t : FPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) :
    paint (t.readdress σ) f =
      fun w => paint t (f ∘ (FPT.readdressWire σ t).symm) (σ.symm w) := by
  induction t with
  | star => rfl
  | mark _ _ ih => exact ih hσ f
  | ax p q a =>
    simp only [FPT.readdress, paint]
    exact axOp_shift σ p q _ _
  | ident p q A =>
    simp only [FPT.readdress, paint]
    exact axOp_shift σ p q _ _
  | un r x t ih =>
    have e := ih (fun y hy => hσ y (.inr hy)) f
    exact (congrArg (fun M => unOp r (σ x) (r.fink (σ x) M) M) e).trans
      (fun_shift_gen σ r x _ (hσ x (.inl rfl)))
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

lemma concl_readdress (σ : Addr ≃ Addr) (t : FPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) (w : Addr) :
    (t.readdress σ).concl w = t.concl (σ.symm w) := by
  rw [← fst_paint (t.readdress σ) (fun _ => ()) w, paint_readdress σ t hσ,
    fst_paint]
lemma wf_readdress (σ : Addr ≃ Addr) (t : FPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) :
    (t.readdress σ).WF ↔ t.WF := by
  induction t with
  | ax p q a => exact σ.injective.ne_iff
  | ident p q A => exact and_congr_right fun _ => σ.injective.ne_iff
  | un r x t ih =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc := funext (concl_readdress σ t (fun y hy => hσ y (.inr hy)))
    simp only [FPT.readdress, FPT.WF, ih (fun y hy => hσ y (.inr hy)), hc, Equiv.symm_apply_apply]
    rw [r.fseq_shift (x := x) (Γ := t.concl) (fun d _ => by simp only [hx'])]
  | and x t₁ t₂ ih₁ ih₂ =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inr (.inl hy))))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr (.inr hy))))
    simp only [FPT.readdress, FPT.WF, ih₁ (fun y hy => hσ y (.inr (.inl hy))),
      ih₂ (fun y hy => hσ y (.inr (.inr hy))), hc₁, hc₂, hx', Equiv.symm_apply_apply, disj_shift]
  | mix t₁ t₂ ih₁ ih₂ =>
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inl hy)))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr hy)))
    simp only [FPT.readdress, FPT.WF, ih₁ (fun y hy => hσ y (.inl hy)),
      ih₂ (fun y hy => hσ y (.inr hy)), hc₁, hc₂, disj_shift]
  | wk x A t ih =>
    simp only [FPT.readdress,FPT.WF,ih hσ,concl_readdress σ t hσ,Equiv.symm_apply_apply]
  | star => rfl
  | mark _ t ih => simp only [FPT.readdress,FPT.WF,ih hσ,concl_readdress σ t hσ,Equiv.symm_apply_apply]

lemma PaintEq.concl {t' : FPT} (h : PaintEq t t') : t'.concl = t.concl := by
  obtain ⟨e, he, _⟩ := h
  funext z
  rw [← fst_paint t' id z, he, fst_paint]

lemma PaintEq.iso (h : PaintEq p q) (hp : p.WF) (hq : q.WF) : Iso p q := by
  have c := h.concl
  obtain ⟨e,l,d⟩ := h
  refine (iso_id c e e.injective ?_ (d _ id)).symm
  funext z
  rw [← snd_paint hq,← snd_paint hp,l]
  rfl

lemma lax_readdress (σ : Addr ≃ Addr) (t : FPT) (hw : t.WF)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) (z : Addr) :
    lax (t.readdress σ) f z = lax t (f ∘ (FPT.readdressWire σ t).symm) (σ.symm z) := by
  rw [← snd_paint ((wf_readdress σ t hσ).mpr hw),paint_readdress σ t hσ,snd_paint hw]

theorem forced_readdress (σ : Addr ≃ Addr) (t : FPT) (hw : t.WF)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) :
    forced (t.readdress σ) f = forced t (f ∘ (FPT.readdressWire σ t).symm) := by
  induction t with
  | star | ax | ident => rfl
  | un _ _ _ ih => exact ih hw.1 (fun y m => hσ y (.inr m)) f
  | wk _ _ _ ih => exact ih hw.1 hσ f
  | mix _ _ l r =>
    exact congrArg₂ (· ∪ ·) (l hw.1 (fun y m => hσ y (.inl m)) (f ∘ Sum.inl))
      (r hw.2.1 (fun y m => hσ y (.inr m)) (f ∘ Sum.inr))
  | and _ _ _ l r =>
    exact congrArg₂ (· ∪ ·)
      (l hw.1 (fun y m => hσ y (.inr (.inl m))) (f ∘ Sum.inl))
      (r hw.2.1 (fun y m => hσ y (.inr (.inr m))) (f ∘ Sum.inr))
  | mark x p ih =>
    change (p.readdress σ).Wire → ι at f
    refine congrArg₂ (· ∪ ·) (ih hw.1 hσ f) ?_
    change {u | u ∈ endsAt (lax (p.readdress σ) f) (σ x)} =
      {u | u ∈ endsAt (lax p (f ∘ (FPT.readdressWire σ p).symm)) x}
    simp only [endsAt,lax_readdress σ p hw.1 hσ,Equiv.symm_apply_apply]
