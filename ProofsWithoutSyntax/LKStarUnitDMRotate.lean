import ProofsWithoutSyntax.LKStarUnitDMContext

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

def paint : (t : MPT) → (t.Wire → ι) → Addr → Option (Ink ι)
  | .one p, f => oneOp p (top, point (f ()) false)
  | .ax p q a, f => axOp p q (lit a false,point (f ()) false) (lit a true,point (f ()) true)
  | .un r x t, f => unOp r x (r.ink x (paint t f)) (paint t f)
  | .and x p q, f => andOp x (inkAnd x (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr)))
      (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .mix p q, f => mixOp (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .wk x A t, f => addRoot x (A,empty) (paint t f)
  | .star,_ => fun _ => none
  | .mark _ t,f => paint t f

theorem fst_paint (t : MPT) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.fst = t.concl z := by
  induction t generalizing z with
  | star => rfl
  | mark _ _ ih => exact ih f z
  | one p => simp only [paint, MPT.concl, oneOp]; split <;> rfl
  | ax p q a => simp only [paint, MPT.concl, map_axOp]
  | un r x t ih =>
    have h : (fun z => (paint t f z).map Prod.fst) = t.concl := funext (ih f)
    simp only [paint, MPT.concl, map_unOp, fst_ink, h]
  | and x t₁ t₂ ih₁ ih₂ =>
    simp only [paint, MPT.concl, map_andOp, fst_inkAnd, ih₁, ih₂]
  | mix t₁ t₂ ih₁ ih₂ =>
    simp only [paint, MPT.concl, map_mixOp, ih₁, ih₂]
  | wk x A t ih =>
    by_cases e : z = x
    · simp [paint,MPT.concl,addRoot,e]
    simp only [paint,MPT.concl,addRoot,ite_eq_right e]
    exact ih f z

lemma paint_eq_none {t : MPT} {f : t.Wire → ι} {z : Addr} :
    paint t f z = none ↔ t.concl z = none := by
  rw [← fst_paint t f z, Option.map_eq_none_iff]

def PaintEq (t t' : MPT) : Prop :=
  ∃ e : t.Wire ≃ t'.Wire, (∀ (ι : Type) (f : t'.Wire → ι), paint t' f = paint t (f ∘ e)) ∧
    ∀ (ι : Type) (f : t'.Wire → ι), forced t' f = forced t (f ∘ e)

lemma paint_congr {ι : Type} {t : MPT} {f g : t.Wire → ι} (h : ∀ w, f w = g w) :
    paint t f = paint t g := by
  rw [funext h]

theorem snd_paint (h : t.WF) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.snd = lax t f z := by
  induction t generalizing z with
  | one p => simp only [paint, lax, oneOp]; split <;> rfl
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
  | star => rfl
  | mark _ _ ih => exact ih h.1 f z

def MPT.readdress (σ : Addr → Addr) : MPT → MPT
  | .one p => .one (σ p)
  | .ax p q a => .ax (σ p) (σ q) a
  | .un r x t => .un r (σ x) (t.readdress σ)
  | .and x t₁ t₂ => .and (σ x) (t₁.readdress σ) (t₂.readdress σ)
  | .mix t₁ t₂ => .mix (t₁.readdress σ) (t₂.readdress σ)
  | .wk x A t => .wk (σ x) A (t.readdress σ)
  | .star => .star
  | .mark x t => .mark (σ x) (t.readdress σ)

/-- Readdressing keeps the wires. -/
def MPT.readdressWire (σ : Addr → Addr) : (t : MPT) → (t.readdress σ).Wire ≃ t.Wire
  | .one _ | .ax _ _ _ => Equiv.refl Unit
  | .un _ _ t => MPT.readdressWire σ t
  | .and _ t₁ t₂ => Equiv.sumCongr (MPT.readdressWire σ t₁) (MPT.readdressWire σ t₂)
  | .mix t₁ t₂ => Equiv.sumCongr (MPT.readdressWire σ t₁) (MPT.readdressWire σ t₂)
  | .wk _ _ t => MPT.readdressWire σ t
  | .star => Equiv.refl Empty
  | .mark _ t => MPT.readdressWire σ t

theorem paint_readdress {ι : Type} (σ : Addr ≃ Addr) (t : MPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) :
    paint (t.readdress σ) f =
      fun w => paint t (f ∘ (MPT.readdressWire σ t).symm) (σ.symm w) := by
  induction t with
  | star => rfl
  | mark _ _ ih => exact ih hσ f
  | one p =>
    funext w
    simp only [MPT.readdress, paint, oneOp, Equiv.symm_apply_eq]
    split <;> rfl
  | ax p q a =>
    simp only [MPT.readdress, paint]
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

lemma concl_readdress (σ : Addr ≃ Addr) (t : MPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) (w : Addr) :
    (t.readdress σ).concl w = t.concl (σ.symm w) := by
  rw [← fst_paint (t.readdress σ) (fun _ => ()) w, paint_readdress σ t hσ,
    fst_paint]
lemma wf_readdress (σ : Addr ≃ Addr) (t : MPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) :
    (t.readdress σ).WF ↔ t.WF := by
  induction t with
  | one p => rfl
  | ax p q a => exact σ.injective.ne_iff
  | un r x t ih =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc := funext (concl_readdress σ t (fun y hy => hσ y (.inr hy)))
    simp only [MPT.readdress, MPT.WF, ih (fun y hy => hσ y (.inr hy)), hc, Equiv.symm_apply_apply]
    rw [r.seq_shift (x := x) (Γ := t.concl) (fun d _ => by simp only [hx'])]
  | and x t₁ t₂ ih₁ ih₂ =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inr (.inl hy))))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr (.inr hy))))
    simp only [MPT.readdress, MPT.WF, ih₁ (fun y hy => hσ y (.inr (.inl hy))),
      ih₂ (fun y hy => hσ y (.inr (.inr hy))), hc₁, hc₂, hx', Equiv.symm_apply_apply, disj_shift]
  | mix t₁ t₂ ih₁ ih₂ =>
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inl hy)))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr hy)))
    simp only [MPT.readdress, MPT.WF, ih₁ (fun y hy => hσ y (.inl hy)),
      ih₂ (fun y hy => hσ y (.inr hy)), hc₁, hc₂, disj_shift]
  | wk x A t ih =>
    simp only [MPT.readdress,MPT.WF,ih hσ,concl_readdress σ t hσ,Equiv.symm_apply_apply]
  | star => rfl
  | mark _ t ih => simp only [MPT.readdress,MPT.WF,ih hσ,concl_readdress σ t hσ,Equiv.symm_apply_apply]

lemma PaintEq.concl {t' : MPT} (h : PaintEq t t') : t'.concl = t.concl := by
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

lemma lax_readdress (σ : Addr ≃ Addr) (t : MPT) (hw : t.WF)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) (z : Addr) :
    lax (t.readdress σ) f z = lax t (f ∘ (MPT.readdressWire σ t).symm) (σ.symm z) := by
  rw [← snd_paint ((wf_readdress σ t hσ).mpr hw),paint_readdress σ t hσ,snd_paint hw]

theorem forced_readdress (σ : Addr ≃ Addr) (t : MPT) (hw : t.WF)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) :
    forced (t.readdress σ) f = forced t (f ∘ (MPT.readdressWire σ t).symm) := by
  induction t with
  | star | one | ax => rfl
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
      {u | u ∈ endsAt (lax p (f ∘ (MPT.readdressWire σ p).symm)) x}
    simp only [endsAt,lax_readdress σ p hw.1 hσ,Equiv.symm_apply_apply]

end PWS.LKStar.Units.Structural.Weak.Marked
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-! The G4 root permutations with weakening, ∗ and marks allowed in all the premises.
The structural side conditions follow LKStarPerm. The equations use
the same forest identities, instantiated at the typed graph trace. -/

section Sound

variable {r s : URule} {x y : Addr} {t P Q R : MPT}

theorem sound_uu (h : Indep x y) (hg : MGood (.un r x (.un s y t))) :
    (MPT.un s y (.un r x t)).WF ∧
      ∀ (ι : Type) (f : t.Wire → ι), paint (.un s y (.un r x t)) f = paint (.un r x (.un s y t)) f := by
  obtain ⟨⟨⟨wt, hs, hy⟩, hr, hx⟩, -⟩ := hg
  have cr : ∀ d ∈ r.digits, (MPT.un s y t).concl (d :: x) = t.concl (d :: x) := fun d _ =>
    unOp_of_ne _ _ (h.cons_ne d) (h.cons_not_mem_inputs d)
  have cs : ∀ d ∈ s.digits, (MPT.un r x t).concl (d :: y) = t.concl (d :: y) := fun d _ =>
    unOp_of_ne _ _ (h.symm.cons_ne d) (h.symm.cons_not_mem_inputs d)
  refine ⟨⟨⟨wt, ?_, ?_⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · rwa [← r.seq_congr cr]
  · simp only [MPT.concl] at hx; rwa [unOp_of_ne _ _ h.ne (h.not_mem_inputs s)] at hx
  · simp only [MPT.concl] at cs ⊢; rwa [s.seq_congr cs]
  · simp only [MPT.concl]; rwa [unOp_of_ne _ _ (Ne.symm h.ne) (h.symm.not_mem_inputs r)]
  · simp only [paint]
    rw [s.ink_congr (N' := paint t f) (fun d _ =>
        unOp_of_ne _ _ (h.symm.cons_ne d) (h.symm.cons_not_mem_inputs d)),
      r.ink_congr (N := unOp s y _ _) (N' := paint t f) (fun d _ =>
        unOp_of_ne _ _ (h.cons_ne d) (h.cons_not_mem_inputs d)),
      unOp_comm h]


lemma mix_ne_none_left {t₁ t₂ : MPT} {z : Addr} (h : t₁.concl z ≠ none) :
    (MPT.mix t₁ t₂).concl z ≠ none := or_ne_none_left h

lemma mix_ne_none_right {t₁ t₂ : MPT} {z : Addr} (h : t₂.concl z ≠ none) :
    (MPT.mix t₁ t₂).concl z ≠ none := by
  simp only [MPT.concl, mixOp]; cases t₁.concl z <;> simp_all

theorem sound_mixL (hg : MGood (.mix (.un s y P) Q)) :
    (MPT.un s y (.mix P Q)).WF ∧
      ∀ (ι : Type) (f : (MPT.mix P Q).Wire → ι),
        paint (.un s y (.mix P Q)) f = paint (.mix (.un s y P) Q) f := by
  obtain ⟨⟨⟨wP, hs, hy⟩, wQ, hd⟩, -⟩ := id hg
  have hyy : (MPT.un s y P).concl y ≠ none := by simpa [MPT.concl] using hs
  have hQy : Q.concl y = none := (hd y).resolve_left hyy
  have hQi : ∀ z ∈ s.digits.map (· :: y), Q.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    exact eq_none_of_or_right (hg.child_none (mix_ne_none_left hyy) d)
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inr (hQi z hz)
    by_cases hzy : z = y
    · exact .inl (hzy ▸ hy)
    have := hd z
    simp only [MPT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [MPT.concl]
    rwa [s.seq_congr (Γ' := P.concl) (fun d hd => or_eq_left (hQi _ (by simp [hd])))]
  · simp only [MPT.concl, mixOp, hy, hQy]; rfl
  · have hQi' : ∀ z ∈ s.digits.map (· :: y), paint Q (f ∘ Sum.inr) z = none :=
      fun z hz => paint_eq_none.mpr (hQi z hz)
    simp only [paint]
    rw [s.ink_congr (N' := paint P (f ∘ Sum.inl))
        (fun d hd => or_eq_left (hQi' _ (by simp [hd]))),
      unOp_mixOp_left _ _ _ (paint_eq_none.mpr hQy) hQi']
    rfl

theorem sound_mixR (hg : MGood (.mix P (.un s y Q))) :
    (MPT.un s y (.mix P Q)).WF ∧
      ∀ (ι : Type) (f : (MPT.mix P Q).Wire → ι),
        paint (.un s y (.mix P Q)) f = paint (.mix P (.un s y Q)) f := by
  obtain ⟨⟨wP, ⟨wQ, hs, hy⟩, hd⟩, -⟩ := id hg
  have hyy : (MPT.un s y Q).concl y ≠ none := by simpa [MPT.concl] using hs
  have hPy : P.concl y = none := (hd y).resolve_right hyy
  have hPi : ∀ z ∈ s.digits.map (· :: y), P.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    exact eq_none_of_or_left (hg.child_none (mix_ne_none_right hyy) d)
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inl (hPi z hz)
    by_cases hzy : z = y
    · exact .inr (hzy ▸ hy)
    have := hd z
    simp only [MPT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [MPT.concl]
    rwa [s.seq_congr (Γ' := Q.concl) (fun d hd => or_eq_right (hPi _ (by simp [hd])))]
  · simp only [MPT.concl, mixOp, hy, hPy]; rfl
  · have hPi' : ∀ z ∈ s.digits.map (· :: y), paint P (f ∘ Sum.inl) z = none :=
      fun z hz => paint_eq_none.mpr (hPi z hz)
    simp only [paint]
    rw [s.ink_congr (N' := paint Q (f ∘ Sum.inr))
        (fun d hd => or_eq_right (hPi' _ (by simp [hd]))),
      unOp_mixOp_right _ _ _ (paint_eq_none.mpr hPy) hPi']
    rfl


lemma and_concl_of_ne {t₁ t₂ : MPT} {z : Addr} (hx : z ≠ x) (h0 : z ≠ 0 :: x) (h1 : z ≠ 1 :: x) :
    (MPT.and x t₁ t₂).concl z = (t₁.concl z).or (t₂.concl z) := andOp_of_ne _ _ _ hx h0 h1

theorem sound_andL (h : Indep x y) (hg : MGood (.and x (.un s y P) Q)) :
    (MPT.un s y (.and x P Q)).WF ∧
      ∀ (ι : Type) (f : (MPT.and x P Q).Wire → ι),
        paint (.un s y (.and x P Q)) f = paint (.and x (.un s y P) Q) f := by
  obtain ⟨⟨⟨wP, hs, hy⟩, wQ, h0, h1, hx1, hx2, hd⟩, -⟩ := id hg
  have hyy : (MPT.un s y P).concl y ≠ none := by simpa [MPT.concl] using hs
  have hQy : Q.concl y = none := (hd y).resolve_left hyy
  have ny : ∀ d, d :: y ≠ x ∧ d :: y ≠ 0 :: x ∧ d :: y ≠ 1 :: x := fun d =>
    ⟨h.symm.cons_ne d, (h.cons_ne_cons 0 d).symm, (h.cons_ne_cons 1 d).symm⟩
  have hty : (MPT.and x (.un s y P) Q).concl y ≠ none := by
    rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1))]
    exact or_ne_none_left hyy
  have hQi : ∀ z ∈ s.digits.map (· :: y), Q.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    have := hg.child_none hty d
    rw [and_concl_of_ne (ny d).1 (ny d).2.1 (ny d).2.2] at this
    exact eq_none_of_or_right this
  have hP0 : P.concl (0 :: x) ≠ none := by
    simp only [MPT.concl] at h0; rwa [unOp_of_ne _ _ (h.cons_ne 0) (h.cons_not_mem_inputs 0)] at h0
  have hPx : P.concl x = none := by
    simp only [MPT.concl] at hx1; rwa [unOp_of_ne _ _ h.ne (h.not_mem_inputs s)] at hx1
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inr (hQi z hz)
    by_cases hzy : z = y
    · exact .inl (hzy ▸ hy)
    have := hd z
    simp only [MPT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, hP0, h1, hPx, hx2, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [MPT.concl]
    rwa [s.seq_congr (Γ' := P.concl) (fun d hd => by
      rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_left (hQi _ (by simp [hd]))])]
  · rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1)), hy, hQy]
    rfl
  · have hQi' : ∀ z ∈ s.digits.map (· :: y), paint Q (f ∘ Sum.inr) z = none :=
      fun z hz => paint_eq_none.mpr (hQi z hz)
    simp only [paint]
    rw [s.ink_congr (N' := paint P (f ∘ Sum.inl)) (fun d hd => by
        rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_left (hQi' _ (by simp [hd]))]),
      unOp_andOp_left h _ _ _ _ (paint_eq_none.mpr hQy) hQi']
    congr 1
    exact andV_congr _ (unOp_of_ne _ _ (h.cons_ne 0) (h.cons_not_mem_inputs 0)).symm rfl

theorem sound_andR (h : Indep x y) (hg : MGood (.and x P (.un s y Q))) :
    (MPT.un s y (.and x P Q)).WF ∧
      ∀ (ι : Type) (f : (MPT.and x P Q).Wire → ι),
        paint (.un s y (.and x P Q)) f = paint (.and x P (.un s y Q)) f := by
  obtain ⟨⟨wP, ⟨wQ, hs, hy⟩, h0, h1, hx1, hx2, hd⟩, -⟩ := id hg
  have hyy : (MPT.un s y Q).concl y ≠ none := by simpa [MPT.concl] using hs
  have hPy : P.concl y = none := (hd y).resolve_right hyy
  have ny : ∀ d, d :: y ≠ x ∧ d :: y ≠ 0 :: x ∧ d :: y ≠ 1 :: x := fun d =>
    ⟨h.symm.cons_ne d, (h.cons_ne_cons 0 d).symm, (h.cons_ne_cons 1 d).symm⟩
  have hty : (MPT.and x P (.un s y Q)).concl y ≠ none := by
    rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1)), hPy]
    simpa using hyy
  have hPi : ∀ z ∈ s.digits.map (· :: y), P.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    have := hg.child_none hty d
    rw [and_concl_of_ne (ny d).1 (ny d).2.1 (ny d).2.2] at this
    exact eq_none_of_or_left this
  have hQ1 : Q.concl (1 :: x) ≠ none := by
    simp only [MPT.concl] at h1; rwa [unOp_of_ne _ _ (h.cons_ne 1) (h.cons_not_mem_inputs 1)] at h1
  have hQx : Q.concl x = none := by
    simp only [MPT.concl] at hx2; rwa [unOp_of_ne _ _ h.ne (h.not_mem_inputs s)] at hx2
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inl (hPi z hz)
    by_cases hzy : z = y
    · exact .inr (hzy ▸ hy)
    have := hd z
    simp only [MPT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, h0, hQ1, hx1, hQx, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [MPT.concl]
    rwa [s.seq_congr (Γ' := Q.concl) (fun d hd => by
      rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_right (hPi _ (by simp [hd]))])]
  · rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1)), hy, hPy]
    rfl
  · have hPi' : ∀ z ∈ s.digits.map (· :: y), paint P (f ∘ Sum.inl) z = none :=
      fun z hz => paint_eq_none.mpr (hPi z hz)
    simp only [paint]
    rw [s.ink_congr (N' := paint Q (f ∘ Sum.inr)) (fun d hd => by
        rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_right (hPi' _ (by simp [hd]))]),
      unOp_andOp_right h _ _ _ _ (paint_eq_none.mpr hPy) hPi']
    congr 1
    exact andV_congr _ rfl (unOp_of_ne _ _ (h.cons_ne 1) (h.cons_not_mem_inputs 1)).symm


/-- The facts of a good conjunction. -/
lemma MGood.and_facts {x : Addr} {t₁ t₂ : MPT} (hg : MGood (.and x t₁ t₂)) :
    t₁.concl (0 :: x) ≠ none ∧ t₂.concl (1 :: x) ≠ none ∧ t₁.concl x = none ∧
      t₂.concl x = none ∧ Disj t₁.concl t₂.concl ∧ t₁.concl (1 :: x) = none ∧
      t₂.concl (0 :: x) = none :=
  let ⟨⟨_, _, h0, h1, hx1, hx2, hd⟩, _⟩ := hg
  ⟨h0, h1, hx1, hx2, hd, (hd _).resolve_right h1, (hd _).resolve_left h0⟩

theorem sound_aa00 (h : Indep x y) (hP : P.concl (0 :: x) ≠ none)
    (hg : MGood (.and x (.and y P Q) R)) :
    (MPT.and y (.and x P R) Q).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        paint (.and y (.and x P R) Q) (Sum.elim (Sum.elim fP fR) fQ) =
          paint (.and x (.and y P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨hA0, hR1, hAx, hRx, hdAR, -, -⟩ := hg.and_facts
  have hgA := hg.and.1
  obtain ⟨hP0y, hQ1y, hPy, hQy, hdPQ, hP1y, hQ0y⟩ := hgA.and_facts
  have wP := hgA.and.1.1
  have wQ := hgA.and.2.1
  have wR := hg.and.2.1
  have hAy := hgA.and_self
  -- addresses
  have nx := (⟨h.ne, h.ne_cons 0, h.ne_cons 1⟩ : x ≠ y ∧ x ≠ 0 :: y ∧ x ≠ 1 :: y)
  have ny := (⟨Ne.symm h.ne, Ne.symm (h.cons_ne 0), Ne.symm (h.cons_ne 1)⟩ :
    y ≠ x ∧ y ≠ 0 :: x ∧ y ≠ 1 :: x)
  have n0y := (⟨h.symm.cons_ne 0, (h.cons_ne_cons 0 0).symm, (h.cons_ne_cons 1 0).symm⟩ :
    0 :: y ≠ x ∧ 0 :: y ≠ 0 :: x ∧ 0 :: y ≠ 1 :: x)
  have n1y := (⟨h.symm.cons_ne 1, (h.cons_ne_cons 0 1).symm, (h.cons_ne_cons 1 1).symm⟩ :
    1 :: y ≠ x ∧ 1 :: y ≠ 0 :: x ∧ 1 :: y ≠ 1 :: x)
  have n1x := (⟨h.cons_ne 1, h.cons_ne_cons 1 0, h.cons_ne_cons 1 1⟩ :
    1 :: x ≠ y ∧ 1 :: x ≠ 0 :: y ∧ 1 :: x ≠ 1 :: y)
  -- facts
  rw [and_concl_of_ne nx.1 nx.2.1 nx.2.2] at hAx
  have hPx := eq_none_of_or_left hAx
  have hQx := eq_none_of_or_right hAx
  have hQ0x : Q.concl (0 :: x) = none := (hdPQ _).resolve_left hP
  have hQ1x : Q.concl (1 :: x) = none := by
    have := (hdAR (1 :: x)).resolve_right hR1
    rw [and_concl_of_ne n1x.1 n1x.2.1 n1x.2.2] at this
    exact eq_none_of_or_right this
  have hRy : R.concl y = none := (hdAR y).resolve_left hAy
  have hty : (MPT.and x (.and y P Q) R).concl y ≠ none := by
    rw [and_concl_of_ne ny.1 ny.2.1 ny.2.2]; exact or_ne_none_left hAy
  have hR0y : R.concl (0 :: y) = none := by
    have := hg.child_none hty 0
    rw [and_concl_of_ne n0y.1 n0y.2.1 n0y.2.2] at this
    exact eq_none_of_or_right this
  have hR1y : R.concl (1 :: y) = none := by
    have := hg.child_none hty 1
    rw [and_concl_of_ne n1y.1 n1y.2.1 n1y.2.2] at this
    exact eq_none_of_or_right this
  have side : ∀ z, z ≠ y → z ≠ 0 :: y → z ≠ 1 :: y →
      (P.concl z ≠ none ∨ Q.concl z ≠ none) → R.concl z = none := by
    intro z h1 h2 h3 hz
    refine (hdAR z).resolve_left ?_
    rw [and_concl_of_ne h1 h2 h3]
    rcases hz with hz | hz
    · exact or_ne_none_left hz
    · rw [or_eq_right ((hdPQ z).resolve_right hz)]; exact hz
  have hdQR : Disj Q.concl R.concl := by
    intro z
    by_cases hz : Q.concl z = none
    · exact .inl hz
    by_cases h1 : z = 1 :: y
    · subst h1; exact .inr hR1y
    refine .inr (side z ?_ ?_ h1 (.inr hz))
    · rintro rfl; exact hz hQy
    · rintro rfl; exact hz hQ0y
  have hdPR : Disj P.concl R.concl := by
    intro z
    by_cases hz : P.concl z = none
    · exact .inl hz
    by_cases h0 : z = 0 :: y
    · subst h0; exact .inr hR0y
    refine .inr (side z ?_ h0 ?_ (.inl hz))
    · rintro rfl; exact hz hPy
    · rintro rfl; exact hz hP1y
  refine ⟨⟨⟨wP, wR, hP, hR1, hPx, hRx, hdPR⟩, wQ, ?_, hQ1y, ?_, hQy, ?_⟩, fun ι fP fQ fR => ?_⟩
  · rw [and_concl_of_ne n0y.1 n0y.2.1 n0y.2.2]; exact or_ne_none_left hP0y
  · rw [and_concl_of_ne ny.1 ny.2.1 ny.2.2, hPy, hRy]; rfl
  · intro z
    by_cases hzx : z = x
    · exact .inr (hzx ▸ hQx)
    by_cases h0 : z = 0 :: x
    · subst h0; exact .inl (andOp_zero _ _ _)
    by_cases h1 : z = 1 :: x
    · subst h1; exact .inl (andOp_one _ _ _)
    rw [and_concl_of_ne hzx h0 h1]
    by_cases hz : Q.concl z = none
    · exact .inr hz
    exact .inl (by rw [(hdPQ z).resolve_right hz, (hdQR z).resolve_left hz]; rfl)
  · have e := fun {t : MPT} {g : t.Wire → ι} {z : Addr} =>
      (paint_eq_none (t := t) (f := g) (z := z)).mpr
    exact rotv_aa00 combineInk h (paint P fP) (paint Q fQ) (paint R fR) (e hQx) (e hQ0x)
      (e hQ1x) (e hRy) (e hR0y) (e hR1y) (fun z => (hdQR z).imp e e)

lemma ann_none {ι : Type} {t : MPT} {g : t.Wire → ι} {z : Addr} (h : t.concl z = none) :
    paint t g z = none := paint_eq_none.mpr h

/-- Facts inside a good conjunction at `y`. -/
structure Inner (y : Addr) (P Q : MPT) : Prop where
  wP : P.WF
  wQ : Q.WF
  P0y : P.concl (0 :: y) ≠ none
  Q1y : Q.concl (1 :: y) ≠ none
  Py : P.concl y = none
  Qy : Q.concl y = none
  P1y : P.concl (1 :: y) = none
  Q0y : Q.concl (0 :: y) = none
  dPQ : Disj P.concl Q.concl

lemma MGood.inner {y : Addr} {P Q : MPT} (hg : MGood (.and y P Q)) : Inner y P Q :=
  let ⟨h0, h1, hx1, hx2, hd, h1', h0'⟩ := hg.and_facts
  ⟨hg.and.1.1, hg.and.2.1, h0, h1, hx1, hx2, h1', h0', hd⟩

lemma ny_of {x y : Addr} (h : Indep x y) : y ≠ x ∧ y ≠ 0 :: x ∧ y ≠ 1 :: x :=
  ⟨Ne.symm h.ne, Ne.symm (h.cons_ne 0), Ne.symm (h.cons_ne 1)⟩

lemma ndy_of {x y : Addr} (h : Indep x y) (d : ℕ) :
    d :: y ≠ x ∧ d :: y ≠ 0 :: x ∧ d :: y ≠ 1 :: x :=
  ⟨h.symm.cons_ne d, (h.cons_ne_cons 0 d).symm, (h.cons_ne_cons 1 d).symm⟩

lemma ndx_of {x y : Addr} (h : Indep x y) (d : ℕ) :
    d :: x ≠ y ∧ d :: x ≠ 0 :: y ∧ d :: x ≠ 1 :: y :=
  ⟨h.cons_ne d, h.cons_ne_cons d 0, h.cons_ne_cons d 1⟩

lemma nx_of {x y : Addr} (h : Indep x y) : x ≠ y ∧ x ≠ 0 :: y ∧ x ≠ 1 :: y :=
  ⟨h.ne, h.ne_cons 0, h.ne_cons 1⟩

/-- How a third premise `R` avoids an inner conjunction. -/
lemma outer_facts {y : Addr} {P Q R : MPT} (I : Inner y P Q)
    (hAR : ∀ z, (MPT.and y P Q).concl z ≠ none → R.concl z = none)
    (hR0 : R.concl (0 :: y) = none) (hR1 : R.concl (1 :: y) = none) :
    R.concl y = none ∧ Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  have hAy : (MPT.and y P Q).concl y ≠ none := by
    simpa [MPT.concl] using andSeq_live I.P0y I.Q1y
  have gen : ∀ z, z ≠ y → z ≠ 0 :: y → z ≠ 1 :: y → (P.concl z ≠ none ∨ Q.concl z ≠ none) →
      R.concl z = none := by
    intro z h1 h2 h3 hz
    refine hAR z ?_
    rw [and_concl_of_ne h1 h2 h3]
    rcases hz with hz | hz
    · exact or_ne_none_left hz
    · rw [or_eq_right ((I.dPQ z).resolve_right hz)]; exact hz
  refine ⟨hAR y hAy, fun z => ?_, fun z => ?_⟩
  · by_cases hz : P.concl z = none
    · exact .inl hz
    by_cases h0 : z = 0 :: y
    · subst h0; exact .inr hR0
    refine .inr (gen z ?_ h0 ?_ (.inl hz))
    · rintro rfl; exact hz I.Py
    · rintro rfl; exact hz I.P1y
  · by_cases hz : Q.concl z = none
    · exact .inl hz
    by_cases h1 : z = 1 :: y
    · subst h1; exact .inr hR1
    refine .inr (gen z ?_ ?_ h1 (.inr hz))
    · rintro rfl; exact hz I.Qy
    · rintro rfl; exact hz I.Q0y

/-- The facts for `∧/∧` with the inner conjunction in the left premise. -/
lemma aa_left {x y : Addr} {P Q R : MPT} (h : Indep x y) (hg : MGood (.and x (.and y P Q) R)) :
    Inner y P Q ∧ R.WF ∧ R.concl (1 :: x) ≠ none ∧ R.concl x = none ∧ P.concl x = none ∧
      Q.concl x = none ∧ P.concl (1 :: x) = none ∧ Q.concl (1 :: x) = none ∧
      R.concl y = none ∧ R.concl (0 :: y) = none ∧ R.concl (1 :: y) = none ∧
      Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨-, hR1, hAx, hRx, hdAR, hA1, -⟩ := hg.and_facts
  have I := hg.and.1.inner
  have hAy : (MPT.and y P Q).concl y ≠ none := by
    simpa [MPT.concl] using andSeq_live I.P0y I.Q1y
  rw [and_concl_of_ne (nx_of h).1 (nx_of h).2.1 (nx_of h).2.2] at hAx
  rw [and_concl_of_ne (ndx_of h 1).1 (ndx_of h 1).2.1 (ndx_of h 1).2.2] at hA1
  have hty : (MPT.and x (.and y P Q) R).concl y ≠ none := by
    rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2]; exact or_ne_none_left hAy
  have child : ∀ d, R.concl (d :: y) = none := fun d => by
    have := hg.child_none hty d
    rw [and_concl_of_ne (ndy_of h d).1 (ndy_of h d).2.1 (ndy_of h d).2.2] at this
    exact eq_none_of_or_right this
  have O := outer_facts I (fun z hz => (hdAR z).resolve_left hz) (child 0) (child 1)
  exact ⟨I, hg.and.2.1, hR1, hRx, eq_none_of_or_left hAx, eq_none_of_or_right hAx,
    eq_none_of_or_left hA1, eq_none_of_or_right hA1, O.1, child 0, child 1, O.2.1, O.2.2⟩

/-- The facts for `∧/∧` with the inner conjunction in the right premise. -/
lemma aa_right {x y : Addr} {P Q R : MPT} (h : Indep x y) (hg : MGood (.and x R (.and y P Q))) :
    Inner y P Q ∧ R.WF ∧ R.concl (0 :: x) ≠ none ∧ R.concl x = none ∧ P.concl x = none ∧
      Q.concl x = none ∧ P.concl (0 :: x) = none ∧ Q.concl (0 :: x) = none ∧
      R.concl y = none ∧ R.concl (0 :: y) = none ∧ R.concl (1 :: y) = none ∧
      Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨hR0, -, hRx, hAx, hdRA, -, hA0⟩ := hg.and_facts
  have I := hg.and.2.inner
  have hAy : (MPT.and y P Q).concl y ≠ none := by
    simpa [MPT.concl] using andSeq_live I.P0y I.Q1y
  rw [and_concl_of_ne (nx_of h).1 (nx_of h).2.1 (nx_of h).2.2] at hAx
  rw [and_concl_of_ne (ndx_of h 0).1 (ndx_of h 0).2.1 (ndx_of h 0).2.2] at hA0
  have hRy : R.concl y = none := (hdRA y).resolve_right hAy
  have hty : (MPT.and x R (.and y P Q)).concl y ≠ none := by
    rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2, or_eq_right hRy]; exact hAy
  have child : ∀ d, R.concl (d :: y) = none := fun d => by
    have := hg.child_none hty d
    rw [and_concl_of_ne (ndy_of h d).1 (ndy_of h d).2.1 (ndy_of h d).2.2] at this
    exact eq_none_of_or_left this
  have O := outer_facts I (fun z hz => (hdRA z).resolve_right hz) (child 0) (child 1)
  exact ⟨I, hg.and.1.1, hR0, hRx, eq_none_of_or_left hAx, eq_none_of_or_right hAx,
    eq_none_of_or_left hA0, eq_none_of_or_right hA0, O.1, child 0, child 1, O.2.1, O.2.2⟩

/-- Disjointness from a conjunction, case by case. -/
lemma disj_and_of {x : Addr} {S T U : MPT} (hSx : S.concl x = none)
    (hT : ∀ z, S.concl z ≠ none → T.concl z = none)
    (hU : ∀ z, S.concl z ≠ none → U.concl z = none) :
    Disj S.concl (MPT.and x T U).concl := by
  intro z
  by_cases hz : S.concl z = none
  · exact .inl hz
  have hzx : z ≠ x := by rintro rfl; exact hz hSx
  by_cases h0 : z = 0 :: x
  · subst h0; exact .inr (andOp_zero _ _ _)
  by_cases h1 : z = 1 :: x
  · subst h1; exact .inr (andOp_one _ _ _)
  refine .inr ?_
  rw [and_concl_of_ne hzx h0 h1, hT z hz, hU z hz]; rfl

lemma disj_and_of' {x : Addr} {S T U : MPT} (hSx : S.concl x = none)
    (hT : ∀ z, S.concl z ≠ none → T.concl z = none)
    (hU : ∀ z, S.concl z ≠ none → U.concl z = none) :
    Disj (MPT.and x T U).concl S.concl := fun z => (disj_and_of hSx hT hU z).symm

theorem sound_aa01 (h : Indep x y) (hQ : Q.concl (0 :: x) ≠ none)
    (hg : MGood (.and x (.and y P Q) R)) :
    (MPT.and y P (.and x Q R)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        paint (.and y P (.and x Q R)) (Sum.elim fP (Sum.elim fQ fR)) =
          paint (.and x (.and y P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨I, wR, hR1, hRx, hPx, hQx, hP1x, -, hRy, hR0y, hR1y, hdPR, hdQR⟩ := aa_left h hg
  have hP0x : P.concl (0 :: x) = none := (I.dPQ _).resolve_right hQ
  refine ⟨⟨I.wP, ⟨I.wQ, wR, hQ, hR1, hQx, hRx, hdQR⟩, I.P0y, ?_, I.Py, ?_, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · rw [and_concl_of_ne (ndy_of h 1).1 (ndy_of h 1).2.1 (ndy_of h 1).2.2]
    exact or_ne_none_left I.Q1y
  · rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2, I.Qy, hRy]; rfl
  · exact disj_and_of hPx (fun z hz => (I.dPQ z).resolve_left hz)
      (fun z hz => (hdPR z).resolve_left hz)
  · exact rotv_aa01 combineInk h (paint P fP) (paint Q fQ) (paint R fR) (ann_none hPx)
      (ann_none hP0x) (ann_none hP1x) (ann_none hRy) (ann_none hR0y) (ann_none hR1y)

theorem sound_aa10 (h : Indep x y) (hP : P.concl (1 :: x) ≠ none)
    (hg : MGood (.and x R (.and y P Q))) :
    (MPT.and y (.and x R P) Q).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        paint (.and y (.and x R P) Q) (Sum.elim (Sum.elim fR fP) fQ) =
          paint (.and x R (.and y P Q)) (Sum.elim fR (Sum.elim fP fQ)) := by
  obtain ⟨I, wR, hR0, hRx, hPx, hQx, -, hQ0x, hRy, hR0y, hR1y, hdPR, hdQR⟩ := aa_right h hg
  have hQ1x : Q.concl (1 :: x) = none := (I.dPQ _).resolve_left hP
  refine ⟨⟨⟨wR, I.wP, hR0, hP, hRx, hPx, fun z => (hdPR z).symm⟩, I.wQ, ?_, I.Q1y, ?_, I.Qy, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · rw [and_concl_of_ne (ndy_of h 0).1 (ndy_of h 0).2.1 (ndy_of h 0).2.2, or_eq_right hR0y]
    exact I.P0y
  · rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2, hRy, I.Py]; rfl
  · exact disj_and_of' hQx (fun z hz => (hdQR z).resolve_left hz)
      (fun z hz => (I.dPQ z).resolve_right hz)
  · exact rotv_aa10 combineInk h (paint P fP) (paint Q fQ) (paint R fR) (ann_none hQx)
      (ann_none hQ0x) (ann_none hQ1x) (ann_none hRy) (ann_none hR0y) (ann_none hR1y)

theorem sound_aa11 (h : Indep x y) (hQ : Q.concl (1 :: x) ≠ none)
    (hg : MGood (.and x R (.and y P Q))) :
    (MPT.and y P (.and x R Q)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        paint (.and y P (.and x R Q)) (Sum.elim fP (Sum.elim fR fQ)) =
          paint (.and x R (.and y P Q)) (Sum.elim fR (Sum.elim fP fQ)) := by
  obtain ⟨I, wR, hR0, hRx, hPx, hQx, hP0x, -, hRy, hR0y, hR1y, hdPR, hdQR⟩ := aa_right h hg
  have hP1x : P.concl (1 :: x) = none := (I.dPQ _).resolve_right hQ
  refine ⟨⟨I.wP, ⟨wR, I.wQ, hR0, hQ, hRx, hQx, fun z => (hdQR z).symm⟩, I.P0y, ?_, I.Py, ?_, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · rw [and_concl_of_ne (ndy_of h 1).1 (ndy_of h 1).2.1 (ndy_of h 1).2.2, or_eq_right hR1y]
    exact I.Q1y
  · rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2, hRy, I.Qy]; rfl
  · exact disj_and_of hPx (fun z hz => (hdPR z).resolve_left hz)
      (fun z hz => (I.dPQ z).resolve_left hz)
  · exact rotv_aa11 combineInk h (paint P fP) (paint Q fQ) (paint R fR) (ann_none hPx)
      (ann_none hP0x) (ann_none hP1x) (ann_none hRy) (ann_none hR0y) (ann_none hR1y)
      (fun z => ((hdPR z).symm).imp ann_none ann_none)


/-- The facts for `Mix/∧` with the conjunction in the left premise of Mix. -/
lemma ma_left {y : Addr} {P Q R : MPT} (hg : MGood (.mix (.and y P Q) R)) :
    Inner y P Q ∧ R.WF ∧ R.concl y = none ∧ R.concl (0 :: y) = none ∧
      R.concl (1 :: y) = none ∧ Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨⟨-, wR, hdAR⟩, -⟩ := id hg
  have I := hg.mix.1.inner
  have hAy : (MPT.and y P Q).concl y ≠ none := by
    simpa [MPT.concl] using andSeq_live I.P0y I.Q1y
  have child : ∀ d ∈ [0, 1], R.concl (d :: y) = none := fun d hd => by
    have := hg.child_none (mix_ne_none_left (t₂ := R) hAy) d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact eq_none_of_or_right (a := (MPT.and y P Q).concl (0 :: y)) this
    · exact eq_none_of_or_right (a := (MPT.and y P Q).concl (1 :: y)) this
  have O := outer_facts I (fun z hz => (hdAR z).resolve_left hz) (child 0 (by simp))
    (child 1 (by simp))
  exact ⟨I, wR, O.1, child 0 (by simp), child 1 (by simp), O.2.1, O.2.2⟩

/-- The facts for `Mix/∧` with the conjunction in the right premise of Mix. -/
lemma ma_right {y : Addr} {P Q R : MPT} (hg : MGood (.mix R (.and y P Q))) :
    Inner y P Q ∧ R.WF ∧ R.concl y = none ∧ R.concl (0 :: y) = none ∧
      R.concl (1 :: y) = none ∧ Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨⟨wR, -, hdRA⟩, -⟩ := id hg
  have I := hg.mix.2.inner
  have hAy : (MPT.and y P Q).concl y ≠ none := by
    simpa [MPT.concl] using andSeq_live I.P0y I.Q1y
  have child : ∀ d, R.concl (d :: y) = none := fun d => by
    have := hg.child_none (mix_ne_none_right (t₁ := R) hAy) d
    exact eq_none_of_or_left this
  have O := outer_facts I (fun z hz => (hdRA z).resolve_right hz) (child 0) (child 1)
  exact ⟨I, wR, O.1, child 0, child 1, O.2.1, O.2.2⟩

lemma disj_mix_of {S T U : MPT} (hT : ∀ z, S.concl z ≠ none → T.concl z = none)
    (hU : ∀ z, S.concl z ≠ none → U.concl z = none) : Disj S.concl (MPT.mix T U).concl := by
  intro z
  by_cases hz : S.concl z = none
  · exact .inl hz
  exact .inr (by show (T.concl z).or (U.concl z) = none; rw [hT z hz, hU z hz]; rfl)

theorem sound_ma00 (hg : MGood (.mix (.and y P Q) R)) :
    (MPT.and y (.mix P R) Q).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        paint (.and y (.mix P R) Q) (Sum.elim (Sum.elim fP fR) fQ) =
          paint (.mix (.and y P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨I, wR, hRy, hR0, hR1, hdPR, hdQR⟩ := ma_left hg
  refine ⟨⟨⟨I.wP, wR, hdPR⟩, I.wQ, mix_ne_none_left I.P0y, I.Q1y, ?_, I.Qy, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · show (P.concl y).or (R.concl y) = none; rw [I.Py, hRy]; rfl
  · exact fun z => (disj_mix_of (fun z hz => (I.dPQ z).resolve_right hz)
      (fun z hz => (hdQR z).resolve_left hz) z).symm
  · exact rotv_ma00 combineInk (paint P fP) (paint Q fQ) (paint R fR) (ann_none hRy)
      (ann_none hR0) (ann_none hR1) (fun z => (hdQR z).imp ann_none ann_none)

theorem sound_ma01 (hg : MGood (.mix (.and y P Q) R)) :
    (MPT.and y P (.mix Q R)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        paint (.and y P (.mix Q R)) (Sum.elim fP (Sum.elim fQ fR)) =
          paint (.mix (.and y P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨I, wR, hRy, hR0, hR1, hdPR, hdQR⟩ := ma_left hg
  refine ⟨⟨I.wP, ⟨I.wQ, wR, hdQR⟩, I.P0y, mix_ne_none_left I.Q1y, I.Py, ?_, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · show (Q.concl y).or (R.concl y) = none; rw [I.Qy, hRy]; rfl
  · exact disj_mix_of (fun z hz => (I.dPQ z).resolve_left hz)
      (fun z hz => (hdPR z).resolve_left hz)
  · exact rotv_ma01 combineInk (paint P fP) (paint Q fQ) (paint R fR) (ann_none hRy)
      (ann_none hR0) (ann_none hR1)

theorem sound_ma10 (hg : MGood (.mix R (.and y P Q))) :
    (MPT.and y (.mix R P) Q).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        paint (.and y (.mix R P) Q) (Sum.elim (Sum.elim fR fP) fQ) =
          paint (.mix R (.and y P Q)) (Sum.elim fR (Sum.elim fP fQ)) := by
  obtain ⟨I, wR, hRy, hR0, hR1, hdPR, hdQR⟩ := ma_right hg
  refine ⟨⟨⟨wR, I.wP, fun z => (hdPR z).symm⟩, I.wQ, ?_, I.Q1y, ?_, I.Qy, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · show (R.concl (0 :: y)).or (P.concl (0 :: y)) ≠ none; rw [hR0]; exact I.P0y
  · show (R.concl y).or (P.concl y) = none; rw [I.Py, hRy]; rfl
  · exact fun z => (disj_mix_of (fun z hz => (hdQR z).resolve_left hz)
      (fun z hz => (I.dPQ z).resolve_right hz) z).symm
  · exact rotv_ma10 combineInk (paint P fP) (paint Q fQ) (paint R fR) (ann_none hRy)
      (ann_none hR0) (ann_none hR1)

theorem sound_ma11 (hg : MGood (.mix R (.and y P Q))) :
    (MPT.and y P (.mix R Q)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        paint (.and y P (.mix R Q)) (Sum.elim fP (Sum.elim fR fQ)) =
          paint (.mix R (.and y P Q)) (Sum.elim fR (Sum.elim fP fQ)) := by
  obtain ⟨I, wR, hRy, hR0, hR1, hdPR, hdQR⟩ := ma_right hg
  refine ⟨⟨I.wP, ⟨wR, I.wQ, fun z => (hdQR z).symm⟩, I.P0y, ?_, I.Py, ?_, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · show (R.concl (1 :: y)).or (Q.concl (1 :: y)) ≠ none; rw [hR1]; exact I.Q1y
  · show (R.concl y).or (Q.concl y) = none; rw [I.Qy, hRy]; rfl
  · exact disj_mix_of (fun z hz => (hdPR z).resolve_left hz)
      (fun z hz => (I.dPQ z).resolve_left hz)
  · exact rotv_ma11 combineInk (paint P fP) (paint Q fQ) (paint R fR) (ann_none hRy)
      (ann_none hR0) (ann_none hR1) (fun z => ((hdPR z).symm).imp ann_none ann_none)

theorem sound_mixComm (hg : MGood (.mix P Q)) :
    (MPT.mix Q P).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι),
        paint (.mix Q P) (Sum.elim fQ fP) = paint (.mix P Q) (Sum.elim fP fQ) := by
  obtain ⟨⟨wP, wQ, hd⟩, -⟩ := hg
  exact ⟨⟨wQ, wP, fun z => (hd z).symm⟩, fun ι fP fQ =>
    (mixOp_comm (paint P fP) (paint Q fQ) (fun z => (hd z).imp ann_none ann_none)).symm⟩

theorem sound_mixAssoc (hg : MGood (.mix (.mix P Q) R)) :
    (MPT.mix P (.mix Q R)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        paint (.mix P (.mix Q R)) (Sum.elim fP (Sum.elim fQ fR)) =
          paint (.mix (.mix P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨⟨⟨wP, wQ, hdPQ⟩, wR, hd⟩, -⟩ := hg
  have hdQR : Disj Q.concl R.concl := fun z => by
    by_cases hz : Q.concl z = none
    · exact .inl hz
    exact .inr ((hd z).resolve_left (mix_ne_none_right hz))
  refine ⟨⟨wP, ⟨wQ, wR, hdQR⟩, disj_mix_of (fun z hz => (hdPQ z).resolve_left hz)
    (fun z hz => (hd z).resolve_left (mix_ne_none_left hz))⟩, fun ι fP fQ fR => ?_⟩
  exact (mixOp_assoc (paint P fP) (paint Q fQ) (paint R fR)).symm

end Sound
/-- Nothing else lies below the principal address of a good unary rule. -/
lemma MGood.cone_none {r : URule} {x : Addr} {t : MPT} (hg : MGood (.un r x t)) {v : Addr}
    (hv : x <:+ v) (hne : v ≠ x) (hin : v ∉ r.digits.map (· :: x)) : t.concl v = none := by
  by_contra h
  have h1 : (MPT.un r x t).concl v ≠ none := by simpa [MPT.concl, unOp, hne, hin] using h
  exact hne (hg.2 x v hg.un_seq h1 hv).symm

section CtrSound

variable {x : Addr} {t : MPT}

theorem sound_ctrComm (hg : MGood (.un .ctr x t)) :
    (MPT.un .ctr x (t.readdress (commMap x))).WF ∧
      ∀ (ι : Type) (f : (t.readdress (commMap x)).Wire → ι),
        paint (.un .ctr x (t.readdress (commMap x))) f =
          paint (.un .ctr x t) (f ∘ (MPT.readdressWire (commMap x) t).symm) := by
  have hσ : ∀ y, t.Principals y → ∀ d, commMap x (d :: y) = d :: commMap x y := by
    intro y hy d
    have hy' := hg.not_principal_above (d := 2) (by simp [URule.digits]) hy
    refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
      (fun h => hy' (h ▸ List.suffix_cons d y))
    intro h0
    rw [List.reverse_eq_nil_iff] at h0
    subst h0
    exact hy' (by simp [hw])
  have hc := funext (concl_readdress (commMap x) t hσ)
  obtain ⟨⟨wt, hs, hx⟩, -⟩ := id hg
  obtain ⟨A, h2, h3, hA⟩ := ctr_seq_ne_none hs
  refine ⟨⟨(wf_readdress _ t hσ).mpr wt, ?_, ?_⟩, fun ι f => ?_⟩
  · rw [hc, ctr_seq_eq (A := A) (by simp only [commMap_symm_two, h3])
      (by simp only [commMap_symm_three, h2]) hA]
    simp
  · rw [hc]; simp only [commMap_symm_self, hx]
  · have e := paint_readdress (commMap x) t hσ f
    refine (congrArg (fun M => unOp .ctr x (URule.ctr.ink x M) M) e).trans ?_
    show _ = unOp .ctr x (URule.ctr.ink x (paint t (f ∘ (MPT.readdressWire (commMap x) t).symm)))
      (paint t (f ∘ (MPT.readdressWire (commMap x) t).symm))
    have hN : ∀ v, x <:+ v → v ≠ x → v ∉ URule.ctr.digits.map (· :: x) →
        paint t (f ∘ (MPT.readdressWire (commMap x) t).symm) v = none :=
      fun v h1 h2 h3 => ann_none (hg.cone_none h1 h2 h3)
    generalize paint t (f ∘ (MPT.readdressWire (commMap x) t).symm) = N at hN ⊢
    have hval : URule.ctr.ink x (fun w => N ((commMap x).symm w)) = URule.ctr.ink x N := by
      rw [ink_ctr, ink_ctr, commMap_symm_two, commMap_symm_three, ctrInk_comm]
    funext w
    by_cases hwx : w = x
    · subst hwx; simp only [unOp_self, hval]
    by_cases hin : w ∈ URule.ctr.digits.map (· :: x)
    · rw [unOp_input _ _ hin, unOp_input _ _ hin]
    rw [unOp_of_ne _ _ hwx hin, unOp_of_ne _ _ hwx hin]
    by_cases hc : x <:+ w
    · rw [hN w hc hwx hin]
      refine hN _ (commMap_symm_cone hc) ?_ ?_
      · intro h
        exact hwx ((commMap x).symm.injective (h.trans (commMap_symm_self x).symm))
      · rw [mem_ctr_inputs] at hin ⊢
        rintro (h | h)
        · exact hin (.inr ((commMap x).symm.injective (h.trans (commMap_symm_three x).symm)))
        · exact hin (.inl ((commMap x).symm.injective (h.trans (commMap_symm_two x).symm)))
    · rw [commMap_symm_of_not hc]

theorem sound_ctrAssoc (hg : MGood (.un .ctr x (.un .ctr (2 :: x) t))) :
    (MPT.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x)))).WF ∧
      ∀ (ι : Type) (f : (t.readdress (assocMap x)).Wire → ι),
        paint (.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x)))) f =
          paint (.un .ctr x (.un .ctr (2 :: x) t)) (f ∘ (MPT.readdressWire (assocMap x) t).symm) := by
  have hgS := hg.un
  have hσ : ∀ y, t.Principals y → ∀ d, assocMap x (d :: y) = d :: assocMap x y := by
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
  have hc := funext (concl_readdress (assocMap x) t hσ)
  -- facts of the two contractions
  obtain ⟨⟨⟨wt, hs2, hf2⟩, hs, hfx⟩, -⟩ := id hg
  obtain ⟨A, h22, h32, hA⟩ := ctr_seq_ne_none hs2
  have n32 : (3 :: x : Addr) ≠ 2 :: x := by simp
  have n3in : (3 :: x : Addr) ∉ URule.ctr.digits.map (· :: 2 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nxin : (x : Addr) ∉ URule.ctr.digits.map (· :: 2 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nx2 : (x : Addr) ≠ 2 :: x := ne_of_length_ne (by simp only [List.length_cons]; omega)
  have hS2 : (MPT.un .ctr (2 :: x) t).concl (2 :: x) = some A := by
    simp only [MPT.concl, unOp_self]; exact ctr_seq_eq h22 h32 hA
  have hS3 : (MPT.un .ctr (2 :: x) t).concl (3 :: x) = t.concl (3 :: x) := by
    simp only [MPT.concl]; exact unOp_of_ne _ _ n32 n3in
  obtain ⟨B, hB2, hB3, -⟩ := ctr_seq_ne_none hs
  have h3 : t.concl (3 :: x) = some A := by
    rw [← hS3, hB3, ← hB2, hS2]
  have hx : t.concl x = none := by
    simp only [MPT.concl] at hfx; rwa [unOp_of_ne _ _ nx2 nxin] at hfx
  have hcone : ∀ v, x <:+ v → v ≠ 2 :: 2 :: x → v ≠ 3 :: 2 :: x → v ≠ 3 :: x →
      t.concl v = none := by
    intro v hv h1 h2 h3'
    by_cases hvx : v = x
    · subst hvx; exact hx
    by_cases hv2 : v = 2 :: x
    · subst hv2; exact hf2
    have hin : v ∉ URule.ctr.digits.map (· :: x) := by rw [mem_ctr_inputs]; tauto
    have := hg.cone_none hv hvx hin
    simp only [MPT.concl] at this
    rwa [unOp_of_ne _ _ hv2 (by rw [mem_ctr_inputs]; tauto)] at this
  have s2 := assocMap_symm_2 x
  have s23 := assocMap_symm_23 x
  have s33 := assocMap_symm_33 x
  have s3 := assocMap_symm_3 x
  have sx := assocMap_symm_self x
  have hT3 : (MPT.un .ctr (3 :: x) (t.readdress (assocMap x))).concl (3 :: x) = some A := by
    simp only [MPT.concl, unOp_self]
    rw [hc]; exact ctr_seq_eq (by simp only [s23, h32]) (by simp only [s33, h3]) hA
  have n2in : (2 :: x : Addr) ∉ URule.ctr.digits.map (· :: 3 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nxin3 : (x : Addr) ∉ URule.ctr.digits.map (· :: 3 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nx3 : (x : Addr) ≠ 3 :: x := ne_of_length_ne (by simp only [List.length_cons]; omega)
  have hT2 : (MPT.un .ctr (3 :: x) (t.readdress (assocMap x))).concl (2 :: x) = some A := by
    simp only [MPT.concl]
    rw [unOp_of_ne _ _ (Ne.symm n32) n2in, hc]
    simp only [s2, h22]
  refine ⟨⟨⟨(wf_readdress _ t hσ).mpr wt, ?_, ?_⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · rw [hc, ctr_seq_eq (A := A) (by simp only [s23, h32]) (by simp only [s33, h3]) hA]; simp
  · rw [hc]; simp only [s3, hf2]
  · rw [ctr_seq_eq hT2 hT3 hA]; simp
  · simp only [MPT.concl]
    rw [unOp_of_ne _ _ nx3 nxin3, hc]
    simp only [sx, hx]
  · have e := paint_readdress (assocMap x) t hσ f
    refine (congrArg (fun M => unOp .ctr x
      (URule.ctr.ink x (unOp .ctr (3 :: x) (URule.ctr.ink (3 :: x) M) M))
      (unOp .ctr (3 :: x) (URule.ctr.ink (3 :: x) M) M)) e).trans ?_
    show _ = unOp .ctr x
      (URule.ctr.ink x (unOp .ctr (2 :: x)
        (URule.ctr.ink (2 :: x) (paint t (f ∘ (MPT.readdressWire (assocMap x) t).symm)))
        (paint t (f ∘ (MPT.readdressWire (assocMap x) t).symm))))
      (unOp .ctr (2 :: x)
        (URule.ctr.ink (2 :: x) (paint t (f ∘ (MPT.readdressWire (assocMap x) t).symm)))
        (paint t (f ∘ (MPT.readdressWire (assocMap x) t).symm)))
    have hN : ∀ v, x <:+ v → v ≠ 2 :: 2 :: x → v ≠ 3 :: 2 :: x → v ≠ 3 :: x →
        paint t (f ∘ (MPT.readdressWire (assocMap x) t).symm) v = none :=
      fun v h1 h2 h3 h4 => ann_none (hcone v h1 h2 h3 h4)
    generalize paint t (f ∘ (MPT.readdressWire (assocMap x) t).symm) = N at hN ⊢
    have hM'2 : unOp .ctr (3 :: x) (URule.ctr.ink (3 :: x) (fun w => N ((assocMap x).symm w)))
        (fun w => N ((assocMap x).symm w)) (2 :: x) = N (2 :: 2 :: x) := by
      rw [unOp_of_ne _ _ (Ne.symm n32) n2in, s2]
    have hM'3 : unOp .ctr (3 :: x) (URule.ctr.ink (3 :: x) (fun w => N ((assocMap x).symm w)))
        (fun w => N ((assocMap x).symm w)) (3 :: x) = ctrInk (N (3 :: 2 :: x)) (N (3 :: x)) := by
      rw [unOp_self, ink_ctr, s23, s33]
    have hM2 : unOp .ctr (2 :: x) (URule.ctr.ink (2 :: x) N) N (2 :: x) =
        ctrInk (N (2 :: 2 :: x)) (N (3 :: 2 :: x)) := by
      rw [unOp_self, ink_ctr]
    have hM3 : unOp .ctr (2 :: x) (URule.ctr.ink (2 :: x) N) N (3 :: x) = N (3 :: x) :=
      unOp_of_ne _ _ n32 n3in
    have hval : URule.ctr.ink x (unOp .ctr (3 :: x) (URule.ctr.ink (3 :: x)
        (fun w => N ((assocMap x).symm w))) (fun w => N ((assocMap x).symm w))) =
        URule.ctr.ink x (unOp .ctr (2 :: x) (URule.ctr.ink (2 :: x) N) N) := by
      show ctrInk
          (unOp .ctr (3 :: x) (URule.ctr.ink (3 :: x) (fun w => N ((assocMap x).symm w)))
            (fun w => N ((assocMap x).symm w)) (2 :: x))
          (unOp .ctr (3 :: x) (URule.ctr.ink (3 :: x) (fun w => N ((assocMap x).symm w)))
            (fun w => N ((assocMap x).symm w)) (3 :: x)) =
        ctrInk (unOp .ctr (2 :: x) (URule.ctr.ink (2 :: x) N) N (2 :: x))
          (unOp .ctr (2 :: x) (URule.ctr.ink (2 :: x) N) N (3 :: x))
      rw [hM'2, hM'3, hM2, hM3, ctrInk_assoc]
    funext w
    by_cases hwx : w = x
    · subst hwx; simp only [unOp_self, hval]
    by_cases hin : w ∈ URule.ctr.digits.map (· :: x)
    · rw [unOp_input _ _ hin, unOp_input _ _ hin]
    rw [unOp_of_ne _ _ hwx hin, unOp_of_ne _ _ hwx hin]
    rw [mem_ctr_inputs] at hin
    have hw2 : w ≠ 2 :: x := fun h => hin (.inl h)
    have hw3 : w ≠ 3 :: x := fun h => hin (.inr h)
    by_cases hc : x <:+ w
    · have lhs : unOp .ctr (3 :: x) (URule.ctr.ink (3 :: x) (fun w => N ((assocMap x).symm w)))
          (fun w => N ((assocMap x).symm w)) w = none := by
        by_cases hin3 : w ∈ URule.ctr.digits.map (· :: 3 :: x)
        · exact unOp_input _ _ hin3
        rw [unOp_of_ne _ _ hw3 hin3]
        rw [mem_ctr_inputs] at hin3
        refine hN _ (assocMap_symm_cone hc) ?_ ?_ ?_
        · intro h; exact hw2 ((assocMap x).symm.injective (h.trans s2.symm))
        · intro h; exact hin3 (.inl ((assocMap x).symm.injective (h.trans s23.symm)))
        · intro h; exact hin3 (.inr ((assocMap x).symm.injective (h.trans s33.symm)))
      have rhs : unOp .ctr (2 :: x) (URule.ctr.ink (2 :: x) N) N w = none := by
        by_cases hin2 : w ∈ URule.ctr.digits.map (· :: 2 :: x)
        · exact unOp_input _ _ hin2
        rw [unOp_of_ne _ _ hw2 hin2]
        rw [mem_ctr_inputs] at hin2
        exact hN w hc (fun h => hin2 (.inl h)) (fun h => hin2 (.inr h)) hw3
      rw [lhs, rhs]
    · have hin2 : w ∉ URule.ctr.digits.map (· :: 2 :: x) := by
        rw [mem_ctr_inputs]
        rintro (h | h) <;> exact hc (h ▸ (List.suffix_cons _ _).trans (List.suffix_cons _ _))
      have hin3 : w ∉ URule.ctr.digits.map (· :: 3 :: x) := by
        rw [mem_ctr_inputs]
        rintro (h | h) <;> exact hc (h ▸ (List.suffix_cons _ _).trans (List.suffix_cons _ _))
      rw [unOp_of_ne _ _ hw2 hin2, unOp_of_ne _ _ hw3 hin3, assocMap_symm_of_not hc]

end CtrSound


/-! ## The permutation relation and its soundness -/

/-- The root permutation steps: the 24 families of `LKSTAR.md`, from a good tree. -/
inductive Rotation : MPT → MPT → Prop
  /-- Two unary rules at independent addresses (10 families). -/
  | uu {r s : URule} {x y : Addr} {t : MPT} : Indep x y → MGood (.un r x (.un s y t)) →
      Rotation (.un r x (.un s y t)) (.un s y (.un r x t))
  /-- A unary rule below Mix, from the left or right premise (4 families). -/
  | mixL {s : URule} {y : Addr} {P Q : MPT} : MGood (.mix (.un s y P) Q) →
      Rotation (.mix (.un s y P) Q) (.un s y (.mix P Q))
  | mixR {s : URule} {y : Addr} {P Q : MPT} : MGood (.mix P (.un s y Q)) →
      Rotation (.mix P (.un s y Q)) (.un s y (.mix P Q))
  /-- A unary rule below a conjunction at an independent address (4 families). -/
  | andL {s : URule} {x y : Addr} {P Q : MPT} : Indep x y → MGood (.and x (.un s y P) Q) →
      Rotation (.and x (.un s y P) Q) (.un s y (.and x P Q))
  | andR {s : URule} {x y : Addr} {P Q : MPT} : Indep x y → MGood (.and x P (.un s y Q)) →
      Rotation (.and x P (.un s y Q)) (.un s y (.and x P Q))
  /-- `∧/∧`: the lower conjunction moves into the branch holding its conjunct. -/
  | aa00 {x y : Addr} {P Q R : MPT} : Indep x y → P.concl (0 :: x) ≠ none →
      MGood (.and x (.and y P Q) R) → Rotation (.and x (.and y P Q) R) (.and y (.and x P R) Q)
  | aa01 {x y : Addr} {P Q R : MPT} : Indep x y → Q.concl (0 :: x) ≠ none →
      MGood (.and x (.and y P Q) R) → Rotation (.and x (.and y P Q) R) (.and y P (.and x Q R))
  | aa10 {x y : Addr} {P Q R : MPT} : Indep x y → P.concl (1 :: x) ≠ none →
      MGood (.and x R (.and y P Q)) → Rotation (.and x R (.and y P Q)) (.and y (.and x R P) Q)
  | aa11 {x y : Addr} {P Q R : MPT} : Indep x y → Q.concl (1 :: x) ≠ none →
      MGood (.and x R (.and y P Q)) → Rotation (.and x R (.and y P Q)) (.and y P (.and x R Q))
  /-- `∧/Mix`: Mix moves into either premise of a conjunction. -/
  | ma00 {y : Addr} {P Q R : MPT} : MGood (.mix (.and y P Q) R) →
      Rotation (.mix (.and y P Q) R) (.and y (.mix P R) Q)
  | ma01 {y : Addr} {P Q R : MPT} : MGood (.mix (.and y P Q) R) →
      Rotation (.mix (.and y P Q) R) (.and y P (.mix Q R))
  | ma10 {y : Addr} {P Q R : MPT} : MGood (.mix R (.and y P Q)) →
      Rotation (.mix R (.and y P Q)) (.and y (.mix R P) Q)
  | ma11 {y : Addr} {P Q R : MPT} : MGood (.mix R (.and y P Q)) →
      Rotation (.mix R (.and y P Q)) (.and y P (.mix R Q))
  /-- Mix is commutative and associative. -/
  | mixComm {P Q : MPT} : MGood (.mix P Q) → Rotation (.mix P Q) (.mix Q P)
  | mixAssoc {P Q R : MPT} : MGood (.mix (.mix P Q) R) → Rotation (.mix (.mix P Q) R) (.mix P (.mix Q R))
  /-- Contraction is commutative: exchange the two inputs and everything above them. -/
  | ctrComm {x : Addr} {t : MPT} : MGood (.un .ctr x t) →
      Rotation (.un .ctr x t) (.un .ctr x (t.readdress (commMap x)))
  /-- Contraction is associative: `((a,b),c)` becomes `(a,(b,c))`, with the addresses above
  moved accordingly. -/
  | ctrAssoc {x : Addr} {t : MPT} : MGood (.un .ctr x (.un .ctr (2 :: x) t)) →
      Rotation (.un .ctr x (.un .ctr (2 :: x) t))
        (.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x))))

/-- The 24 rotation families preserve the entire lax drawing. -/
theorem Rotation.sound {t t' : MPT} (h : Rotation t t') : MGood t ∧ t'.WF ∧ PaintEq t t' := by
  cases h with
  | uu hi hg => exact ⟨hg, (sound_uu hi hg).1, Equiv.refl _, fun ι f => (sound_uu hi hg).2 ι f,fun _ _ => rfl⟩
  | mixL hg => exact ⟨hg, (sound_mixL hg).1, Equiv.refl _, fun ι f => (sound_mixL hg).2 ι f,fun _ _ => rfl⟩
  | mixR hg => exact ⟨hg, (sound_mixR hg).1, Equiv.refl _, fun ι f => (sound_mixR hg).2 ι f,fun _ _ => rfl⟩
  | andL hi hg => exact ⟨hg, (sound_andL hi hg).1, Equiv.refl _, fun ι f => (sound_andL hi hg).2 ι f,fun _ _ => rfl⟩
  | andR hi hg => exact ⟨hg, (sound_andR hi hg).1, Equiv.refl _, fun ι f => (sound_andR hi hg).2 ι f,fun _ _ => rfl⟩
  | aa00 hi hP hg =>
    refine ⟨hg, (sound_aa00 hi hP hg).1, swapRight _ _ _, fun ι f => ?_,fun ι f => Set.union_right_comm _ _ _⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_aa00 hi hP hg).2 ι
      (f ∘ Sum.inl ∘ Sum.inl) (f ∘ Sum.inr) (f ∘ Sum.inl ∘ Sum.inr)).trans
      (paint_congr (fun w => ?_)))
    · rcases w with (a | b) | c <;> rfl
    · rcases w with (a | b) | c <;> rfl
  | aa01 hi hQ hg =>
    refine ⟨hg, (sound_aa01 hi hQ hg).1, Equiv.sumAssoc _ _ _, fun ι f => ?_,fun ι f => (Set.union_assoc _ _ _).symm⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_aa01 hi hQ hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr)).trans
      (paint_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with (a | b) | c <;> rfl
  | aa10 hi hP hg =>
    refine ⟨hg, (sound_aa10 hi hP hg).1, (Equiv.sumAssoc _ _ _).symm, fun ι f => ?_,fun ι f => Set.union_assoc _ _ _⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_aa10 hi hP hg).2 ι
      (f ∘ Sum.inl ∘ Sum.inr) (f ∘ Sum.inr) (f ∘ Sum.inl ∘ Sum.inl)).trans
      (paint_congr (fun w => ?_)))
    · rcases w with (a | b) | c <;> rfl
    · rcases w with a | b | c <;> rfl
  | aa11 hi hQ hg =>
    refine ⟨hg, (sound_aa11 hi hQ hg).1, swapLeft _ _ _, fun ι f => ?_,fun ι f => Set.union_left_comm _ _ _⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_aa11 hi hQ hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr) (f ∘ Sum.inr ∘ Sum.inl)).trans
      (paint_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with a | b | c <;> rfl
  | ma00 hg =>
    refine ⟨hg, (sound_ma00 hg).1, swapRight _ _ _, fun ι f => ?_,fun ι f => Set.union_right_comm _ _ _⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_ma00 hg).2 ι
      (f ∘ Sum.inl ∘ Sum.inl) (f ∘ Sum.inr) (f ∘ Sum.inl ∘ Sum.inr)).trans
      (paint_congr (fun w => ?_)))
    · rcases w with (a | b) | c <;> rfl
    · rcases w with (a | b) | c <;> rfl
  | ma01 hg =>
    refine ⟨hg, (sound_ma01 hg).1, Equiv.sumAssoc _ _ _, fun ι f => ?_,fun ι f => (Set.union_assoc _ _ _).symm⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_ma01 hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr)).trans
      (paint_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with (a | b) | c <;> rfl
  | ma10 hg =>
    refine ⟨hg, (sound_ma10 hg).1, (Equiv.sumAssoc _ _ _).symm, fun ι f => ?_,fun ι f => Set.union_assoc _ _ _⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_ma10 hg).2 ι
      (f ∘ Sum.inl ∘ Sum.inr) (f ∘ Sum.inr) (f ∘ Sum.inl ∘ Sum.inl)).trans
      (paint_congr (fun w => ?_)))
    · rcases w with (a | b) | c <;> rfl
    · rcases w with a | b | c <;> rfl
  | ma11 hg =>
    refine ⟨hg, (sound_ma11 hg).1, swapLeft _ _ _, fun ι f => ?_,fun ι f => Set.union_left_comm _ _ _⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_ma11 hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr) (f ∘ Sum.inr ∘ Sum.inl)).trans
      (paint_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with a | b | c <;> rfl
  | mixComm hg =>
    refine ⟨hg, (sound_mixComm hg).1, Equiv.sumComm _ _, fun ι f => ?_,fun ι f => Set.union_comm _ _⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_mixComm hg).2 ι
      (f ∘ Sum.inr) (f ∘ Sum.inl)).trans (paint_congr (fun w => ?_)))
    · rcases w with a | b <;> rfl
    · rcases w with a | b <;> rfl
  | @ctrComm x t hg =>
    refine ⟨hg, (sound_ctrComm hg).1, (MPT.readdressWire _ _).symm, fun ι f => (sound_ctrComm hg).2 ι f,?_⟩
    intro ι f
    have hσ : ∀ y, t.Principals y → ∀ d, commMap x (d :: y) = d :: commMap x y := by
      intro y hy d
      have hy' := hg.not_principal_above (d := 2) (by simp [URule.digits]) hy
      refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
        (fun h => hy' (h ▸ List.suffix_cons d y))
      intro h0
      rw [List.reverse_eq_nil_iff] at h0
      subst h0
      exact hy' (by simp [hw])
    exact forced_readdress (commMap _ ) _ hg.un.1 hσ f
  | @ctrAssoc x t hg =>
    refine ⟨hg, (sound_ctrAssoc hg).1, (MPT.readdressWire _ _).symm,
      fun ι f => (sound_ctrAssoc hg).2 ι f,?_⟩
    intro ι f
    have hgS := hg.un
    have hσ : ∀ y, t.Principals y → ∀ d, assocMap x (d :: y) = d :: assocMap x y := by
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
    exact forced_readdress (assocMap _ ) _ hg.un.un.1 hσ f
  | mixAssoc hg =>
    refine ⟨hg, (sound_mixAssoc hg).1, Equiv.sumAssoc _ _ _, fun ι f => ?_,fun ι f => (Set.union_assoc _ _ _).symm⟩
    refine (paint_congr (fun w => ?_)).trans (((sound_mixAssoc hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr)).trans
      (paint_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with (a | b) | c <;> rfl


lemma Rotation.iso (h : Rotation p q) : Iso p q := h.sound.2.2.iso h.sound.1.1 h.sound.2.1

lemma Rotation.good (h : Rotation p q) : MGood q :=
  ⟨h.sound.2.1,h.sound.2.2.concl.symm ▸ h.sound.1.2⟩

theorem Rotation.context (C : Context) (h : Rotation p q) (w : MGood (C.plug p)) :
    Iso (C.plug p) (C.plug q) :=
  h.iso.context C h.sound.2.2.concl.symm w
    ((plug_good C h.sound.2.2.concl.symm (iff_of_true h.sound.1.1 h.good.1)).mp w)

end PWS.LKStar.Units.Structural.Weak.Marked
end
