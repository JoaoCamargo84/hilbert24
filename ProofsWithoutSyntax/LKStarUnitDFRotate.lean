import ProofsWithoutSyntax.LKStarUnitDFSem

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-! The G4 root permutations with weakening, ∗ and marks allowed in all the premises.
The structural side conditions follow LKStarPerm. The equations use
the same forest identities, instantiated at the typed graph trace. -/

section Sound

variable {r s : URule} {x y : Addr} {t P Q R : FPT}

theorem sound_uu (h : Indep x y) (hg : FGood (.un r x (.un s y t))) :
    (FPT.un s y (.un r x t)).WF ∧
      ∀ (ι : Type) (f : t.Wire → ι), paint (.un s y (.un r x t)) f = paint (.un r x (.un s y t)) f := by
  obtain ⟨⟨⟨wt, hs, hy⟩, hr, hx⟩, -⟩ := hg
  have cr : ∀ d ∈ r.digits, (FPT.un s y t).concl (d :: x) = t.concl (d :: x) := fun d _ =>
    unOp_of_ne _ _ (h.cons_ne d) (h.cons_not_mem_inputs d)
  have cs : ∀ d ∈ s.digits, (FPT.un r x t).concl (d :: y) = t.concl (d :: y) := fun d _ =>
    unOp_of_ne _ _ (h.symm.cons_ne d) (h.symm.cons_not_mem_inputs d)
  refine ⟨⟨⟨wt, ?_, ?_⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · rwa [← r.fseq_congr cr]
  · simp only [FPT.concl] at hx; rwa [unOp_of_ne _ _ h.ne (h.not_mem_inputs s)] at hx
  · simp only [FPT.concl] at cs ⊢; rwa [s.fseq_congr cs]
  · simp only [FPT.concl]; rwa [unOp_of_ne _ _ (Ne.symm h.ne) (h.symm.not_mem_inputs r)]
  · simp only [paint]
    rw [s.fink_congr (N' := paint t f) (fun d _ =>
        unOp_of_ne _ _ (h.symm.cons_ne d) (h.symm.cons_not_mem_inputs d)),
      r.fink_congr (N := unOp s y _ _) (N' := paint t f) (fun d _ =>
        unOp_of_ne _ _ (h.cons_ne d) (h.cons_not_mem_inputs d)),
      unOp_comm h]


lemma mix_ne_none_left {t₁ t₂ : FPT} {z : Addr} (h : t₁.concl z ≠ none) :
    (FPT.mix t₁ t₂).concl z ≠ none := or_ne_none_left h

lemma mix_ne_none_right {t₁ t₂ : FPT} {z : Addr} (h : t₂.concl z ≠ none) :
    (FPT.mix t₁ t₂).concl z ≠ none := by
  simp only [FPT.concl, mixOp]; cases t₁.concl z <;> simp_all

theorem sound_mixL (hg : FGood (.mix (.un s y P) Q)) :
    (FPT.un s y (.mix P Q)).WF ∧
      ∀ (ι : Type) (f : (FPT.mix P Q).Wire → ι),
        paint (.un s y (.mix P Q)) f = paint (.mix (.un s y P) Q) f := by
  obtain ⟨⟨⟨wP, hs, hy⟩, wQ, hd⟩, -⟩ := id hg
  have hyy : (FPT.un s y P).concl y ≠ none := by simpa [FPT.concl] using hs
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
    simp only [FPT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [FPT.concl]
    rwa [s.fseq_congr (Γ' := P.concl) (fun d hd => or_eq_left (hQi _ (by simp [hd])))]
  · simp only [FPT.concl, mixOp, hy, hQy]; rfl
  · have hQi' : ∀ z ∈ s.digits.map (· :: y), paint Q (f ∘ Sum.inr) z = none :=
      fun z hz => paint_eq_none.mpr (hQi z hz)
    simp only [paint]
    rw [s.fink_congr (N' := paint P (f ∘ Sum.inl))
        (fun d hd => or_eq_left (hQi' _ (by simp [hd]))),
      unOp_mixOp_left _ _ _ (paint_eq_none.mpr hQy) hQi']
    rfl

theorem sound_mixR (hg : FGood (.mix P (.un s y Q))) :
    (FPT.un s y (.mix P Q)).WF ∧
      ∀ (ι : Type) (f : (FPT.mix P Q).Wire → ι),
        paint (.un s y (.mix P Q)) f = paint (.mix P (.un s y Q)) f := by
  obtain ⟨⟨wP, ⟨wQ, hs, hy⟩, hd⟩, -⟩ := id hg
  have hyy : (FPT.un s y Q).concl y ≠ none := by simpa [FPT.concl] using hs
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
    simp only [FPT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [FPT.concl]
    rwa [s.fseq_congr (Γ' := Q.concl) (fun d hd => or_eq_right (hPi _ (by simp [hd])))]
  · simp only [FPT.concl, mixOp, hy, hPy]; rfl
  · have hPi' : ∀ z ∈ s.digits.map (· :: y), paint P (f ∘ Sum.inl) z = none :=
      fun z hz => paint_eq_none.mpr (hPi z hz)
    simp only [paint]
    rw [s.fink_congr (N' := paint Q (f ∘ Sum.inr))
        (fun d hd => or_eq_right (hPi' _ (by simp [hd]))),
      unOp_mixOp_right _ _ _ (paint_eq_none.mpr hPy) hPi']
    rfl


lemma and_concl_of_ne {t₁ t₂ : FPT} {z : Addr} (hx : z ≠ x) (h0 : z ≠ 0 :: x) (h1 : z ≠ 1 :: x) :
    (FPT.and x t₁ t₂).concl z = (t₁.concl z).or (t₂.concl z) := andOp_of_ne _ _ _ hx h0 h1

theorem sound_andL (h : Indep x y) (hg : FGood (.and x (.un s y P) Q)) :
    (FPT.un s y (.and x P Q)).WF ∧
      ∀ (ι : Type) (f : (FPT.and x P Q).Wire → ι),
        paint (.un s y (.and x P Q)) f = paint (.and x (.un s y P) Q) f := by
  obtain ⟨⟨⟨wP, hs, hy⟩, wQ, h0, h1, hx1, hx2, hd⟩, -⟩ := id hg
  have hyy : (FPT.un s y P).concl y ≠ none := by simpa [FPT.concl] using hs
  have hQy : Q.concl y = none := (hd y).resolve_left hyy
  have ny : ∀ d, d :: y ≠ x ∧ d :: y ≠ 0 :: x ∧ d :: y ≠ 1 :: x := fun d =>
    ⟨h.symm.cons_ne d, (h.cons_ne_cons 0 d).symm, (h.cons_ne_cons 1 d).symm⟩
  have hty : (FPT.and x (.un s y P) Q).concl y ≠ none := by
    rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1))]
    exact or_ne_none_left hyy
  have hQi : ∀ z ∈ s.digits.map (· :: y), Q.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    have := hg.child_none hty d
    rw [and_concl_of_ne (ny d).1 (ny d).2.1 (ny d).2.2] at this
    exact eq_none_of_or_right this
  have hP0 : P.concl (0 :: x) ≠ none := by
    simp only [FPT.concl] at h0; rwa [unOp_of_ne _ _ (h.cons_ne 0) (h.cons_not_mem_inputs 0)] at h0
  have hPx : P.concl x = none := by
    simp only [FPT.concl] at hx1; rwa [unOp_of_ne _ _ h.ne (h.not_mem_inputs s)] at hx1
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inr (hQi z hz)
    by_cases hzy : z = y
    · exact .inl (hzy ▸ hy)
    have := hd z
    simp only [FPT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, hP0, h1, hPx, hx2, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [FPT.concl]
    rwa [s.fseq_congr (Γ' := P.concl) (fun d hd => by
      rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_left (hQi _ (by simp [hd]))])]
  · rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1)), hy, hQy]
    rfl
  · have hQi' : ∀ z ∈ s.digits.map (· :: y), paint Q (f ∘ Sum.inr) z = none :=
      fun z hz => paint_eq_none.mpr (hQi z hz)
    simp only [paint]
    rw [s.fink_congr (N' := paint P (f ∘ Sum.inl)) (fun d hd => by
        rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_left (hQi' _ (by simp [hd]))]),
      unOp_andOp_left h _ _ _ _ (paint_eq_none.mpr hQy) hQi']
    congr 1
    exact andV_congr _ (unOp_of_ne _ _ (h.cons_ne 0) (h.cons_not_mem_inputs 0)).symm rfl

theorem sound_andR (h : Indep x y) (hg : FGood (.and x P (.un s y Q))) :
    (FPT.un s y (.and x P Q)).WF ∧
      ∀ (ι : Type) (f : (FPT.and x P Q).Wire → ι),
        paint (.un s y (.and x P Q)) f = paint (.and x P (.un s y Q)) f := by
  obtain ⟨⟨wP, ⟨wQ, hs, hy⟩, h0, h1, hx1, hx2, hd⟩, -⟩ := id hg
  have hyy : (FPT.un s y Q).concl y ≠ none := by simpa [FPT.concl] using hs
  have hPy : P.concl y = none := (hd y).resolve_right hyy
  have ny : ∀ d, d :: y ≠ x ∧ d :: y ≠ 0 :: x ∧ d :: y ≠ 1 :: x := fun d =>
    ⟨h.symm.cons_ne d, (h.cons_ne_cons 0 d).symm, (h.cons_ne_cons 1 d).symm⟩
  have hty : (FPT.and x P (.un s y Q)).concl y ≠ none := by
    rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1)), hPy]
    simpa using hyy
  have hPi : ∀ z ∈ s.digits.map (· :: y), P.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    have := hg.child_none hty d
    rw [and_concl_of_ne (ny d).1 (ny d).2.1 (ny d).2.2] at this
    exact eq_none_of_or_left this
  have hQ1 : Q.concl (1 :: x) ≠ none := by
    simp only [FPT.concl] at h1; rwa [unOp_of_ne _ _ (h.cons_ne 1) (h.cons_not_mem_inputs 1)] at h1
  have hQx : Q.concl x = none := by
    simp only [FPT.concl] at hx2; rwa [unOp_of_ne _ _ h.ne (h.not_mem_inputs s)] at hx2
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inl (hPi z hz)
    by_cases hzy : z = y
    · exact .inr (hzy ▸ hy)
    have := hd z
    simp only [FPT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, h0, hQ1, hx1, hQx, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [FPT.concl]
    rwa [s.fseq_congr (Γ' := Q.concl) (fun d hd => by
      rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_right (hPi _ (by simp [hd]))])]
  · rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1)), hy, hPy]
    rfl
  · have hPi' : ∀ z ∈ s.digits.map (· :: y), paint P (f ∘ Sum.inl) z = none :=
      fun z hz => paint_eq_none.mpr (hPi z hz)
    simp only [paint]
    rw [s.fink_congr (N' := paint Q (f ∘ Sum.inr)) (fun d hd => by
        rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_right (hPi' _ (by simp [hd]))]),
      unOp_andOp_right h _ _ _ _ (paint_eq_none.mpr hPy) hPi']
    congr 1
    exact andV_congr _ rfl (unOp_of_ne _ _ (h.cons_ne 1) (h.cons_not_mem_inputs 1)).symm


/-- The facts of a good conjunction. -/
lemma FGood.and_facts {x : Addr} {t₁ t₂ : FPT} (hg : FGood (.and x t₁ t₂)) :
    t₁.concl (0 :: x) ≠ none ∧ t₂.concl (1 :: x) ≠ none ∧ t₁.concl x = none ∧
      t₂.concl x = none ∧ Disj t₁.concl t₂.concl ∧ t₁.concl (1 :: x) = none ∧
      t₂.concl (0 :: x) = none :=
  let ⟨⟨_, _, h0, h1, hx1, hx2, hd⟩, _⟩ := hg
  ⟨h0, h1, hx1, hx2, hd, (hd _).resolve_right h1, (hd _).resolve_left h0⟩

theorem sound_aa00 (h : Indep x y) (hP : P.concl (0 :: x) ≠ none)
    (hg : FGood (.and x (.and y P Q) R)) :
    (FPT.and y (.and x P R) Q).WF ∧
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
  have hty : (FPT.and x (.and y P Q) R).concl y ≠ none := by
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
  · have e := fun {t : FPT} {g : t.Wire → ι} {z : Addr} =>
      (paint_eq_none (t := t) (f := g) (z := z)).mpr
    exact rotv_aa00 combineInk h (paint P fP) (paint Q fQ) (paint R fR) (e hQx) (e hQ0x)
      (e hQ1x) (e hRy) (e hR0y) (e hR1y) (fun z => (hdQR z).imp e e)

lemma ann_none {ι : Type} {t : FPT} {g : t.Wire → ι} {z : Addr} (h : t.concl z = none) :
    paint t g z = none := paint_eq_none.mpr h

/-- Facts inside a good conjunction at `y`. -/
structure Inner (y : Addr) (P Q : FPT) : Prop where
  wP : P.WF
  wQ : Q.WF
  P0y : P.concl (0 :: y) ≠ none
  Q1y : Q.concl (1 :: y) ≠ none
  Py : P.concl y = none
  Qy : Q.concl y = none
  P1y : P.concl (1 :: y) = none
  Q0y : Q.concl (0 :: y) = none
  dPQ : Disj P.concl Q.concl

lemma FGood.inner {y : Addr} {P Q : FPT} (hg : FGood (.and y P Q)) : Inner y P Q :=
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
lemma outer_facts {y : Addr} {P Q R : FPT} (I : Inner y P Q)
    (hAR : ∀ z, (FPT.and y P Q).concl z ≠ none → R.concl z = none)
    (hR0 : R.concl (0 :: y) = none) (hR1 : R.concl (1 :: y) = none) :
    R.concl y = none ∧ Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  have hAy : (FPT.and y P Q).concl y ≠ none := by
    simpa [FPT.concl] using andSeq_live I.P0y I.Q1y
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
lemma aa_left {x y : Addr} {P Q R : FPT} (h : Indep x y) (hg : FGood (.and x (.and y P Q) R)) :
    Inner y P Q ∧ R.WF ∧ R.concl (1 :: x) ≠ none ∧ R.concl x = none ∧ P.concl x = none ∧
      Q.concl x = none ∧ P.concl (1 :: x) = none ∧ Q.concl (1 :: x) = none ∧
      R.concl y = none ∧ R.concl (0 :: y) = none ∧ R.concl (1 :: y) = none ∧
      Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨-, hR1, hAx, hRx, hdAR, hA1, -⟩ := hg.and_facts
  have I := hg.and.1.inner
  have hAy : (FPT.and y P Q).concl y ≠ none := by
    simpa [FPT.concl] using andSeq_live I.P0y I.Q1y
  rw [and_concl_of_ne (nx_of h).1 (nx_of h).2.1 (nx_of h).2.2] at hAx
  rw [and_concl_of_ne (ndx_of h 1).1 (ndx_of h 1).2.1 (ndx_of h 1).2.2] at hA1
  have hty : (FPT.and x (.and y P Q) R).concl y ≠ none := by
    rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2]; exact or_ne_none_left hAy
  have child : ∀ d, R.concl (d :: y) = none := fun d => by
    have := hg.child_none hty d
    rw [and_concl_of_ne (ndy_of h d).1 (ndy_of h d).2.1 (ndy_of h d).2.2] at this
    exact eq_none_of_or_right this
  have O := outer_facts I (fun z hz => (hdAR z).resolve_left hz) (child 0) (child 1)
  exact ⟨I, hg.and.2.1, hR1, hRx, eq_none_of_or_left hAx, eq_none_of_or_right hAx,
    eq_none_of_or_left hA1, eq_none_of_or_right hA1, O.1, child 0, child 1, O.2.1, O.2.2⟩

/-- The facts for `∧/∧` with the inner conjunction in the right premise. -/
lemma aa_right {x y : Addr} {P Q R : FPT} (h : Indep x y) (hg : FGood (.and x R (.and y P Q))) :
    Inner y P Q ∧ R.WF ∧ R.concl (0 :: x) ≠ none ∧ R.concl x = none ∧ P.concl x = none ∧
      Q.concl x = none ∧ P.concl (0 :: x) = none ∧ Q.concl (0 :: x) = none ∧
      R.concl y = none ∧ R.concl (0 :: y) = none ∧ R.concl (1 :: y) = none ∧
      Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨hR0, -, hRx, hAx, hdRA, -, hA0⟩ := hg.and_facts
  have I := hg.and.2.inner
  have hAy : (FPT.and y P Q).concl y ≠ none := by
    simpa [FPT.concl] using andSeq_live I.P0y I.Q1y
  rw [and_concl_of_ne (nx_of h).1 (nx_of h).2.1 (nx_of h).2.2] at hAx
  rw [and_concl_of_ne (ndx_of h 0).1 (ndx_of h 0).2.1 (ndx_of h 0).2.2] at hA0
  have hRy : R.concl y = none := (hdRA y).resolve_right hAy
  have hty : (FPT.and x R (.and y P Q)).concl y ≠ none := by
    rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2, or_eq_right hRy]; exact hAy
  have child : ∀ d, R.concl (d :: y) = none := fun d => by
    have := hg.child_none hty d
    rw [and_concl_of_ne (ndy_of h d).1 (ndy_of h d).2.1 (ndy_of h d).2.2] at this
    exact eq_none_of_or_left this
  have O := outer_facts I (fun z hz => (hdRA z).resolve_right hz) (child 0) (child 1)
  exact ⟨I, hg.and.1.1, hR0, hRx, eq_none_of_or_left hAx, eq_none_of_or_right hAx,
    eq_none_of_or_left hA0, eq_none_of_or_right hA0, O.1, child 0, child 1, O.2.1, O.2.2⟩

/-- Disjointness from a conjunction, case by case. -/
lemma disj_and_of {x : Addr} {S T U : FPT} (hSx : S.concl x = none)
    (hT : ∀ z, S.concl z ≠ none → T.concl z = none)
    (hU : ∀ z, S.concl z ≠ none → U.concl z = none) :
    Disj S.concl (FPT.and x T U).concl := by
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

lemma disj_and_of' {x : Addr} {S T U : FPT} (hSx : S.concl x = none)
    (hT : ∀ z, S.concl z ≠ none → T.concl z = none)
    (hU : ∀ z, S.concl z ≠ none → U.concl z = none) :
    Disj (FPT.and x T U).concl S.concl := fun z => (disj_and_of hSx hT hU z).symm

theorem sound_aa01 (h : Indep x y) (hQ : Q.concl (0 :: x) ≠ none)
    (hg : FGood (.and x (.and y P Q) R)) :
    (FPT.and y P (.and x Q R)).WF ∧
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
    (hg : FGood (.and x R (.and y P Q))) :
    (FPT.and y (.and x R P) Q).WF ∧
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
    (hg : FGood (.and x R (.and y P Q))) :
    (FPT.and y P (.and x R Q)).WF ∧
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
lemma ma_left {y : Addr} {P Q R : FPT} (hg : FGood (.mix (.and y P Q) R)) :
    Inner y P Q ∧ R.WF ∧ R.concl y = none ∧ R.concl (0 :: y) = none ∧
      R.concl (1 :: y) = none ∧ Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨⟨-, wR, hdAR⟩, -⟩ := id hg
  have I := hg.mix.1.inner
  have hAy : (FPT.and y P Q).concl y ≠ none := by
    simpa [FPT.concl] using andSeq_live I.P0y I.Q1y
  have child : ∀ d ∈ [0, 1], R.concl (d :: y) = none := fun d hd => by
    have := hg.child_none (mix_ne_none_left (t₂ := R) hAy) d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact eq_none_of_or_right (a := (FPT.and y P Q).concl (0 :: y)) this
    · exact eq_none_of_or_right (a := (FPT.and y P Q).concl (1 :: y)) this
  have O := outer_facts I (fun z hz => (hdAR z).resolve_left hz) (child 0 (by simp))
    (child 1 (by simp))
  exact ⟨I, wR, O.1, child 0 (by simp), child 1 (by simp), O.2.1, O.2.2⟩

/-- The facts for `Mix/∧` with the conjunction in the right premise of Mix. -/
lemma ma_right {y : Addr} {P Q R : FPT} (hg : FGood (.mix R (.and y P Q))) :
    Inner y P Q ∧ R.WF ∧ R.concl y = none ∧ R.concl (0 :: y) = none ∧
      R.concl (1 :: y) = none ∧ Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨⟨wR, -, hdRA⟩, -⟩ := id hg
  have I := hg.mix.2.inner
  have hAy : (FPT.and y P Q).concl y ≠ none := by
    simpa [FPT.concl] using andSeq_live I.P0y I.Q1y
  have child : ∀ d, R.concl (d :: y) = none := fun d => by
    have := hg.child_none (mix_ne_none_right (t₁ := R) hAy) d
    exact eq_none_of_or_left this
  have O := outer_facts I (fun z hz => (hdRA z).resolve_right hz) (child 0) (child 1)
  exact ⟨I, wR, O.1, child 0, child 1, O.2.1, O.2.2⟩

lemma disj_mix_of {S T U : FPT} (hT : ∀ z, S.concl z ≠ none → T.concl z = none)
    (hU : ∀ z, S.concl z ≠ none → U.concl z = none) : Disj S.concl (FPT.mix T U).concl := by
  intro z
  by_cases hz : S.concl z = none
  · exact .inl hz
  exact .inr (by show (T.concl z).or (U.concl z) = none; rw [hT z hz, hU z hz]; rfl)

theorem sound_ma00 (hg : FGood (.mix (.and y P Q) R)) :
    (FPT.and y (.mix P R) Q).WF ∧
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

theorem sound_ma01 (hg : FGood (.mix (.and y P Q) R)) :
    (FPT.and y P (.mix Q R)).WF ∧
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

theorem sound_ma10 (hg : FGood (.mix R (.and y P Q))) :
    (FPT.and y (.mix R P) Q).WF ∧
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

theorem sound_ma11 (hg : FGood (.mix R (.and y P Q))) :
    (FPT.and y P (.mix R Q)).WF ∧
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

theorem sound_mixComm (hg : FGood (.mix P Q)) :
    (FPT.mix Q P).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι),
        paint (.mix Q P) (Sum.elim fQ fP) = paint (.mix P Q) (Sum.elim fP fQ) := by
  obtain ⟨⟨wP, wQ, hd⟩, -⟩ := hg
  exact ⟨⟨wQ, wP, fun z => (hd z).symm⟩, fun ι fP fQ =>
    (mixOp_comm (paint P fP) (paint Q fQ) (fun z => (hd z).imp ann_none ann_none)).symm⟩

theorem sound_mixAssoc (hg : FGood (.mix (.mix P Q) R)) :
    (FPT.mix P (.mix Q R)).WF ∧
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
lemma FGood.cone_none {r : URule} {x : Addr} {t : FPT} (hg : FGood (.un r x t)) {v : Addr}
    (hv : x <:+ v) (hne : v ≠ x) (hin : v ∉ r.digits.map (· :: x)) : t.concl v = none := by
  by_contra h
  have h1 : (FPT.un r x t).concl v ≠ none := by simpa [FPT.concl, unOp, hne, hin] using h
  exact hne (hg.2 x v hg.un_seq h1 hv).symm

section CtrSound

variable {x : Addr} {t : FPT}

theorem sound_ctrComm (hg : FGood (.un .ctr x t)) :
    (FPT.un .ctr x (t.readdress (commMap x))).WF ∧
      ∀ (ι : Type) (f : (t.readdress (commMap x)).Wire → ι),
        paint (.un .ctr x (t.readdress (commMap x))) f =
          paint (.un .ctr x t) (f ∘ (FPT.readdressWire (commMap x) t).symm) := by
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
  obtain ⟨A, h2, h3⟩ := fctr_seq_ne_none hs
  refine ⟨⟨(wf_readdress _ t hσ).mpr wt, ?_, ?_⟩, fun ι f => ?_⟩
  · rw [hc, fctr_seq_eq (A := A) (by simp only [commMap_symm_two, h3])
      (by simp only [commMap_symm_three, h2])]
    simp
  · rw [hc]; simp only [commMap_symm_self, hx]
  · have e := paint_readdress (commMap x) t hσ f
    refine (congrArg (fun M => unOp .ctr x (URule.ctr.fink x M) M) e).trans ?_
    show _ = unOp .ctr x (URule.ctr.fink x (paint t (f ∘ (FPT.readdressWire (commMap x) t).symm)))
      (paint t (f ∘ (FPT.readdressWire (commMap x) t).symm))
    have hN : ∀ v, x <:+ v → v ≠ x → v ∉ URule.ctr.digits.map (· :: x) →
        paint t (f ∘ (FPT.readdressWire (commMap x) t).symm) v = none :=
      fun v h1 h2 h3 => ann_none (hg.cone_none h1 h2 h3)
    generalize paint t (f ∘ (FPT.readdressWire (commMap x) t).symm) = N at hN ⊢
    have hval : URule.ctr.fink x (fun w => N ((commMap x).symm w)) = URule.ctr.fink x N := by
      rw [fink_ctr, fink_ctr, commMap_symm_two, commMap_symm_three, fctrInk_comm]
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

theorem sound_ctrAssoc (hg : FGood (.un .ctr x (.un .ctr (2 :: x) t))) :
    (FPT.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x)))).WF ∧
      ∀ (ι : Type) (f : (t.readdress (assocMap x)).Wire → ι),
        paint (.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x)))) f =
          paint (.un .ctr x (.un .ctr (2 :: x) t)) (f ∘ (FPT.readdressWire (assocMap x) t).symm) := by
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
  obtain ⟨A, h22, h32⟩ := fctr_seq_ne_none hs2
  have n32 : (3 :: x : Addr) ≠ 2 :: x := by simp
  have n3in : (3 :: x : Addr) ∉ URule.ctr.digits.map (· :: 2 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nxin : (x : Addr) ∉ URule.ctr.digits.map (· :: 2 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nx2 : (x : Addr) ≠ 2 :: x := ne_of_length_ne (by simp only [List.length_cons]; omega)
  have hS2 : (FPT.un .ctr (2 :: x) t).concl (2 :: x) = some A := by
    simp only [FPT.concl, unOp_self]; exact fctr_seq_eq h22 h32
  have hS3 : (FPT.un .ctr (2 :: x) t).concl (3 :: x) = t.concl (3 :: x) := by
    simp only [FPT.concl]; exact unOp_of_ne _ _ n32 n3in
  obtain ⟨B, hB2, hB3⟩ := fctr_seq_ne_none hs
  have h3 : t.concl (3 :: x) = some A := by
    rw [← hS3, hB3, ← hB2, hS2]
  have hx : t.concl x = none := by
    simp only [FPT.concl] at hfx; rwa [unOp_of_ne _ _ nx2 nxin] at hfx
  have hcone : ∀ v, x <:+ v → v ≠ 2 :: 2 :: x → v ≠ 3 :: 2 :: x → v ≠ 3 :: x →
      t.concl v = none := by
    intro v hv h1 h2 h3'
    by_cases hvx : v = x
    · subst hvx; exact hx
    by_cases hv2 : v = 2 :: x
    · subst hv2; exact hf2
    have hin : v ∉ URule.ctr.digits.map (· :: x) := by rw [mem_ctr_inputs]; tauto
    have := hg.cone_none hv hvx hin
    simp only [FPT.concl] at this
    rwa [unOp_of_ne _ _ hv2 (by rw [mem_ctr_inputs]; tauto)] at this
  have s2 := assocMap_symm_2 x
  have s23 := assocMap_symm_23 x
  have s33 := assocMap_symm_33 x
  have s3 := assocMap_symm_3 x
  have sx := assocMap_symm_self x
  have hT3 : (FPT.un .ctr (3 :: x) (t.readdress (assocMap x))).concl (3 :: x) = some A := by
    simp only [FPT.concl, unOp_self]
    rw [hc]; exact fctr_seq_eq (by simp only [s23, h32]) (by simp only [s33, h3])
  have n2in : (2 :: x : Addr) ∉ URule.ctr.digits.map (· :: 3 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nxin3 : (x : Addr) ∉ URule.ctr.digits.map (· :: 3 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nx3 : (x : Addr) ≠ 3 :: x := ne_of_length_ne (by simp only [List.length_cons]; omega)
  have hT2 : (FPT.un .ctr (3 :: x) (t.readdress (assocMap x))).concl (2 :: x) = some A := by
    simp only [FPT.concl]
    rw [unOp_of_ne _ _ (Ne.symm n32) n2in, hc]
    simp only [s2, h22]
  refine ⟨⟨⟨(wf_readdress _ t hσ).mpr wt, ?_, ?_⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · rw [hc, fctr_seq_eq (A := A) (by simp only [s23, h32]) (by simp only [s33, h3])]; simp
  · rw [hc]; simp only [s3, hf2]
  · rw [fctr_seq_eq hT2 hT3]; simp
  · simp only [FPT.concl]
    rw [unOp_of_ne _ _ nx3 nxin3, hc]
    simp only [sx, hx]
  · have e := paint_readdress (assocMap x) t hσ f
    refine (congrArg (fun M => unOp .ctr x
      (URule.ctr.fink x (unOp .ctr (3 :: x) (URule.ctr.fink (3 :: x) M) M))
      (unOp .ctr (3 :: x) (URule.ctr.fink (3 :: x) M) M)) e).trans ?_
    show _ = unOp .ctr x
      (URule.ctr.fink x (unOp .ctr (2 :: x)
        (URule.ctr.fink (2 :: x) (paint t (f ∘ (FPT.readdressWire (assocMap x) t).symm)))
        (paint t (f ∘ (FPT.readdressWire (assocMap x) t).symm))))
      (unOp .ctr (2 :: x)
        (URule.ctr.fink (2 :: x) (paint t (f ∘ (FPT.readdressWire (assocMap x) t).symm)))
        (paint t (f ∘ (FPT.readdressWire (assocMap x) t).symm)))
    have hN : ∀ v, x <:+ v → v ≠ 2 :: 2 :: x → v ≠ 3 :: 2 :: x → v ≠ 3 :: x →
        paint t (f ∘ (FPT.readdressWire (assocMap x) t).symm) v = none :=
      fun v h1 h2 h3 h4 => ann_none (hcone v h1 h2 h3 h4)
    generalize paint t (f ∘ (FPT.readdressWire (assocMap x) t).symm) = N at hN ⊢
    have hM'2 : unOp .ctr (3 :: x) (URule.ctr.fink (3 :: x) (fun w => N ((assocMap x).symm w)))
        (fun w => N ((assocMap x).symm w)) (2 :: x) = N (2 :: 2 :: x) := by
      rw [unOp_of_ne _ _ (Ne.symm n32) n2in, s2]
    have hM'3 : unOp .ctr (3 :: x) (URule.ctr.fink (3 :: x) (fun w => N ((assocMap x).symm w)))
        (fun w => N ((assocMap x).symm w)) (3 :: x) = fctrInk (N (3 :: 2 :: x)) (N (3 :: x)) := by
      rw [unOp_self, fink_ctr, s23, s33]
    have hM2 : unOp .ctr (2 :: x) (URule.ctr.fink (2 :: x) N) N (2 :: x) =
        fctrInk (N (2 :: 2 :: x)) (N (3 :: 2 :: x)) := by
      rw [unOp_self, fink_ctr]
    have hM3 : unOp .ctr (2 :: x) (URule.ctr.fink (2 :: x) N) N (3 :: x) = N (3 :: x) :=
      unOp_of_ne _ _ n32 n3in
    have hval : URule.ctr.fink x (unOp .ctr (3 :: x) (URule.ctr.fink (3 :: x)
        (fun w => N ((assocMap x).symm w))) (fun w => N ((assocMap x).symm w))) =
        URule.ctr.fink x (unOp .ctr (2 :: x) (URule.ctr.fink (2 :: x) N) N) := by
      show fctrInk
          (unOp .ctr (3 :: x) (URule.ctr.fink (3 :: x) (fun w => N ((assocMap x).symm w)))
            (fun w => N ((assocMap x).symm w)) (2 :: x))
          (unOp .ctr (3 :: x) (URule.ctr.fink (3 :: x) (fun w => N ((assocMap x).symm w)))
            (fun w => N ((assocMap x).symm w)) (3 :: x)) =
        fctrInk (unOp .ctr (2 :: x) (URule.ctr.fink (2 :: x) N) N (2 :: x))
          (unOp .ctr (2 :: x) (URule.ctr.fink (2 :: x) N) N (3 :: x))
      rw [hM'2, hM'3, hM2, hM3, fctrInk_assoc]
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
    · have lhs : unOp .ctr (3 :: x) (URule.ctr.fink (3 :: x) (fun w => N ((assocMap x).symm w)))
          (fun w => N ((assocMap x).symm w)) w = none := by
        by_cases hin3 : w ∈ URule.ctr.digits.map (· :: 3 :: x)
        · exact unOp_input _ _ hin3
        rw [unOp_of_ne _ _ hw3 hin3]
        rw [mem_ctr_inputs] at hin3
        refine hN _ (assocMap_symm_cone hc) ?_ ?_ ?_
        · intro h; exact hw2 ((assocMap x).symm.injective (h.trans s2.symm))
        · intro h; exact hin3 (.inl ((assocMap x).symm.injective (h.trans s23.symm)))
        · intro h; exact hin3 (.inr ((assocMap x).symm.injective (h.trans s33.symm)))
      have rhs : unOp .ctr (2 :: x) (URule.ctr.fink (2 :: x) N) N w = none := by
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
inductive Rotation : FPT → FPT → Prop
  /-- Two unary rules at independent addresses (10 families). -/
  | uu {r s : URule} {x y : Addr} {t : FPT} : Indep x y → FGood (.un r x (.un s y t)) →
      Rotation (.un r x (.un s y t)) (.un s y (.un r x t))
  /-- A unary rule below Mix, from the left or right premise (4 families). -/
  | mixL {s : URule} {y : Addr} {P Q : FPT} : FGood (.mix (.un s y P) Q) →
      Rotation (.mix (.un s y P) Q) (.un s y (.mix P Q))
  | mixR {s : URule} {y : Addr} {P Q : FPT} : FGood (.mix P (.un s y Q)) →
      Rotation (.mix P (.un s y Q)) (.un s y (.mix P Q))
  /-- A unary rule below a conjunction at an independent address (4 families). -/
  | andL {s : URule} {x y : Addr} {P Q : FPT} : Indep x y → FGood (.and x (.un s y P) Q) →
      Rotation (.and x (.un s y P) Q) (.un s y (.and x P Q))
  | andR {s : URule} {x y : Addr} {P Q : FPT} : Indep x y → FGood (.and x P (.un s y Q)) →
      Rotation (.and x P (.un s y Q)) (.un s y (.and x P Q))
  /-- `∧/∧`: the lower conjunction moves into the branch holding its conjunct. -/
  | aa00 {x y : Addr} {P Q R : FPT} : Indep x y → P.concl (0 :: x) ≠ none →
      FGood (.and x (.and y P Q) R) → Rotation (.and x (.and y P Q) R) (.and y (.and x P R) Q)
  | aa01 {x y : Addr} {P Q R : FPT} : Indep x y → Q.concl (0 :: x) ≠ none →
      FGood (.and x (.and y P Q) R) → Rotation (.and x (.and y P Q) R) (.and y P (.and x Q R))
  | aa10 {x y : Addr} {P Q R : FPT} : Indep x y → P.concl (1 :: x) ≠ none →
      FGood (.and x R (.and y P Q)) → Rotation (.and x R (.and y P Q)) (.and y (.and x R P) Q)
  | aa11 {x y : Addr} {P Q R : FPT} : Indep x y → Q.concl (1 :: x) ≠ none →
      FGood (.and x R (.and y P Q)) → Rotation (.and x R (.and y P Q)) (.and y P (.and x R Q))
  /-- `∧/Mix`: Mix moves into either premise of a conjunction. -/
  | ma00 {y : Addr} {P Q R : FPT} : FGood (.mix (.and y P Q) R) →
      Rotation (.mix (.and y P Q) R) (.and y (.mix P R) Q)
  | ma01 {y : Addr} {P Q R : FPT} : FGood (.mix (.and y P Q) R) →
      Rotation (.mix (.and y P Q) R) (.and y P (.mix Q R))
  | ma10 {y : Addr} {P Q R : FPT} : FGood (.mix R (.and y P Q)) →
      Rotation (.mix R (.and y P Q)) (.and y (.mix R P) Q)
  | ma11 {y : Addr} {P Q R : FPT} : FGood (.mix R (.and y P Q)) →
      Rotation (.mix R (.and y P Q)) (.and y P (.mix R Q))
  /-- Mix is commutative and associative. -/
  | mixComm {P Q : FPT} : FGood (.mix P Q) → Rotation (.mix P Q) (.mix Q P)
  | mixAssoc {P Q R : FPT} : FGood (.mix (.mix P Q) R) → Rotation (.mix (.mix P Q) R) (.mix P (.mix Q R))
  /-- Contraction is commutative: exchange the two inputs and everything above them. -/
  | ctrComm {x : Addr} {t : FPT} : FGood (.un .ctr x t) →
      Rotation (.un .ctr x t) (.un .ctr x (t.readdress (commMap x)))
  /-- Contraction is associative: `((a,b),c)` becomes `(a,(b,c))`, with the addresses above
  moved accordingly. -/
  | ctrAssoc {x : Addr} {t : FPT} : FGood (.un .ctr x (.un .ctr (2 :: x) t)) →
      Rotation (.un .ctr x (.un .ctr (2 :: x) t))
        (.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x))))

/-- The 24 rotation families preserve the entire lax drawing. -/
theorem Rotation.sound {t t' : FPT} (h : Rotation t t') : FGood t ∧ t'.WF ∧ PaintEq t t' := by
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
    refine ⟨hg, (sound_ctrComm hg).1, (FPT.readdressWire _ _).symm, fun ι f => (sound_ctrComm hg).2 ι f,?_⟩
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
    refine ⟨hg, (sound_ctrAssoc hg).1, (FPT.readdressWire _ _).symm,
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

lemma Rotation.good (h : Rotation p q) : FGood q :=
  ⟨h.sound.2.1,h.sound.2.2.concl.symm ▸ h.sound.1.2⟩

theorem Rotation.context (C : Context) (h : Rotation p q) (w : FGood (C.plug p)) :
    Iso (C.plug p) (C.plug q) :=
  h.iso.context C h.sound.2.2.concl.symm w
    ((plug_good C h.sound.2.2.concl.symm (iff_of_true h.sound.1.1 h.good.1)).mp w)

end PWS.LKStar.Units.Structural.Weak.Full
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

def bound : FPT → ℕ
  | .star => 0
  | .wk _ _ t | .mark _ t => bound t
  | .one _ | .ax .. | .ident .. => 0
  | .un _ y u => max y.length (bound u)
  | .and y u v => max y.length (max (bound u) (bound v))
  | .mix u v => max (bound u) (bound v)

lemma principal_bound {u : FPT} (h : u.Principals z) : z.length ≤ bound u := by
  induction u with
  | one | ax | ident | star => cases h
  | wk _ _ _ ih | mark _ _ ih => exact ih h
  | un r y u ih =>
    rcases h with rfl|h
    · simp [bound]
    exact le_max_of_le_right (ih h)
  | and y u v i j =>
    rcases h with rfl|h|h
    · simp [bound]
    · exact le_max_of_le_right (le_max_of_le_left (i h))
    exact le_max_of_le_right (le_max_of_le_right (j h))
  | mix u v i j => exact h.elim (fun h => le_max_of_le_left (i h)) (fun h => le_max_of_le_right (j h))

def promote (u : FPT) (x : Addr) (c : ℕ) := liftCopy x c (bound u + 1)

lemma promote_main (u : FPT) (x : Addr) (c : ℕ) : promote u x c (c::x) = x :=
  liftCopy_eq x c _ [] (by simp)

lemma promote_out (u : FPT) (c : ℕ) (n : ¬ x <:+ z) : promote u x c z = z :=
  stemMap_of_not _ n

lemma promote_children {u : FPT} {c : ℕ} (h : FGood u) (s : Sole u.concl x c)
    (y : Addr) (hy : u.Principals y) (d : ℕ) :
    promote u x c (d :: y) = d :: promote u x c y := by
  obtain ⟨z,hz,zy⟩ := FPT.exists_root h.1 (FPT.occurs_of_principals hy)
  by_cases n : x <:+ y
  · have eq : z = c :: x := by
      rcases List.suffix_or_suffix_of_suffix n zy with e|e
      · exact s.only _ hz e
      exact h.2 z _ hz s.main (e.trans (List.suffix_cons c x))
    subst z
    obtain ⟨l,rfl⟩ := zy
    have len := principal_bound hy
    simp only [List.length_append,List.length_cons] at len
    unfold promote
    rw [show d :: (l ++ c :: x) = (d :: l) ++ c :: x from rfl,
      liftCopy_eq x c _ (d::l) (by simp; omega), liftCopy_eq x c _ l (by omega)]
    rfl
  have n' : ¬ x <:+ d :: y := by
    intro e
    rcases List.suffix_cons_iff.mp e with rfl|e
    · have eq := h.2 z _ hz s.main (zy.trans ((List.suffix_cons d y).trans (List.suffix_cons c _)))
      subst z
      exact not_cons_suffix_self d y (suffix_of_cons_suffix zy)
    exact n e
  rw [promote_out u c n', promote_out u c n]
/-- The fixed substitution removing one copy digit. -/
def dropCopy (x : Addr) (c : ℕ) (z : Addr) : Addr :=
  if c :: x <:+ z then z.take (z.length - (c :: x).length) ++ x else z

lemma drop_append (x : Addr) (c : ℕ) (l : Addr) :
    dropCopy x c (l ++ c::x) = l ++ x := by
  simp [dropCopy, List.suffix_append]

lemma drop_out {c : ℕ} (n : ¬ x <:+ z) : dropCopy x c z = z := by
  simp [dropCopy,show ¬c :: x <:+ z from fun e => n (suffix_of_cons_suffix e)]

lemma drop_children {c : ℕ} (h : FGood t) (s : Sole t.concl x c)
    (y : Addr) (hy : t.Principals y) (d : ℕ) :
    dropCopy x c (d :: y) = d :: dropCopy x c y := by
  obtain ⟨z,hz,zy⟩ := FPT.exists_root h.1 (FPT.occurs_of_principals hy)
  by_cases n : x <:+ y
  · have eq : z = c :: x := by
      rcases List.suffix_or_suffix_of_suffix n zy with e|e
      · exact s.only _ hz e
      exact h.2 z _ hz s.main (e.trans (List.suffix_cons c x))
    subst z
    obtain ⟨l,rfl⟩ := zy
    rw [show d :: (l ++ c :: x) = (d :: l) ++ c :: x from rfl,
      drop_append,drop_append]
    rfl
  have n' : ¬ x <:+ d :: y := by
    intro e
    rcases List.suffix_cons_iff.mp e with rfl|e
    · have eq := h.2 z _ hz s.main (zy.trans ((List.suffix_cons d y).trans (List.suffix_cons c _)))
      subst z
      exact not_cons_suffix_self d y (suffix_of_cons_suffix zy)
    exact n e
  rw [drop_out n',drop_out n]

lemma readdress_congr {σ τ : Addr → Addr} (h : t.WF)
    (s : ∀ y, t.Principals y → ∀ d, σ (d::y) = d :: σ y)
    (r : ∀ y, t.Principals y → ∀ d, τ (d::y) = d :: τ y)
    (e : ∀ z, t.concl z ≠ none → σ z = τ z) : t.readdress σ = t.readdress τ := by
  induction t with
  | star => rfl
  | one x => simp [FPT.readdress,e x (by simp [FPT.concl,oneOp])]
  | ax x y n =>
    have l := e x (by simp [FPT.concl,axOp])
    have b := e y (by simp [FPT.concl,axOp, show y ≠ x from Ne.symm h])
    simp [FPT.readdress,l,b]
  | ident x y A =>
    have l := e x (by simp [FPT.concl,axOp])
    have b := e y (by simp [FPT.concl,axOp, show y ≠ x from Ne.symm h.2])
    simp [FPT.readdress,l,b]
  | mark x p ih =>
    simp only [FPT.readdress,e x h.2,ih h.1 s r e]
  | wk x A p ih =>
    have m := e x (by simp [FPT.concl,addRoot])
    refine congrArg₂ (fun y u => FPT.wk y A u) m (ih h.1 s r ?_)
    intro z a
    apply e
    by_cases k : z = x <;> simp [FPT.concl,addRoot,k,a]
  | mix p q l b =>
    exact congrArg₂ FPT.mix (l h.1 (fun y m => s y (.inl m)) (fun y m => r y (.inl m))
      (fun z a => e z (mix_ne_none_left a)))
      (b h.2.1 (fun y m => s y (.inr m)) (fun y m => r y (.inr m))
      (fun z a => e z (mix_ne_none_right a)))
  | un u x p ih =>
    have m := e x (by simpa [FPT.concl] using h.2.1)
    refine congrArg₂ (FPT.un u) m (ih h.1 (fun y a => s y (.inr a)) (fun y a => r y (.inr a)) ?_)
    intro z a
    by_cases n : z ∈ Inputs u x
    · obtain ⟨d,_,rfl⟩ := mem_inputs.mp n
      rw [s x (.inl rfl),r x (.inl rfl),m]
    exact e z (wconcl_un_ne_none_of a n h.2.2)
  | and x p q l b =>
    have m := e x (by simpa [FPT.concl] using andSeq_live h.2.2.1 h.2.2.2.1)
    have v (z : Addr) (a : p.concl z ≠ none ∨ q.concl z ≠ none) : σ z = τ z := by
      by_cases k : z = x
      · exact k.symm ▸ m
      by_cases k0 : z = 0::x
      · rw [k0,s x (.inl rfl),r x (.inl rfl),m]
      by_cases k1 : z = 1::x
      · rw [k1,s x (.inl rfl),r x (.inl rfl),m]
      apply e
      simp only [FPT.concl,andOp_of_ne _ _ _ k k0 k1,ne_eq,Option.or_eq_none_iff]
      tauto
    exact congrArg₂ (fun y u => FPT.and y u (q.readdress σ)) m
      (l h.1 (fun y a => s y (.inr (.inl a))) (fun y a => r y (.inr (.inl a)))
        (fun z a => v z (.inl a))) |>.trans
      (congrArg (FPT.and (τ x) (p.readdress τ))
        (b h.2.1 (fun y a => s y (.inr (.inr a))) (fun y a => r y (.inr (.inr a)))
        (fun z a => v z (.inr a))))

lemma readdress_drop {c : ℕ} (h : FGood t) (s : Sole t.concl x c) :
    t.readdress (dropCopy x c) = t.readdress (promote t x c) := by
  apply readdress_congr h.1 (drop_children h s) (promote_children h s)
  intro z a
  by_cases n : x <:+ z
  · rw [s.only z a n,promote_main]
    exact drop_append x c []
  rw [drop_out n,promote_out _ _ n]

end PWS.LKStar.Units.Structural.Weak.Full
end
