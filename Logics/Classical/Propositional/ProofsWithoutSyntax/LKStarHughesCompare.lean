import ProofsWithoutSyntax.LKStarHughesMissed

/-!
# Hughes's reduction and G8a at a literal cut

The two relations have the same results iff neither input has a subproof that
avoids the cut literal. If garbage is collected before the reduction this is
only needed for the inputs that use the cut literal.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Atomic (Port Allowed compose)
open Image (Annals rootsOf)
open Linking

variable {Γ Δ Ω : ASeq} {i j c : Addr} {x : ℕ} {s : Bool} {κ : Type}
variable {f : Compound.Frame Γ Δ Ω i j (lit x s)} {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}

/-! ## The time of collection -/

/-- If both inputs use the cut literal, or neither does, the time does not
matter. -/
theorem even_late (e : Meets P i ↔ Meets Q j) (h : Clear Ω c) :
    EliminateLate f P Q Z ↔ Eliminate f P Q Z :=
  (eliminateLate_literal f h).trans (eliminate_two e c h).symm

theorem even_early (e : Meets P i ↔ Meets Q j) (h : Clear Ω c) :
    EliminateEarly f P Q Z ↔ Eliminate f P Q Z := by
  refine ⟨EliminateEarly.any,fun k => ?_⟩
  rw [eliminate_literal f h] at k
  rw [eliminateEarly_literal f h]
  obtain ⟨K,k,r⟩ := k
  have l : ((ofAnnals P).encode (ofAnnals Q) f h).Lifts Set.univ := by
    have := encode_lifts (X:=ofAnnals P) (Y:=ofAnnals Q) (f:=f) (h:=h) (K:=Set.univ) (J:=Set.univ)
    rw [both_univ] at this
    refine this.mpr ⟨ofAnnals_lifts P,ofAnnals_lifts Q,?_⟩
    rw [ofAnnals_reaches,ofAnnals_reaches]
    exact e
  obtain rfl := kept_total l k
  rw [hub_univ.mpr l]
  exact r

/-- One unused port, garbage collected at the end. -/
theorem missed_right_late (hQ : ¬ Meets Q j) (h : Clear Ω c) : EliminateLate f P Q Z ↔
    (copies (Fin ((ofAnnals P).through i s + 1)) (leftovers f P Q)).Iso (ofAnnals Z) ∨
      (leftovers f P Q).Iso (ofAnnals Z) := by
  have one := (missed_first (X:=ofAnnals P) (frame_facing f) (misses Q hQ)).trans
    (copies_fin _ rfl)
  have two := (missed_second (Y:=ofAnnals P) (frame_facing f).swap (misses Q hQ)).trans
    (mix_comm _ _)
  rw [eliminateLate_literal f h]
  exact or_congr ⟨one.symm.trans,one.trans⟩ ⟨two.symm.trans,two.trans⟩

theorem missed_left_late (hP : ¬ Meets P i) (h : Clear Ω c) : EliminateLate f P Q Z ↔
    (leftovers f P Q).Iso (ofAnnals Z) ∨
      (copies (Fin ((ofAnnals Q).through j (!s) + 1)) (leftovers f P Q)).Iso (ofAnnals Z) := by
  have one := missed_second (Y:=ofAnnals Q) (frame_facing f) (misses P hP)
  have two := (missed_first (X:=ofAnnals Q) (frame_facing f).swap (misses P hP)).trans
    ((copies_congr (Equiv.refl _) (mix_comm _ _)).trans (copies_fin _ rfl))
  rw [eliminateLate_literal f h]
  exact or_congr ⟨one.symm.trans,one.trans⟩ ⟨two.symm.trans,two.trans⟩

/-- An unused port, garbage collected first. -/
theorem missed_early (n : ¬ (Meets P i ∧ Meets Q j)) (h : Clear Ω c) :
    EliminateEarly f P Q Z ↔ (leftovers f P Q).Iso (ofAnnals Z) := by
  let S := (ofAnnals P).encode (ofAnnals Q) f h
  have fine := lifts_iff.mp S.lifts_hub
  have mP : ((ofAnnals P).keep (Sum.inl ⁻¹' S.hub)).Misses i := by
    by_cases hQ : Meets Q j
    · exact (misses P fun hP => n ⟨hP,hQ⟩).keep _
    · intro u e
      exact fine (.inl u.1.val) u.1.property
        (encode_fails (misses_iff.mp (misses Q hQ)) (u:=(u.1.val,u.2)) e)
  have mQ : ((ofAnnals Q).keep (Sum.inr ⁻¹' S.hub)).Misses j := by
    by_cases hP : Meets P i
    · exact (misses Q fun hQ => n ⟨hP,hQ⟩).keep _
    · intro u e
      exact fine (.inr u.1.val) u.1.property
        (encode_fails_right (misses_iff.mp (misses P hP)) (u:=(u.1.val,u.2)) e)
  obtain ⟨a,b⟩ := kept_leftovers (P:=P) (Q:=Q) (f:=f) (h:=h) (K:=S.hub) subset_rfl
  have one := (missed_second (frame_facing f) (Y:=(ofAnnals Q).keep (Sum.inr ⁻¹' S.hub)) mP).trans
    (mix_congr a b)
  have two := ((missed_second (frame_facing f).swap
    (Y:=(ofAnnals P).keep (Sum.inl ⁻¹' S.hub)) mQ).trans (mix_comm _ _)).trans (mix_congr a b)
  rw [eliminateEarly_literal f h]
  constructor
  · rintro (e|e)
    · exact one.symm.trans e
    · exact two.symm.trans e
  · exact fun e => .inl (one.trans e)

/-! ## Counting couples -/

lemma leftovers_lifts : (leftovers f P Q).Lifts Set.univ := by
  have := (mix_lifts (X:=extras (ofAnnals P) i (frame_facing f).left)
    (Z:=extras (ofAnnals Q) j (frame_facing f).right) (K:=Set.univ) (J:=Set.univ)).mpr
      ⟨core_lifts _,core_lifts _⟩
  rwa [both_univ] at this

lemma leftovers_card : Fintype.card (leftovers f P Q).ι =
    Fintype.card (extras (ofAnnals P) i (frame_facing f).left).ι +
      Fintype.card (extras (ofAnnals Q) j (frame_facing f).right).ι := Fintype.card_sum

lemma rest_live (hQ : ¬ Meets Q j) (w : Within Δ Ω j) :
    0 < Fintype.card ((ofAnnals Q).rest j w).ι := by
  obtain ⟨k⟩ := ofAnnals_live Q
  exact Fintype.card_pos_iff.mpr ⟨⟨k,fun b => misses Q hQ (k,b)⟩⟩

lemma extras_rest (hQ : ¬ Meets Q j) (w : Within Δ Ω j) :
    (extras (ofAnnals Q) j w).Iso ((ofAnnals Q).rest j w) :=
  extras_missing (ofAnnals_lifts Q) (misses Q hQ) w

/-- A proof that misses the cut literal is its own spare part. -/
lemma spare_missed (hP : ¬ Meets P i) : Spare P i := by
  obtain ⟨k⟩ := ofAnnals_live P
  exact ⟨Set.univ,⟨k,trivial⟩,ofAnnals_lifts P,misses_iff.mp (misses P hP)⟩

lemma spare_card (w : Within Γ Ω i) :
    Spare P i ↔ 0 < Fintype.card (extras (ofAnnals P) i w).ι := residual_extras w

lemma leftovers_live (n : ¬ (Meets P i ∧ Meets Q j)) : 0 < Fintype.card (leftovers f P Q).ι := by
  rw [leftovers_card]
  by_cases hQ : Meets Q j
  · have := (spare_card (frame_facing f).left).mp (spare_missed fun hP => n ⟨hP,hQ⟩)
    omega
  · have := (spare_card (frame_facing f).right).mp (spare_missed hQ)
    omega

/-- Any number of copies of the leftovers is an Annals proof. -/
lemma copies_proof (n : ¬ (Meets P i ∧ Meets Q j)) (k : ℕ) :
    ∃ Z : Annals Ω, (copies (Fin (k + 1)) (leftovers f P Q)).Iso (ofAnnals Z) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (leftovers_live (f:=f) n)
  have l := copies_lifts (κ:=Fin (k + 1)) (U:=leftovers f P Q) (L:=Set.univ) |>.mpr
    fun _ u _ y b =>
      let ⟨v,_,p,q⟩ := leftovers_lifts (f:=f) (P:=P) (Q:=Q) (u:=u) trivial b
      ⟨v,trivial,p,q⟩
  exact ⟨_,(ofAnnals_proof _ ⟨((0 : Fin (k + 1)),a)⟩ l).symm⟩

/-- Two of the results differ when an unused port faces a used one. -/
lemma copies_ne (n : ¬ (Meets P i ∧ Meets Q j)) {k l : ℕ} (e : (copies (Fin (k + 1))
    (leftovers f P Q)).Iso (copies (Fin (l + 1)) (leftovers f P Q))) : k = l := by
  have h := e.card
  rw [copies_card,copies_card,Fintype.card_fin,Fintype.card_fin] at h
  have := Nat.eq_of_mul_eq_mul_right (leftovers_live (f:=f) n) h
  omega

/-- The time of collection matters iff exactly one input uses the cut
literal. -/
theorem timing_iff (h : Clear Ω c) : (∀ Z, Eliminate f P Q Z ↔ EliminateEarly f P Q Z) ↔
    (Meets P i ↔ Meets Q j) := by
  refine ⟨fun same => ?_,fun e Z => (even_early e h).symm⟩
  by_contra e
  have n : ¬ (Meets P i ∧ Meets Q j) := fun k => e (iff_of_true k.1 k.2)
  obtain ⟨Z,z⟩ := copies_proof (f:=f) n 1
  have r : Eliminate f P Q Z := by
    by_cases hQ : Meets Q j
    · have hP : ¬ Meets P i := fun hP => n ⟨hP,hQ⟩
      exact (missed_left hP h).mpr ⟨1,through_pos f.second hQ,z⟩
    · have hP : Meets P i := by
        by_contra hP; exact e (iff_of_false hP hQ)
      exact (missed_right hQ h).mpr ⟨1,through_pos f.first hP,z⟩
  have q := (missed_early n h).mp ((same Z).mp r)
  exact absurd (copies_ne n (z.trans (q.symm.trans (copies_single _ rfl).symm))) (by omega)

/-! ## G8a with an unused port -/

/-- G8a returns the input that misses the cut. -/
theorem g8a_right (hP : Meets P i) (hQ : ¬ Meets Q j) : Compound.Reduce f P Q Z ↔
    ((ofAnnals Q).rest j (frame_facing f).right).Iso (ofAnnals Z) := by
  have mQ := (misses Q hQ).hits (s:=!s)
  have e := insert_empty (X:=ofAnnals Q) (Y:=ofAnnals P) (frame_facing f).swap
    ⟨fun k => mQ.false k.1⟩
  have ok : Allowed (Port.of Q (a:=x) (s:=!s) f.second) (Port.of P f.first) :=
    fun _ => (port_meets P f.first).mpr hP
  refine (Compound.atomic_agreement f).trans ⟨?_,fun r => .inr ⟨ok,?_⟩⟩
  · rintro (⟨k,_⟩|⟨k,r⟩)
    · exact (hQ ((port_meets Q f.second).mp (k ((port_meets P f.first).mpr hP)))).elim
    · exact e.symm.trans ((separated_compose_swap f P Q k).trans (ofAnnals_iso.mpr r))
  · exact ofAnnals_iso.mp ((separated_compose_swap f P Q ok).symm.trans (e.trans r))

theorem g8a_left (hP : ¬ Meets P i) (hQ : Meets Q j) : Compound.Reduce f P Q Z ↔
    ((ofAnnals P).rest i (frame_facing f).left).Iso (ofAnnals Z) := by
  have mP := (misses P hP).hits (s:=s)
  have e := insert_empty (X:=ofAnnals P) (Y:=ofAnnals Q) (frame_facing f)
    ⟨fun k => mP.false k.1⟩
  have ok : Allowed (Port.of P f.first) (Port.of Q (a:=x) (s:=!s) f.second) :=
    fun _ => (port_meets Q f.second).mpr hQ
  refine (Compound.atomic_agreement f).trans ⟨?_,fun r => .inl ⟨ok,?_⟩⟩
  · rintro (⟨k,r⟩|⟨k,_⟩)
    · exact e.symm.trans ((separated_compose f P Q k).trans (ofAnnals_iso.mpr r))
    · exact (hP ((port_meets P f.first).mp (k ((port_meets Q f.second).mpr hQ)))).elim
  · exact ofAnnals_iso.mp ((separated_compose f P Q ok).symm.trans (e.trans r))

theorem g8a_neither (hP : ¬ Meets P i) (hQ : ¬ Meets Q j) : Compound.Reduce f P Q Z ↔
    ((ofAnnals P).rest i (frame_facing f).left).Iso (ofAnnals Z) ∨
      ((ofAnnals Q).rest j (frame_facing f).right).Iso (ofAnnals Z) := by
  have mP := (misses P hP).hits (s:=s)
  have mQ := (misses Q hQ).hits (s:=!s)
  have a := insert_empty (X:=ofAnnals P) (Y:=ofAnnals Q) (frame_facing f)
    ⟨fun k => mP.false k.1⟩
  have b := insert_empty (X:=ofAnnals Q) (Y:=ofAnnals P) (frame_facing f).swap
    ⟨fun k => mQ.false k.1⟩
  have ok : Allowed (Port.of P f.first) (Port.of Q (a:=x) (s:=!s) f.second) :=
    fun k => (hP ((port_meets P f.first).mp k)).elim
  have ok' : Allowed (Port.of Q (a:=x) (s:=!s) f.second) (Port.of P f.first) :=
    fun k => (hQ ((port_meets Q f.second).mp k)).elim
  refine (Compound.atomic_agreement f).trans (or_congr ⟨?_,fun r => ⟨ok,?_⟩⟩
    ⟨?_,fun r => ⟨ok',?_⟩⟩)
  · exact fun ⟨k,r⟩ => a.symm.trans ((separated_compose f P Q k).trans (ofAnnals_iso.mpr r))
  · exact ofAnnals_iso.mp ((separated_compose f P Q ok).symm.trans (a.trans r))
  · exact fun ⟨k,r⟩ => b.symm.trans ((separated_compose_swap f P Q k).trans (ofAnnals_iso.mpr r))
  · exact ofAnnals_iso.mp ((separated_compose_swap f P Q ok').symm.trans (b.trans r))

/-! ## The comparison -/

lemma leftovers_right (hQ : ¬ Meets Q j) (a : ¬ Spare P i) :
    (leftovers f P Q).Iso ((ofAnnals Q).rest j (frame_facing f).right) := by
  rw [spare_card (frame_facing f).left,not_lt,Nat.le_zero,Fintype.card_eq_zero_iff] at a
  exact (empty_mix _ a).trans (extras_rest hQ _)

lemma leftovers_left (hP : ¬ Meets P i) (a : ¬ Spare Q j) :
    (leftovers f P Q).Iso ((ofAnnals P).rest i (frame_facing f).left) := by
  rw [spare_card (frame_facing f).right,not_lt,Nat.le_zero,Fintype.card_eq_zero_iff] at a
  exact (mix_empty _ a).trans (extras_rest hP _)

lemma right_shared (hQ : ¬ Meets Q j) {k : ℕ} (e : (copies (Fin (k + 1)) (leftovers f P Q)).Iso
    ((ofAnnals Q).rest j (frame_facing f).right)) : k = 0 ∧ ¬ Spare P i := by
  have h := e.card
  have q := (extras_rest hQ (frame_facing f).right).card
  have live := rest_live hQ (frame_facing f).right
  rw [copies_card,Fintype.card_fin,leftovers_card,q,Nat.succ_mul] at h
  rw [spare_card (frame_facing f).left]
  have z : k * (Fintype.card (extras (ofAnnals P) i (frame_facing f).left).ι +
      Fintype.card ((ofAnnals Q).rest j (frame_facing f).right).ι) = 0 := by omega
  exact ⟨(Nat.mul_eq_zero.mp z).resolve_right (by omega),by omega⟩

lemma left_shared (hP : ¬ Meets P i) {k : ℕ} (e : (copies (Fin (k + 1)) (leftovers f P Q)).Iso
    ((ofAnnals P).rest i (frame_facing f).left)) : k = 0 ∧ ¬ Spare Q j := by
  have h := e.card
  have q := (extras_rest hP (frame_facing f).left).card
  have live := rest_live hP (frame_facing f).left
  rw [copies_card,Fintype.card_fin,leftovers_card,q,Nat.succ_mul] at h
  rw [spare_card (frame_facing f).right]
  have z : k * (Fintype.card ((ofAnnals P).rest i (frame_facing f).left).ι +
      Fintype.card (extras (ofAnnals Q) j (frame_facing f).right).ι) = 0 := by omega
  exact ⟨(Nat.mul_eq_zero.mp z).resolve_right (by omega),by omega⟩

/-- If only P uses the cut literal, a result is shared iff P has no spare
part. -/
theorem shared_right (hP : Meets P i) (hQ : ¬ Meets Q j) (h : Clear Ω c) :
    (∃ Z, Eliminate f P Q Z ∧ Compound.Reduce f P Q Z) ↔ ¬ Spare P i := by
  constructor
  · rintro ⟨Z,e,r⟩
    obtain ⟨k,_,e⟩ := (missed_right hQ h).mp e
    exact (right_shared hQ (e.trans ((g8a_right hP hQ).mp r).symm)).2
  · intro a
    obtain ⟨Z,z⟩ := copies_proof (f:=f) (P:=P) (Q:=Q) (fun k => hQ k.2) 0
    refine ⟨Z,(missed_right hQ h).mpr ⟨0,Nat.zero_le _,z⟩,(g8a_right hP hQ).mpr ?_⟩
    exact (leftovers_right hQ a).symm.trans ((copies_single _ rfl).symm.trans z)

theorem shared_left (hP : ¬ Meets P i) (hQ : Meets Q j) (h : Clear Ω c) :
    (∃ Z, Eliminate f P Q Z ∧ Compound.Reduce f P Q Z) ↔ ¬ Spare Q j := by
  constructor
  · rintro ⟨Z,e,r⟩
    obtain ⟨k,_,e⟩ := (missed_left hP h).mp e
    exact (left_shared hP (e.trans ((g8a_left hP hQ).mp r).symm)).2
  · intro a
    obtain ⟨Z,z⟩ := copies_proof (f:=f) (P:=P) (Q:=Q) (fun k => hP k.1) 0
    refine ⟨Z,(missed_left hP h).mpr ⟨0,Nat.zero_le _,z⟩,(g8a_left hP hQ).mpr ?_⟩
    exact (leftovers_left hP a).symm.trans ((copies_single _ rfl).symm.trans z)

/-- If no input uses the cut literal, Hughes's reduction keeps both and G8a
one of them. -/
theorem shared_neither (hP : ¬ Meets P i) (hQ : ¬ Meets Q j) (h : Clear Ω c) :
    ¬ ∃ Z, Eliminate f P Q Z ∧ Compound.Reduce f P Q Z := by
  rintro ⟨Z,e,r⟩
  obtain ⟨k,_,e⟩ := (missed_right hQ h).mp e
  rcases (g8a_neither hP hQ).mp r with r|r
  · exact (left_shared hP (e.trans r.symm)).2 (spare_missed hQ)
  · exact (right_shared hQ (e.trans r.symm)).2 (spare_missed hP)

/-- At a literal cut Hughes's reduction and G8a have the same results iff
neither input has a subproof that avoids the cut literal. -/
theorem agreement (h : Clear Ω c) : (∀ Z, Eliminate f P Q Z ↔ Compound.Reduce f P Q Z) ↔
    ¬ Spare P i ∧ ¬ Spare Q j := by
  by_cases both : Meets P i ∧ Meets Q j
  · exact agree_iff both.1 both.2 h
  refine iff_of_false (fun same => ?_) fun k =>
    both ⟨by_contra fun a => k.1 (spare_missed a),by_contra fun a => k.2 (spare_missed a)⟩
  by_cases hP : Meets P i
  · have hQ : ¬ Meets Q j := fun hQ => both ⟨hP,hQ⟩
    obtain ⟨Z,z⟩ := copies_proof (f:=f) both 1
    have r := (same Z).mp ((missed_right hQ h).mpr ⟨1,through_pos f.first hP,z⟩)
    exact absurd (right_shared hQ (z.trans ((g8a_right hP hQ).mp r).symm)).1 one_ne_zero
  by_cases hQ : Meets Q j
  · obtain ⟨Z,z⟩ := copies_proof (f:=f) both 1
    have r := (same Z).mp ((missed_left hP h).mpr ⟨1,through_pos f.second hQ,z⟩)
    exact absurd (left_shared hP (z.trans ((g8a_left hP hQ).mp r).symm)).1 one_ne_zero
  · obtain ⟨Z,z⟩ := copies_proof (f:=f) both 0
    have e := (missed_right hQ h).mpr ⟨0,Nat.zero_le _,z⟩
    exact shared_neither hP hQ h ⟨Z,e,(same Z).mp e⟩

/-- With garbage collected first, only the inputs that use the cut literal
need to have no spare part, and one input must use it. -/
theorem early_agreement (h : Clear Ω c) :
    (∀ Z, EliminateEarly f P Q Z ↔ Compound.Reduce f P Q Z) ↔
      (Meets P i ∨ Meets Q j) ∧ (Meets P i → ¬ Spare P i) ∧ (Meets Q j → ¬ Spare Q j) := by
  by_cases both : Meets P i ∧ Meets Q j
  · rw [forall_congr' fun Z => iff_congr (even_early (iff_of_true both.1 both.2) h) Iff.rfl,
      agree_iff both.1 both.2 h]
    exact ⟨fun k => ⟨.inl both.1,fun _ => k.1,fun _ => k.2⟩,fun k => ⟨k.2.1 both.1,k.2.2 both.2⟩⟩
  obtain ⟨Z,z⟩ := copies_proof (f:=f) both 0
  have early := (missed_early both h).mpr ((copies_single _ rfl).symm.trans z)
  by_cases hP : Meets P i
  · have hQ : ¬ Meets Q j := fun hQ => both ⟨hP,hQ⟩
    constructor
    · intro same
      refine ⟨.inl hP,fun _ => ?_,fun k => (hQ k).elim⟩
      exact (shared_right hP hQ h).mp ⟨Z,early.any,(same Z).mp early⟩
    · rintro ⟨_,a,_⟩ Z
      have e := leftovers_right (f:=f) hQ (a hP)
      rw [missed_early both h,g8a_right hP hQ]
      exact ⟨e.symm.trans,e.trans⟩
  by_cases hQ : Meets Q j
  · constructor
    · intro same
      refine ⟨.inr hQ,fun k => (hP k).elim,fun _ => ?_⟩
      exact (shared_left hP hQ h).mp ⟨Z,early.any,(same Z).mp early⟩
    · rintro ⟨_,_,a⟩ Z
      have e := leftovers_left (f:=f) hP (a hQ)
      rw [missed_early both h,g8a_left hP hQ]
      exact ⟨e.symm.trans,e.trans⟩
  · refine iff_of_false (fun same => ?_) fun k => k.1.elim hP hQ
    exact shared_neither hP hQ h ⟨Z,early.any,(same Z).mp early⟩

end PWS.LKStar.Hughes
