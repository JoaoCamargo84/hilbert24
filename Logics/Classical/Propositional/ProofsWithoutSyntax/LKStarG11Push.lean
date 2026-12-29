import ProofsWithoutSyntax.LKStarG11Near

/-! # Every scheme beside a weakened conjunction

Marks on roots can be pushed to the axioms (`push`), so every proof has a form with marks on
axioms only (`hat`). Beside a weakened conjunction the kept rules then give every step of the
family of 43 schemes between proofs without Mix and `∗` (`near_of_walk`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Small

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free

variable {Γ : ASeq} {p q t u v : MPT} {x y z w a b : Addr} {A B C D E F : Formula} {r : URule}
  {n m : ℕ} {f g : Addr → Prop}

lemma concl_kill : (kill f p).concl = p.concl := by
  induction p with
  | ax a b n => simp only [kill]; split_ifs <;> rfl
  | star | mark => rfl
  | wk _ _ _ i | un _ _ _ i => simp only [kill,MPT.concl,i]
  | and _ _ _ i j | mix _ _ i j => simp only [kill,MPT.concl,i,j]

lemma occurs_kill : (kill f p).Occurs z ↔ p.Occurs z := by
  induction p with
  | ax a b n => simp only [kill]; split_ifs <;> simp [dax,MPT.Occurs]
  | star | mark => rfl
  | wk _ _ _ i | un _ _ _ i => simp only [kill,MPT.Occurs,i]
  | and _ _ _ i j | mix _ _ i j => simp only [kill,MPT.Occurs,i,j]

lemma good_mark_root (h : MGood (.mark y p)) : p.concl y ≠ none := h.1.2

/-- Marks with the same set of closed axioms. -/
lemma marks_push {l : List Addr} (k : Nrm p)
    (i : ∀ (g : Addr → Prop) (y : Addr), MGood (.mark y (kill g p)) →
      Near E F (.mark y (kill g p)) (kill (y <:+ ·) (kill g p)))
    (h : MGood (marks l (kill g p))) :
    Near E F (marks l (kill g p)) (kill (fun z => (∃ i ∈ l, i <:+ z) ∨ g z) p) := by
  induction l with
  | nil =>
    rw [kill_congr (f := fun z => (∃ i ∈ [], i <:+ z) ∨ g z) (g := g) (fun z _ => by simp)]
    exact .refl _
  | cons c l ih =>
    have a := ih h.mark
    have b := (a.mark (x := c)).good h
    refine a.mark.trans ((i _ _ b).trans ?_)
    rw [kill_kill k,kill_congr (g := fun z => (∃ i ∈ c::l, i <:+ z) ∨ g z)
      (fun z _ => by simp [or_assoc])]
    exact .refl _

/-- A root of one premise is not below an occurrence of the other. -/
lemma other_side (h : MGood (.and x p q)) (m : (MPT.and x p q).concl y ≠ none) (n : y ≠ x)
    (k : t.concl y = none) (s : ∀ z, t.concl z ≠ none → z = 0::x ∨ z = 1::x ∨
      (MPT.and x p q).concl z ≠ none) (g : MGood t) (o : t.Occurs z) : ¬ y <:+ z := by
  have d := roots_indep h.2 h.and_self m n.symm
  refine not_above g (fun c hc => ?_) o
  rcases s c hc with rfl | rfl | e
  · exact ⟨fun e => (List.suffix_cons_iff.mp e).elim (d.symm.ne_cons 0) d.2,
      fun e => d.1 ((List.suffix_cons _ _).trans e)⟩
  · exact ⟨fun e => (List.suffix_cons_iff.mp e).elim (d.symm.ne_cons 1) d.2,
      fun e => d.1 ((List.suffix_cons _ _).trans e)⟩
  · exact roots_indep h.2 m e (by rintro rfl; exact hc k)

lemma rootsL (h : MGood (.and x p q)) (m : p.concl z ≠ none) :
    z = 0::x ∨ (z ≠ 1::x ∧ (MPT.and x p q).concl z ≠ none) := by
  by_cases e : z = 0::x
  · exact .inl e
  have n : z ≠ x := by rintro rfl; exact m h.1.2.2.2.2.1
  have k : z ≠ 1::x := by
    rintro rfl; exact (h.1.2.2.2.2.2.2 _).elim m h.1.2.2.2.1
  exact .inr ⟨k,by rw [and_concl_of_ne n e k]; exact or_ne_none_left m⟩

lemma rootsR (h : MGood (.and x p q)) (m : q.concl z ≠ none) :
    z = 1::x ∨ (z ≠ 0::x ∧ (MPT.and x p q).concl z ≠ none) := by
  by_cases e : z = 1::x
  · exact .inl e
  have n : z ≠ x := by rintro rfl; exact m h.1.2.2.2.2.2.1
  have k : z ≠ 0::x := by
    rintro rfl; exact (h.1.2.2.2.2.2.2 _).elim h.1.2.2.1 m
  refine .inr ⟨k,?_⟩
  rw [and_concl_of_ne n k e]
  have l := (h.1.2.2.2.2.2.2 z).resolve_right m
  simpa [l] using m

lemma aboveL (h : MGood (.and x p q)) (o : p.Occurs z) : 0::x <:+ z ↔ x <:+ z := by
  refine ⟨(List.suffix_cons _ _).trans,fun s => ?_⟩
  obtain ⟨c,hc,e⟩ := MPT.exists_root h.and.1.1 o
  rcases rootsL h hc with rfl | ⟨-,m⟩
  · exact e
  have n : c ≠ x := by rintro rfl; exact hc h.1.2.2.2.2.1
  have d := roots_indep h.2 h.and_self m n.symm
  exact ((List.suffix_or_suffix_of_suffix s e).elim d.1 d.2).elim

lemma aboveR (h : MGood (.and x p q)) (o : q.Occurs z) : 1::x <:+ z ↔ x <:+ z := by
  refine ⟨(List.suffix_cons _ _).trans,fun s => ?_⟩
  obtain ⟨c,hc,e⟩ := MPT.exists_root h.and.2.1 o
  rcases rootsR h hc with rfl | ⟨-,m⟩
  · exact e
  have n : c ≠ x := by rintro rfl; exact hc h.1.2.2.2.2.2.1
  have d := roots_indep h.2 h.and_self m n.symm
  exact ((List.suffix_or_suffix_of_suffix s e).elim d.1 d.2).elim

/-- **A mark can be pushed to the axioms.** -/
theorem push (k : Nrm p) (g : Addr → Prop) (y : Addr) (h : MGood (.mark y (kill g p))) :
    Near E F (.mark y (kill g p)) (kill (y <:+ ·) (kill g p)) := by
  induction k generalizing g y with
  | @ax a b n =>
    have m := h.1.2
    rw [concl_kill] at m
    have c : y = a ∨ y = b := by
      by_contra c
      push Not at c
      exact m (by simp [MPT.concl,axOp,c.1,c.2])
    by_cases d : g a ∨ g b
    · rw [show kill g (.ax a b n) = dax a b n from ite_eq_left d] at h ⊢
      exact near_idem_leaf c h
    rw [show kill g (.ax a b n) = .ax a b n from ite_eq_right d] at h ⊢
    rw [show kill (y <:+ ·) (.ax a b n) = dax a b n from ite_eq_left (by
      rcases c with rfl | rfl
      · exact .inl (List.suffix_refl _)
      · exact .inr (List.suffix_refl _))]
    rcases c with rfl | rfl
    · exact .refl _
    · exact .route (Route.rule .flip) h
  | @dax a b n =>
    have m := h.1.2
    have c : y = a ∨ y = b := by
      by_contra c
      push Not at c
      exact m (by simp [kill,dax,MPT.concl,axOp,c.1,c.2])
    exact near_idem_leaf c h
  | @wk x A p k i =>
    by_cases e : y = x
    · subst y
      have a : MGood (.wk x A (kill g p)) := h.mark
      have s : kill (x <:+ ·) (.wk x A (kill g p)) = .wk x A (kill g p) := by
        change MPT.wk x A (kill (x <:+ ·) (kill g p)) = _
        rw [kill_none k.kill fun z o => not_above a.wk (fun c hc => a.apart c hc) o]
      change Near E F (.mark x (.wk x A (kill g p))) (kill (x <:+ ·) (.wk x A (kill g p)))
      rw [s]
      exact .route (Route.rule .m3) h
    · have a := Near.route (E := E) (F := F) (Route.rule (.m2wk e)) h
      exact a.trans (i g y (a.good h).wk).wk
  | @un r x p k i =>
    by_cases e : y = x
    · subst y
      have a := Near.route (E := E) (F := F) Route.m2un h
      have b := marks_push k i (a.good h).un
      refine a.trans (b.un.trans ?_)
      change Near E F _ (.un r x (kill (x <:+ ·) (kill g p)))
      rw [kill_kill k]
      have w : MGood (.un r x (kill g p)) := h.mark
      rw [kill_congr (g := fun z => x <:+ z ∨ g z) fun z o => by
        rw [above_inputs w (occurs_kill.mpr o)]]
      exact .refl _
    · have a := Near.route (E := E) (F := F) (Route.m2side e) h
      exact a.trans (i g y (a.good h).un).un
  | @and x p q k l i j =>
    have w : MGood (.and x (kill g p) (kill g q)) := h.mark
    by_cases e : y = x
    · subst y
      have a := Near.route (E := E) (F := F) (Route.rule .m2and) h
      have b := a.good h
      refine a.trans ((i g _ b.and.1).andL.trans ((j g _ b.and.2).andR.trans ?_))
      change Near E F _ (.and x (kill (x <:+ ·) (kill g p)) (kill (x <:+ ·) (kill g q)))
      rw [kill_congr (f := (0::x <:+ ·)) (g := (x <:+ ·)) fun z o => aboveL w o,
        kill_congr (f := (1::x <:+ ·)) (g := (x <:+ ·)) fun z o => aboveR w o]
      exact .refl _
    · have m : (MPT.and x (kill g p) (kill g q)).concl y ≠ none := h.1.2
      change Near E F _ (.and x (kill (y <:+ ·) (kill g p)) (kill (y <:+ ·) (kill g q)))
      have d := roots_indep w.2 w.and_self m (Ne.symm e)
      have c := m
      rw [and_concl_of_ne e (d.symm.ne_cons 0) (d.symm.ne_cons 1)] at c
      by_cases c₁ : (kill g p).concl y = none
      · have c₂ : (kill g q).concl y ≠ none := by simpa [c₁] using c
        rw [kill_none k.kill fun z o => other_side w m e c₁
          (fun z hz => (rootsL w hz).imp_right fun s => .inr s.2) w.and.1 o]
        have a := Near.route (E := E) (F := F) (Route.rule (.m2andR c₂ (d.symm.ne_cons 1))) h
        exact a.trans (j g y (a.good h).and.2).andR
      · have c₂ := (w.1.2.2.2.2.2.2 y).resolve_left c₁
        rw [kill_none (p := kill g q) l.kill fun z o => other_side w m e c₂
          (fun z hz => .inr ((rootsR w hz).imp_right fun s => s.2)) w.and.2 o]
        have a := Near.route (E := E) (F := F) (Route.rule (.m2andL c₁ (d.symm.ne_cons 0))) h
        exact a.trans (i g y (a.good h).and.1).andL

/-! ## The form with marks on axioms -/

def hat : MPT → MPT
  | .mark y p => kill (y <:+ ·) (hat p)
  | .ax a b n => .ax a b n
  | .star => .star
  | .wk x A p => .wk x A (hat p)
  | .un r x p => .un r x (hat p)
  | .and x p q => .and x (hat p) (hat q)
  | .mix p q => .mix (hat p) (hat q)

lemma nrm_hat (k : Plain p) : Nrm (hat p) := by
  induction p with
  | ax => exact .ax
  | star => exact k.1.elim
  | mix => exact absurd k.2 (by simp [mMixes])
  | wk _ _ _ i => exact .wk (i k)
  | un _ _ _ i => exact .un (i k)
  | mark _ _ i => exact (i k).kill
  | and _ _ _ i j =>
    obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp k.2
    exact .and (i ⟨k.1.1,a⟩) (j ⟨k.1.2,b⟩)

lemma push_nrm (k : Nrm p) (h : MGood (.mark y p)) :
    Near E F (.mark y p) (kill (y <:+ ·) p) := by
  have e : kill (fun _ => False) p = p := kill_none k (by simp)
  have a := push (E := E) (F := F) k (fun _ => False) y (by rwa [e])
  rwa [e] at a

theorem near_hat (k : Plain p) (h : MGood p) : Near E F p (hat p) := by
  induction p with
  | ax => exact .refl _
  | star => exact k.1.elim
  | mix => exact absurd k.2 (by simp [mMixes])
  | wk _ _ _ i => exact (i k h.wk).wk
  | un _ _ _ i => exact (i k h.un).un
  | mark y p i =>
    have a := (i k h.mark).mark (x := y)
    exact a.trans (push_nrm (nrm_hat (p := p) k) (a.good h))
  | and _ _ _ i j =>
    obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp k.2
    exact (i ⟨k.1.1,a⟩ h.and.1).andL.trans (j ⟨k.1.2,b⟩ h.and.2).andR

/-! ## Every step -/

lemma near_rule (s : FRule p q) (k : Plain p) (l : Plain q) (h : MGood p) : Near E F p q := by
  have no {a b : MPT} (h : mMixes (.mix a b) = 0) : False := by simp [mMixes] at h
  have hats (e : hat p = hat q) : Near E F p q :=
    (near_hat k h).trans (e ▸ (near_hat l (s.law h |>.1 |> fun w =>
      ⟨w,(s.law h).2.1 ▸ h.2⟩)).symm)
  cases s with
  | o2 b => exact .route (Route.o2 b) h
  | ww => exact .route (Route.rule .ww) h
  | wun b => exact .route (Route.wun b) h
  | wmixL | wmixR | m2mixL | m2mixR | absorb => exact (no k.2).elim
  | o4 => exact (no (show mMixes (.mix _ _) = 0 from l.2)).elim
  | wandL b => exact .route (Route.rule (.wandL b)) h
  | wandR b => exact .route (Route.rule (.wandR b)) h
  | o3a => exact .route (Route.rule .o3a) h
  | o3b => exact .route (Route.rule .o3b) h
  | o3c => exact .route Route.o3c h
  | o3d => exact .route (Route.rule .o3d) h
  | m2un => exact .route Route.m2un h
  | m2side n => exact .route (Route.m2side n) h
  | m2wk n => exact .route (Route.rule (.m2wk n)) h
  | m2and => exact .route (Route.rule .m2and) h
  | m2andL a n => exact .route (Route.rule (.m2andL a n)) h
  | m2andR a n => exact .route (Route.rule (.m2andR a n)) h
  | @m2comm x y p =>
    refine hats ?_
    have n := nrm_hat (p := p) k
    simp only [hat,kill_kill n]
    exact kill_congr fun z _ => or_comm
  | @m2idem x p =>
    refine hats ?_
    have n := nrm_hat (p := p) k
    simp only [hat,kill_kill n,or_self]
  | m3 => exact .route (Route.rule .m3) h
  | m1R => exact .route Route.m1R h
  | m1L => exact .route Route.m1L h
  | flip => exact .route (Route.rule .flip) h
  | exch => exact near_exch h
  | m6R => exact .route (Route.rule .m6R) h
  | m6L => exact .route (Route.rule .m6L) h

lemma plain_plug {C : Context} (k : Plain (C.plug p)) : Plain p := by
  induction C with
  | hole => exact k
  | wk _ _ _ i | un _ _ _ i | mark _ _ i => exact i k
  | andL _ _ _ i => exact i ⟨k.1.1,(Nat.add_eq_zero_iff.mp k.2).1⟩
  | andR _ _ _ i => exact i ⟨k.1.2,(Nat.add_eq_zero_iff.mp k.2).2⟩
  | mixL => exact absurd k.2 (by simp [Context.plug,mMixes])
  | mixR => exact absurd k.2 (by simp [Context.plug,mMixes])

lemma near_fstep (s : FStep p q) (k : Plain p) (l : Plain q) (h : MGood p) : Near E F p q := by
  induction s with
  | rule m _ => exact near_rule m k l h
  | perm m => exact .walk (Walk.perm m)
  | ctx C _ i => exact (i (plain_plug k) (plain_plug l) (Context.good h)).ctx C k.2

lemma near_step (s : FreeMF.GStep p q) (k : Plain p) (l : Plain q) (h : MGood p) :
    Near E F p q := by
  induction s with
  | free m => exact near_fstep m k l h
  | exchange =>
    exact .route (exchange ⟨k.1.1,(Nat.add_eq_zero_iff.mp k.2).1⟩
      ⟨k.1.2,(Nat.add_eq_zero_iff.mp k.2).2⟩) h
  | swap =>
    exact .route (swap ⟨k.1.1,(Nat.add_eq_zero_iff.mp k.2).1⟩
      ⟨k.1.2,(Nat.add_eq_zero_iff.mp k.2).2⟩) h
  | absorb => exact .route (Route.rule .drop) h
  | ctx C _ i => exact (i (plain_plug k) (plain_plug l) (Context.good h)).ctx C k.2

theorem near_of_walk (e : FreeMF.Walk p q) (k : Plain p) (h : MGood p) : Near E F p q := by
  suffices ∀ {p q : MPT}, Relation.EqvGen (fun a b => FreeMF.GStep a b ∧ mMixes a = mMixes b) p q →
      ((Plain p ↔ Plain q) ∧ (MGood p ↔ MGood q)) ∧ (Plain p → MGood p → Near E F p q) from
    (this e).2 k h
  intro p q e
  induction e with
  | @rel p q s =>
    have a : Plain p ↔ Plain q := by simp only [Plain,s.2,s.1.starFree]
    have b : MGood p ↔ MGood q := by
      obtain ⟨w,c⟩ := s.1.structural
      simp only [MGood,w,c]
    exact ⟨⟨a,b⟩,fun k h => near_step s.1 k (a.mp k) h⟩
  | refl => exact ⟨⟨Iff.rfl,Iff.rfl⟩,fun _ _ => .refl _⟩
  | symm _ _ _ i =>
    exact ⟨⟨i.1.1.symm,i.1.2.symm⟩,fun k h => (i.2 (i.1.1.mpr k) (i.1.2.mpr h)).symm⟩
  | trans _ _ _ _ _ i j =>
    exact ⟨⟨i.1.1.trans j.1.1,i.1.2.trans j.1.2⟩,
      fun k h => (i.2 k h).trans (j.2 (i.1.1.mp k) (i.1.2.mp h))⟩

end PWS.LKStar.Weak.Marked.Small
