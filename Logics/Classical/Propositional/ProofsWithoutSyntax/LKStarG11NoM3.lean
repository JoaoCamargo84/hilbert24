import ProofsWithoutSyntax.LKStarG11Hat

/-! # G11-b: M3 is redundant in the family of 43 schemes -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Slim

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Plain Nrm kill hat kill_kill kill_congr kill_none occurs_kill
  concl_kill nrm_hat SRule SStep)

variable {b : Bool} {p q s t u v : MPT} {x y z w : Addr} {A B C D E F : Formula}
  {r : URule} {f g : Addr → Prop} {n m d c : ℕ} {σ : Addr → Addr} {P Q : MPT}

/-! ## The rules M1 and M6 between forms with marks on axioms -/

lemma sim_m1R (k : Nrm Q) (h : MGood (.and x (.wk (0::x) A P) Q)) :
    Walk true (.and x (.wk (0::x) A P) Q) (.and x (.wk (0::x) A P) (kill (1::x <:+ ·) Q)) := by
  by_cases d : Gone (1::x) Q
  · rw [kill_gone k d]; exact .refl _
  · have a := Walk.rule (b := true) .m1R h
    exact a.trans (push_live k (a.good h).and.2 d).andR

lemma sim_m1L (k : Nrm P) (h : MGood (.and x P (.wk (1::x) B Q))) :
    Walk true (.and x P (.wk (1::x) B Q)) (.and x (kill (0::x <:+ ·) P) (.wk (1::x) B Q)) := by
  by_cases d : Gone (0::x) P
  · rw [kill_gone k d]; exact .refl _
  · have a := Walk.rule (b := true) .m1L h
    exact a.trans (push_live k (a.good h).and.1 d).andL

lemma sim_m6R (k : Nrm P) (l : Nrm Q) (h : MGood (.and x (kill (0::x <:+ ·) P) Q)) :
    Walk true (.and x (kill (0::x <:+ ·) P) Q)
      (.and x (kill (0::x <:+ ·) P) (kill (1::x <:+ ·) Q)) := by
  have m : P.concl (0::x) ≠ none := by have := h.1.2.2.1; rwa [concl_kill] at this
  have g : MGood P := good_kill.mp h.and.1
  by_cases d : Gone (0::x) P
  · rw [kill_gone k d] at h ⊢
    obtain ⟨C,v,a,-⟩ := expose (b := true) k g m d
    have a₁ := a.andL (x := x) (t := Q)
    exact a₁.trans ((sim_m1R l (a₁.good h)).trans a.andL.symm)
  · by_cases d' : Gone (1::x) Q
    · rw [kill_gone l d']; exact .refl _
    have a := (push_live k ⟨⟨g.1,m⟩,g.2⟩ d)
    have a₁ := (a.andL (x := x) (t := Q)).symm
    have h₁ := a₁.good h
    have a₂ := Walk.rule (b := true) (.m6R rfl) h₁
    exact a₁.trans (a₂.trans ((push_live l (a₂.good h₁).and.2 d').andR.trans a.andL))

lemma sim_m6L (k : Nrm P) (l : Nrm Q) (h : MGood (.and x P (kill (1::x <:+ ·) Q))) :
    Walk true (.and x P (kill (1::x <:+ ·) Q))
      (.and x (kill (0::x <:+ ·) P) (kill (1::x <:+ ·) Q)) := by
  have m : Q.concl (1::x) ≠ none := by have := h.1.2.2.2.1; rwa [concl_kill] at this
  have g : MGood Q := good_kill.mp h.and.2
  by_cases d : Gone (1::x) Q
  · rw [kill_gone l d] at h ⊢
    obtain ⟨C,v,a,-⟩ := expose (b := true) l g m d
    have a₁ := a.andR (x := x) (t := P)
    exact a₁.trans ((sim_m1L k (a₁.good h)).trans a.andR.symm)
  · by_cases d' : Gone (0::x) P
    · rw [kill_gone k d']; exact .refl _
    have a := (push_live l ⟨⟨g.1,m⟩,g.2⟩ d)
    have a₁ := (a.andR (x := x) (t := P)).symm
    have h₁ := a₁.good h
    have a₂ := Walk.rule (b := true) (.m6L rfl) h₁
    exact a₁.trans (a₂.trans ((push_live k (a₂.good h₁).and.1 d').andL.trans a.andR))

/-! ## The simulation -/

/-- The images are joined, also after more marks above roots. -/
def Sim (p q : MPT) : Prop :=
  Plain p → Plain q → MGood p → ∀ f, Cone f p → Walk true (kill f (hat p)) (kill f (hat q))

lemma Sim.of_eq (e : Plain p → MGood p → hat p = hat q) : Sim p q :=
  fun k _ h f _ => .of_eq (by rw [e k h])

lemma plain_and (k : Plain (.and x p q)) : Plain p ∧ Plain q :=
  ⟨⟨k.1.1,(Nat.add_eq_zero_iff.mp k.2).1⟩,⟨k.1.2,(Nat.add_eq_zero_iff.mp k.2).2⟩⟩

lemma image (k : Plain p) (h : MGood p) (f : Addr → Prop) : MGood (kill f (hat p)) :=
  good_kill.mpr (good_hat k h)

lemma sole_sep (i : Copies d c) (h : MGood (.un .ctr x (.wk (d::x) A p))) :
    Sep (dropCopy x c) p := by
  have s := (only_copy i h).1
  refine ⟨drop_children h.un.wk s,fun y z m n e => ?_⟩
  have low {y} (m : p.concl y ≠ none) (k : ¬ x <:+ y) :
      (MPT.un .ctr x (.wk (d::x) A p)).concl y ≠ none := by
    have a : y ≠ x := by rintro rfl; exact k (List.suffix_refl _)
    have b : y ≠ d::x := by rintro rfl; exact k (List.suffix_cons _ _)
    have o : y ∉ Inputs .ctr x := by
      intro o; obtain ⟨j,-,rfl⟩ := List.mem_map.mp o; exact k (List.suffix_cons _ _)
    simp only [MPT.concl]
    rw [unOp_of_ne _ _ a o]; simpa [addRoot,b] using m
  by_cases ky : x <:+ y <;> by_cases kz : x <:+ z
  · rw [s.only y m ky,s.only z n kz]
  · rw [s.only y m ky,drop_out kz,show dropCopy x c (c::x) = x from drop_append x c []] at e
    exact (kz e).elim
  · rw [s.only z n kz,drop_out ky,show dropCopy x c (c::x) = x from drop_append x c []] at e
    exact (ky ((h.2 _ _ (low m ky) h.un_seq e) ▸ List.suffix_refl _)).elim
  · rw [drop_out ky,drop_out kz] at e
    exact h.2 _ _ (low m ky) (low n kz) e

lemma drop_cone (z : Addr) (s : x <:+ z) : x <:+ dropCopy x c z := by
  unfold dropCopy; split_ifs
  · exact List.suffix_append _ _
  · exact s

lemma good_drop (i : Copies d c) (h : MGood (.un .ctr x (.wk (d::x) A p))) :
    MGood (p.readdress (dropCopy x c)) := (Walk.rule (b := true) (.o2 i) h).good h

lemma sim_rule (e : SRule p q) : Sim p q := by
  cases e with
  | @o2 x A p =>
    intro k _ h f c
    have i : Copies 3 2 := .inr ⟨rfl,rfl⟩
    have e := kill_move (p := .wk (3::x) A p) (f := f) h c (σ := dropCopy x 2) drop_cone
      (fun _ => drop_out)
    have e' : kill f (hat (p.readdress (dropCopy x 2))) =
        (kill f (hat p)).readdress (dropCopy x 2) := by
      rw [hat_readdress h.un.wk k (sole_sep i h),kill_readdress]
      congr 1
      refine kill_congr fun z _ => ?_
      by_cases s : x <:+ z
      · exact (c x h.un_seq _ (drop_cone z s)).trans (c x h.un_seq z s).symm
      · simp only [Function.comp,drop_out s]
    rw [e']
    exact .rule (.o2 i) (image (p := .un .ctr x (.wk (3::x) A p)) k h f)
  | ww => exact fun k _ h f _ => .rule .ww (image k h f)
  | wun _ o => exact fun k _ h f _ => .rule (.wun o) (image k h f)
  | wandL o => exact fun k _ h f _ => .rule (.wandL o) (image k h f)
  | wandR o => exact fun k _ h f _ => .rule (.wandR o) (image k h f)
  | o3a => exact fun k _ h f _ => .rule .o3a (image k h f)
  | o3b => exact fun k _ h f _ => .rule .o3b (image k h f)
  | o3d => exact fun k _ h f _ => .rule .o3d (image k h f)
  | @drop x a c A B n p =>
    intro k _ h f _
    have e := image k h f
    have o : hat (dax a c n) = dax a c n := ite_eq_left (.inl (List.suffix_refl _))
    change MGood (K x A B (kill f (hat (dax a c n))) (kill f (hat p))) at e
    change Walk true (K x A B (kill f (hat (dax a c n))) (kill f (hat p))) _
    rw [o] at e ⊢
    exact .rule .drop e
  | @m2un x r p o =>
    refine .of_eq fun k h => ?_
    have K := nrm_hat (p := p) k
    have w : MGood (.un r x (hat p)) := good_hat (p := .un r x p) k h.mark
    rcases o with rfl | rfl
    · change MPT.un .or₂ x (kill (x <:+ ·) (hat p)) = .un .or₂ x (kill _ (kill _ (hat p)))
      rw [kill_two (i := 0) (j := 1) K w rfl]
    · change MPT.un .ctr x (kill (x <:+ ·) (hat p)) = .un .ctr x (kill _ (kill _ (hat p)))
      rw [kill_two (i := 2) (j := 3) K w rfl]
  | m2side => exact .of_eq fun _ _ => rfl
  | m2wk => exact .of_eq fun _ _ => rfl
  | @m2and x p q =>
    refine .of_eq fun k h => ?_
    have w : MGood (.and x (hat p) (hat q)) := good_hat (p := .and x p q) k h.mark
    change MPT.and x (kill (x <:+ ·) (hat p)) (kill (x <:+ ·) (hat q)) =
      .and x (kill (0::x <:+ ·) (hat p)) (kill (1::x <:+ ·) (hat q))
    rw [← kill_congr (f := (0::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveL w o,
        ← kill_congr (f := (1::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveR w o]
  | @m2andL x y p q a n =>
    refine .of_eq fun k h => ?_
    have kk := plain_and (x := x) (p := p) (q := q) k
    have w : MGood (.and x (hat p) (hat q)) := good_hat (p := .and x p q) k h.mark
    have m : (MPT.and x (hat p) (hat q)).concl y ≠ none := by
      have := concl_hat (p := .and x p q) k h.mark
      change (hat (MPT.and x p q)).concl y ≠ none
      rw [this]; exact h.1.2
    have e : y ≠ x := by rintro rfl; exact a h.mark.1.2.2.2.2.1
    have c₁ : (hat p).concl y ≠ none := by rwa [concl_hat kk.1 h.mark.and.1]
    have c₂ := (w.1.2.2.2.2.2.2 y).resolve_left c₁
    change MPT.and x (kill (y <:+ ·) (hat p)) (kill (y <:+ ·) (hat q)) =
      .and x (kill (y <:+ ·) (hat p)) (hat q)
    rw [kill_none (p := hat q) (nrm_hat kk.2) fun z o => Small.other_side w m e c₂
          (fun z hz => .inr ((Small.rootsR w hz).imp_right fun s => s.2)) w.and.2 o]
  | @m2andR x y p q a n =>
    refine .of_eq fun k h => ?_
    have kk := plain_and (x := x) (p := p) (q := q) k
    have w : MGood (.and x (hat p) (hat q)) := good_hat (p := .and x p q) k h.mark
    have m : (MPT.and x (hat p) (hat q)).concl y ≠ none := by
      have := concl_hat (p := .and x p q) k h.mark
      change (hat (MPT.and x p q)).concl y ≠ none
      rw [this]; exact h.1.2
    have e : y ≠ x := by rintro rfl; exact a h.mark.1.2.2.2.2.2.1
    have c₂ : (hat q).concl y ≠ none := by rwa [concl_hat kk.2 h.mark.and.2]
    have c₁ := (w.1.2.2.2.2.2.2 y).resolve_right c₂
    change MPT.and x (kill (y <:+ ·) (hat p)) (kill (y <:+ ·) (hat q)) =
      .and x (hat p) (kill (y <:+ ·) (hat q))
    rw [kill_none (p := hat p) (nrm_hat kk.1) fun z o => Small.other_side w m e c₁
          (fun z hz => (Small.rootsL w hz).imp_right fun s => .inr s.2) w.and.1 o]
  | @m3 x A p =>
    refine .of_eq fun k h => ?_
    have w : MGood (.wk x A (hat p)) := good_hat (p := .wk x A p) k h.mark
    change MPT.wk x A (kill (x <:+ ·) (hat p)) = .wk x A (hat p)
    rw [kill_none (nrm_hat (p := p) k) fun z o => Small.not_above w.wk (fun c hc => w.apart c hc) o]
  | @flip x y n =>
    refine .of_eq fun k h => ?_
    change kill (y <:+ ·) (.ax x y n) = kill (x <:+ ·) (.ax x y n)
    simp [kill,List.suffix_refl]
  | @m6R x p q =>
    intro k _ h f _
    have kk := plain_and (x := x) (p := .mark (0::x) p) (q := q) k
    have a := nrm_hat (p := p) kk.1
    have a' := nrm_hat kk.2
    have g := image k h f
    change MGood (.and x (kill f (kill (0::x <:+ ·) (hat p))) (kill f (hat q))) at g
    change Walk true (.and x (kill f (kill (0::x <:+ ·) (hat p))) (kill f (hat q)))
      (.and x (kill f (kill (0::x <:+ ·) (hat p))) (kill f (kill (1::x <:+ ·) (hat q))))
    have sw {P : MPT} {y : Addr} (k : Nrm P) :
        kill f (kill (y <:+ ·) P) = kill (y <:+ ·) (kill f P) := by
      rw [kill_kill k,kill_kill k]; exact kill_congr fun _ _ => or_comm
    rw [sw a] at g ⊢
    rw [sw a']
    exact sim_m6R a.kill a'.kill g
  | @m6L x p q =>
    intro k _ h f _
    have kk := plain_and (x := x) (p := p) (q := .mark (1::x) q) k
    have a := nrm_hat kk.1
    have a' := nrm_hat (p := q) kk.2
    have g := image k h f
    change MGood (.and x (kill f (hat p)) (kill f (kill (1::x <:+ ·) (hat q)))) at g
    change Walk true (.and x (kill f (hat p)) (kill f (kill (1::x <:+ ·) (hat q))))
      (.and x (kill f (kill (0::x <:+ ·) (hat p))) (kill f (kill (1::x <:+ ·) (hat q))))
    have sw {P : MPT} {y : Addr} (k : Nrm P) :
        kill f (kill (y <:+ ·) P) = kill (y <:+ ·) (kill f P) := by
      rw [kill_kill k,kill_kill k]; exact kill_congr fun _ _ => or_comm
    rw [sw a'] at g ⊢
    rw [sw a]
    exact sim_m6L a.kill a'.kill g

lemma equiv_sep {σ : Addr ≃ Addr} (h : MGood (p.readdress σ)) (d : Respects σ p) : Sep σ p := by
  refine ⟨d,fun y z m n s => σ.injective (h.2 _ _ ?_ ?_ s)⟩ <;>
    rwa [concl_readdress σ p d,Equiv.symm_apply_apply]

lemma sim_perm (e : Rotation p q) : Sim p q := by
  have bad {a c : MPT} (h : Plain (.mix a c)) : False := by simp [Plain,mMixes] at h
  cases e with
  | uu d h => exact fun k _ h f _ => .perm (.uu d (image k h f))
  | andL d h => exact fun k _ h f _ => .perm (.andL d (image k h f))
  | andR d h => exact fun k _ h f _ => .perm (.andR d (image k h f))
  | @aa00 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa00 d ?_ (image k h f))
    rwa [concl_kill,concl_hat (plain_and (plain_and k).1).1 h.and.1.and.1]
  | @aa01 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa01 d ?_ (image k h f))
    rwa [concl_kill,concl_hat (plain_and (plain_and k).1).2 h.and.1.and.2]
  | @aa10 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa10 d ?_ (image k h f))
    rwa [concl_kill,concl_hat (plain_and (plain_and k).2).1 h.and.2.and.1]
  | @aa11 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa11 d ?_ (image k h f))
    rwa [concl_kill,concl_hat (plain_and (plain_and k).2).2 h.and.2.and.2]
  | mixL | mixR | ma00 | ma01 | ma10 | ma11 | mixComm | mixAssoc => exact fun k => (bad k).elim
  | @ctrComm x t h =>
    intro k _ h f c
    have g : MGood (.un .ctr x (t.readdress (commMap x))) := (Rotation.ctrComm h).good
    have a := kill_move (σ := commMap x) h c (fun z s => stemMap_cone _ s)
      (fun z s => stemMap_of_not _ s)
      (hat_readdress h.un k (equiv_sep g.un (PWS.LKStar.Syn.Need.comm_spec h).1))
    change Walk true _ (.un .ctr x (kill f (hat (t.readdress (commMap x)))))
    rw [a]
    exact .perm (.ctrComm (image k h f))
  | @ctrAssoc x t h =>
    intro k _ h f c
    have g : MGood (.un .ctr x (.un .ctr (3::x) (t.readdress (assocMap x)))) :=
      (Rotation.ctrAssoc h).good
    have e := hat_readdress h.un.un k (equiv_sep g.un.un (PWS.LKStar.Syn.Need.assoc_spec h).1)
    change Walk true _ (.un .ctr x (.un .ctr (3::x) (kill f (hat (t.readdress (assocMap x))))))
    have a : kill f (hat (t.readdress (assocMap x))) =
        (kill f (hat t)).readdress (assocMap x) := by
      rw [e,kill_readdress]
      congr 1
      refine kill_congr fun z _ => ?_
      by_cases s : x <:+ z
      · exact (c x h.un_seq _ (stemMap_cone _ s)).trans (c x h.un_seq z s).symm
      · simp only [Function.comp]
        rw [show assocMap x z = z from stemMap_of_not _ s]
    rw [a]
    exact .perm (.ctrAssoc (image k h f))

lemma sim_ctx (C : Context) (e : Sim p q) : Sim (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact e
  | wk x A C i => exact fun k l h f c => (i k l h.wk f (c.wk h)).wk
  | un r x C i => exact fun k l h f c => (i k l h.un f (c.un h)).un
  | andL x C t i =>
    exact fun k l h f c => (i (plain_and k).1 (plain_and l).1 h.and.1 f (c.and h).1).andL
  | andR x t C i =>
    exact fun k l h f c => (i (plain_and k).2 (plain_and l).2 h.and.2 f (c.and h).2).andR
  | mark y C i =>
    intro k l h f c
    have a := i k l h.mark _ (c.mark h)
    change Walk true (kill f (kill (y <:+ ·) (hat (C.plug p))))
      (kill f (kill (y <:+ ·) (hat (C.plug q))))
    rwa [kill_kill (nrm_hat (p := C.plug p) k),kill_kill (nrm_hat (p := C.plug q) l)]
  | mixL => exact fun k => absurd k.2 (by simp [Context.plug,mMixes])
  | mixR => exact fun k => absurd k.2 (by simp [Context.plug,mMixes])

theorem sim (e : SStep p q) : Sim p q := by
  induction e with
  | rule m _ => exact sim_rule m
  | perm m => exact sim_perm m
  | ctx C _ i => exact sim_ctx C i

lemma small_starFree (e : Small.Walk p q) : p.StarFree ↔ q.StarFree := by
  induction e with
  | rel _ _ s => exact s.old.starFree
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma small_plain (e : Small.Walk p q) (k : Plain p) : Plain q :=
  ⟨(small_starFree e).mp k.1,(Small.Walk.mixes_eq e).symm.trans k.2⟩

/-- **Paths of the kept rules become paths without M3.** -/
theorem hat_walk (e : Small.Walk p q) (k : Plain p) (h : MGood p) : Walk true (hat p) (hat q) := by
  induction e with
  | rel p q s =>
    have l := small_plain (.one s) k
    have a := sim s k l h (fun _ => False) (fun _ _ _ _ => Iff.rfl)
    rwa [kill_none (nrm_hat k) (by simp),kill_none (nrm_hat l) (by simp)] at a
  | refl => exact .refl _
  | symm p q e i =>
    have e' := Small.Walk.symm e
    exact (i (small_plain e' k) (e'.good h)).symm
  | trans p q t e _ i j => exact (i k h).trans (j (small_plain e k) (Small.Walk.good e h))

end PWS.LKStar.Weak.Marked.Slim
