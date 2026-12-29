import ProofsWithoutSyntax.LKStarG13TinyPush

/-! # G13 A1: paths with M3 become paths of the 21 schemes beside a weakened conjunction

`Slim.LRule false` has M3 and M1 and no rule M6. Move all marks to the axioms (`hat`). Then M2 and M3
become equalities, and M1 closes all axioms of the other premise (`mark_kill`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Tiny

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Two Plain Nrm kill hat kill_dax kill_kill kill_congr kill_none
  concl_kill occurs_kill plain_dax nrm_hat)
open PWS.LKStar.Weak.Marked.Slim (Cone good_kill concl_hat good_hat hat_embed Sep hat_readdress
  kill_readdress kill_move plain_and image sole_sep drop_cone equiv_sep kill_two kill_one LRule LStep)

variable {p q s t u v P Q : MPT} {x y z w : Addr} {A B C D E F : Formula}
  {r : URule} {f g : Addr → Prop} {n m d c : ℕ} {σ : Addr → Addr}

/-! ## M1 -/

lemma sim_m1R (k : Nrm Q) (h : MGood (.and x (.wk (0::x) A P) Q)) :
    Near E F (.and x (.wk (0::x) A P) Q) (.and x (.wk (0::x) A P) (kill (1::x <:+ ·) Q)) := by
  have a := Walk.rule .m1R h
  have ha := a.good h
  have b := (mark_kill (E := E) (F := F) k ha.and.2).andR (x := x) (t := .wk (0::x) A P)
  have hb := b.good ha
  have g : MGood (.and x (.wk (0::x) A P) (kill (1::x <:+ ·) Q)) :=
    (plug_good (.andR x (.wk (0::x) A P) .hole) (p := .mark (1::x) (kill (1::x <:+ ·) Q))
      (q := kill (1::x <:+ ·) Q) rfl (iff_of_true hb.and.2.1 hb.and.2.mark.1)).mp hb
  exact (Near.walk a).trans (b.trans (Near.walk (Walk.rule .m1R g)).symm)

lemma sim_m1L (k : Nrm P) (h : MGood (.and x P (.wk (1::x) B Q))) :
    Near E F (.and x P (.wk (1::x) B Q)) (.and x (kill (0::x <:+ ·) P) (.wk (1::x) B Q)) := by
  have a := Walk.rule .m1L h
  have ha := a.good h
  have b := (mark_kill (E := E) (F := F) k ha.and.1).andL (x := x) (t := .wk (1::x) B Q)
  have hb := b.good ha
  have g : MGood (.and x (kill (0::x <:+ ·) P) (.wk (1::x) B Q)) :=
    (plug_good (.andL x .hole (.wk (1::x) B Q)) (p := .mark (0::x) (kill (0::x <:+ ·) P))
      (q := kill (0::x <:+ ·) P) rfl (iff_of_true hb.and.1.1 hb.and.1.mark.1)).mp hb
  exact (Near.walk a).trans (b.trans (Near.walk (Walk.rule .m1L g)).symm)

/-! ## The simulation -/

/-- The images are joined beside a weakened conjunction, also after more marks above roots. -/
def Sim (E F : Formula) (p q : MPT) : Prop :=
  Plain p → Plain q → MGood p → ∀ f, Cone f p → Near E F (kill f (hat p)) (kill f (hat q))

lemma Sim.of_eq (e : Plain p → MGood p → hat p = hat q) : Sim E F p q :=
  fun k _ h f _ => by rw [e k h]; exact .refl _

lemma kill_swap (k : Nrm P) : kill f (kill g P) = kill g (kill f P) := by
  rw [kill_kill k,kill_kill k]; exact kill_congr fun _ _ => or_comm

lemma sim_rule (e : LRule false p q) : Sim E F p q := by
  cases e with
  | @o2 x A p d c i =>
    intro k _ h f cf
    have e := kill_move (p := .wk (d::x) A p) (f := f) h cf (σ := dropCopy x c) drop_cone
      (fun _ => drop_out)
    have e' : kill f (hat (p.readdress (dropCopy x c))) =
        (kill f (hat p)).readdress (dropCopy x c) := by
      rw [hat_readdress h.un.wk k (sole_sep i h),kill_readdress]
      congr 1
      refine kill_congr fun z _ => ?_
      by_cases s : x <:+ z
      · exact (cf x h.un_seq _ (drop_cone z s)).trans (cf x h.un_seq z s).symm
      · simp only [Function.comp,drop_out s]
    rw [e']
    exact .route (Route.o2 i) (image (p := .un .ctr x (.wk (d::x) A p)) k h f)
  | ww => exact fun k _ h f _ => .route (Route.rule .ww) (image k h f)
  | wun o => exact fun k _ h f _ => .route (Route.wun o) (image k h f)
  | wandL o => exact fun k _ h f _ => .route (Route.rule (.wandL o)) (image k h f)
  | wandR o => exact fun k _ h f _ => .route (Route.rule (.wandR o)) (image k h f)
  | o3a => exact fun k _ h f _ => .route (Route.rule .o3a) (image k h f)
  | o3b => exact fun k _ h f _ => .route (Route.rule .o3b) (image k h f)
  | o3c => exact fun k _ h f _ => .route Route.o3c (image k h f)
  | o3d => exact fun k _ h f _ => .route (Route.rule .o3d) (image k h f)
  | @drop x a c A B n p =>
    intro k _ h f _
    have e := image k h f
    have o : hat (dax a c n) = dax a c n := ite_eq_left (.inl (List.suffix_refl _))
    change MGood (K x A B (kill f (hat (dax a c n))) (kill f (hat p))) at e
    change Near E F (K x A B (kill f (hat (dax a c n))) (kill f (hat p))) _
    rw [o] at e ⊢
    exact .route (Route.rule .drop) e
  | @m2un x r p =>
    refine .of_eq fun k h => ?_
    have K := nrm_hat (p := p) k
    have w : MGood (.un r x (hat p)) := good_hat (p := .un r x p) k h.mark
    cases r with
    | or₀ B =>
      change MPT.un _ x (kill (x <:+ ·) (hat p)) = .un _ x (kill _ (hat p))
      rw [kill_one (i := 0) K w rfl]
    | or₁ B =>
      change MPT.un _ x (kill (x <:+ ·) (hat p)) = .un _ x (kill _ (hat p))
      rw [kill_one (i := 1) K w rfl]
    | or₂ =>
      change MPT.un .or₂ x (kill (x <:+ ·) (hat p)) = .un .or₂ x (kill _ (kill _ (hat p)))
      rw [kill_two (i := 0) (j := 1) K w rfl]
    | ctr =>
      change MPT.un .ctr x (kill (x <:+ ·) (hat p)) = .un .ctr x (kill _ (kill _ (hat p)))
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
  | @m2comm x y p => exact .of_eq fun k _ => kill_swap (nrm_hat (p := p) k)
  | @m2idem x p =>
    refine .of_eq fun k _ => ?_
    change kill _ (kill _ (hat p)) = kill _ (hat p)
    rw [kill_kill (nrm_hat (p := p) k)]
    exact kill_congr fun _ _ => or_self_iff
  | @m3 x A p =>
    refine .of_eq fun k h => ?_
    have w : MGood (.wk x A (hat p)) := good_hat (p := .wk x A p) k h.mark
    change MPT.wk x A (kill (x <:+ ·) (hat p)) = .wk x A (hat p)
    rw [kill_none (nrm_hat (p := p) k) fun z o => Small.not_above w.wk (fun c hc => w.apart c hc) o]
  | @flip x y n =>
    refine .of_eq fun k h => ?_
    change kill (y <:+ ·) (.ax x y n) = kill (x <:+ ·) (.ax x y n)
    simp [kill]
  | @m1R x A p q =>
    intro k _ h f _
    have kk := plain_and (x := x) (p := .wk (0::x) A p) (q := q) k
    have a := nrm_hat kk.2
    have e := sim_m1R (E := E) (F := F) a.kill (image k h f)
    change Near E F (.and x (.wk (0::x) A (kill f (hat p))) (kill f (hat q)))
      (.and x (.wk (0::x) A (kill f (hat p))) (kill f (kill (1::x <:+ ·) (hat q))))
    rw [kill_swap a]; exact e
  | @m1L x B p q =>
    intro k _ h f _
    have kk := plain_and (x := x) (p := p) (q := .wk (1::x) B q) k
    have a := nrm_hat kk.1
    have e := sim_m1L (E := E) (F := F) a.kill (image k h f)
    change Near E F (.and x (kill f (hat p)) (.wk (1::x) B (kill f (hat q))))
      (.and x (kill f (kill (0::x <:+ ·) (hat p))) (.wk (1::x) B (kill f (hat q))))
    rw [kill_swap a]; exact e
  | @exch a c x y m n =>
    intro k _ h f _
    have o {a c n} : hat (dax a c n) = dax a c n := ite_eq_left (.inl (List.suffix_refl _))
    change Near E F (.wk a (.lit m false) (.wk c (.lit m true) (kill f (hat (dax x y n)))))
      (.wk x (.lit n false) (.wk y (.lit n true) (kill f (hat (dax a c m)))))
    rw [o,o]
    exact near_exch h
  | @exchange x y A B D E' p q =>
    intro k _ h f _
    have kk := plain_and (x := y) (p := .wk (0::y) D p) (q := .wk (1::y) E' q) k
    exact .route (exchange (Slim.nrm_plain (nrm_hat (p := p) kk.1).kill) (Slim.nrm_plain (nrm_hat (p := q) kk.2).kill))
      (image k h f)
  | @swap x A B p q =>
    intro k _ h f _
    have kk := plain_and (x := x) (p := .wk (0::x) A p) (q := .wk (1::x) B q) k
    exact .route (swap (Slim.nrm_plain (nrm_hat (p := p) kk.1).kill) (Slim.nrm_plain (nrm_hat (p := q) kk.2).kill))
      (image k h f)
  | m6R i => cases i
  | m6L i => cases i

lemma sim_perm (e : Rotation p q) : Sim E F p q := by
  have bad {a c : MPT} (h : Plain (.mix a c)) : False := by simp [Plain,mMixes] at h
  cases e with
  | uu d h => exact fun k _ h f _ => .walk (.perm (.uu d (image k h f)))
  | andL d h => exact fun k _ h f _ => .walk (.perm (.andL d (image k h f)))
  | andR d h => exact fun k _ h f _ => .walk (.perm (.andR d (image k h f)))
  | @aa00 x y P Q R d m h =>
    intro k _ h f _
    refine .walk (.perm (.aa00 d ?_ (image k h f)))
    rwa [concl_kill,concl_hat (plain_and (plain_and k).1).1 h.and.1.and.1]
  | @aa01 x y P Q R d m h =>
    intro k _ h f _
    refine .walk (.perm (.aa01 d ?_ (image k h f)))
    rwa [concl_kill,concl_hat (plain_and (plain_and k).1).2 h.and.1.and.2]
  | @aa10 x y P Q R d m h =>
    intro k _ h f _
    refine .walk (.perm (.aa10 d ?_ (image k h f)))
    rwa [concl_kill,concl_hat (plain_and (plain_and k).2).1 h.and.2.and.1]
  | @aa11 x y P Q R d m h =>
    intro k _ h f _
    refine .walk (.perm (.aa11 d ?_ (image k h f)))
    rwa [concl_kill,concl_hat (plain_and (plain_and k).2).2 h.and.2.and.2]
  | mixL | mixR | ma00 | ma01 | ma10 | ma11 | mixComm | mixAssoc => exact fun k => (bad k).elim
  | @ctrComm x t h =>
    intro k _ h f c
    have g : MGood (.un .ctr x (t.readdress (commMap x))) := (Rotation.ctrComm h).good
    have a := kill_move (σ := commMap x) h c (fun z s => stemMap_cone _ s)
      (fun z s => stemMap_of_not _ s)
      (hat_readdress h.un k (equiv_sep g.un (PWS.LKStar.Syn.Need.comm_spec h).1))
    change Near E F _ (.un .ctr x (kill f (hat (t.readdress (commMap x)))))
    rw [a]
    exact .walk (.perm (.ctrComm (image k h f)))
  | @ctrAssoc x t h =>
    intro k _ h f c
    have g : MGood (.un .ctr x (.un .ctr (3::x) (t.readdress (assocMap x)))) :=
      (Rotation.ctrAssoc h).good
    have e := hat_readdress h.un.un k (equiv_sep g.un.un (PWS.LKStar.Syn.Need.assoc_spec h).1)
    change Near E F _ (.un .ctr x (.un .ctr (3::x) (kill f (hat (t.readdress (assocMap x))))))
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
    exact .walk (.perm (.ctrAssoc (image k h f)))

lemma sim_ctx (C : Context) (e : Sim E F p q) : Sim E F (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact e
  | wk x A C i => exact fun k l h f c => (i k l h.wk f (c.wk h)).wk
  | un r x C i => exact fun k l h f c => (i k l h.un f (c.un h)).un
  | andL x C t i =>
    intro k l h f c
    exact (i (plain_and k).1 (plain_and l).1 h.and.1 f (c.and h).1).andL
  | andR x t C i =>
    intro k l h f c
    exact (i (plain_and k).2 (plain_and l).2 h.and.2 f (c.and h).2).andR
  | mark y C i =>
    intro k l h f c
    have a := i k l h.mark _ (c.mark h)
    change Near E F (kill f (kill (y <:+ ·) (hat (C.plug p))))
      (kill f (kill (y <:+ ·) (hat (C.plug q))))
    rwa [kill_kill (nrm_hat (p := C.plug p) k),kill_kill (nrm_hat (p := C.plug q) l)]
  | mixL => exact fun k => absurd k.2 (by simp [Context.plug,mMixes])
  | mixR => exact fun k => absurd k.2 (by simp [Context.plug,mMixes])

theorem sim (e : LStep false p q) : Sim E F p q := by
  induction e with
  | rule m _ => exact sim_rule m
  | perm m => exact sim_perm m
  | ctx C _ i => exact sim_ctx C i

lemma slim_plain (e : Slim.Walk false p q) (k : Plain p) : Plain q := by
  refine ⟨?_,(Slim.walk_mixes e).symm.trans k.2⟩
  have : p.StarFree ↔ q.StarFree := by
    clear k
    induction e with
    | rel _ _ s => exact s.old.starFree
    | refl => rfl
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  exact this.mp k.1

/-- **Paths without M6 become paths without M3 and M6** beside a weakened conjunction. -/
theorem near_of_walk (e : Slim.Walk false p q) (k : Plain p) (h : MGood p) :
    Near E F (hat p) (hat q) := by
  induction e with
  | rel p q s =>
    have l := slim_plain (.one s) k
    have a := sim (E := E) (F := F) s k l h (fun _ => False) (fun _ _ _ _ => Iff.rfl)
    rwa [kill_none (nrm_hat k) (by simp),kill_none (nrm_hat l) (by simp)] at a
  | refl => exact .refl _
  | symm p q e i =>
    have e' := Slim.Walk.symm e
    exact (i (slim_plain e' k) (e'.good h)).symm
  | trans p q t e _ i j => exact (i k h).trans (j (slim_plain e k) (Slim.Walk.good e h))

end PWS.LKStar.Weak.Marked.Tiny
