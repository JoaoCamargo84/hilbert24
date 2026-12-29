import ProofsWithoutSyntax.LKStarG12NoM3Live

/-! # c3: M3 is redundant

`hat` moves all marks to the axioms and is the identity on ordinary proofs. Every step of the 22
schemes becomes a path without M3 (`sim`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.NoM3

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (kill hat kill_congr occurs_kill concl_kill)
open PWS.LKStar.Weak.Marked.Slim (Gone gone_kill Sep Cone wf_kill good_kill hat_embed sep_iff
  kill_readdress occurs_hat kill_move drop_cone sole_sep equiv_sep)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch)
open PWS.LKStar.G12.Erase (Real sch_injective real_mem)

variable {p q s t u v : MPT} {x y z w : Addr} {A B C D E F : Formula} {r : URule}
  {f g : Addr → Prop} {n m d c : ℕ} {σ : Addr → Addr} {P Q : MPT}

lemma concl_hat : (hat p).concl = p.concl := by
  induction p with
  | ax | star => rfl
  | wk _ _ _ i | un _ _ _ i => simp only [hat,MPT.concl,i]
  | mark _ _ i => simp only [hat,concl_kill,MPT.concl,i]
  | and _ _ _ i j | mix _ _ i j => simp only [hat,MPT.concl,i,j]

lemma wf_hat (h : p.WF) : (hat p).WF := by
  induction p with
  | ax | star => exact h
  | wk _ _ _ i | un _ _ _ i =>
    exact ⟨i h.1,by simpa only [concl_hat] using h.2⟩
  | mark _ _ i => exact wf_kill.mpr (i h.1)
  | and _ _ _ i j | mix _ _ i j =>
    exact ⟨i h.1,j h.2.1,by simpa only [concl_hat] using h.2.2⟩

lemma good_hat (h : MGood p) : MGood (hat p) := ⟨wf_hat h.1,by rw [concl_hat]; exact h.2⟩

lemma sep_mix (h : MGood (.mix p q)) (e : Sep σ (.mix p q)) : Sep σ p ∧ Sep σ q :=
  ⟨⟨fun y m => e.1 y (.inl m),fun y z m n => e.2 y z (mix_ne_none_left m) (mix_ne_none_left n)⟩,
    ⟨fun y m => e.1 y (.inr m),fun y z m n => e.2 y z (mix_ne_none_right m) (mix_ne_none_right n)⟩⟩

lemma cone_mix (e : Cone f (.mix p q)) : Cone f p ∧ Cone f q :=
  ⟨fun y m => e y (mix_ne_none_left m),fun y m => e y (mix_ne_none_right m)⟩

theorem hat_readdress (h : MGood p) (e : Sep σ p) : hat (p.readdress σ) = (hat p).readdress σ := by
  induction p with
  | ax | star => rfl
  | wk _ _ _ i => simp only [MPT.readdress,hat]; rw [i h.wk (e.wk h)]
  | un _ _ _ i => simp only [MPT.readdress,hat]; rw [i h.un (e.un h)]
  | mark y p i =>
    simp only [MPT.readdress,hat]
    rw [i h.mark e,kill_readdress]
    congr 1
    exact kill_congr fun z o => sep_iff h.mark e h.1.2 (occurs_hat o)
  | and _ _ _ i j =>
    simp only [MPT.readdress,hat]
    rw [i h.and.1 (e.and h).1,j h.and.2 (e.and h).2]
  | mix _ _ i j =>
    simp only [MPT.readdress,hat]
    rw [i h.mix.1 (sep_mix h e).1,j h.mix.2 (sep_mix h e).2]

/-! ## The rules M1 and M6 between forms with marks on axioms -/

lemma sim_m1R (k : Nrm Q) (h : MGood (.and x (.wk (0::x) A P) Q)) :
    V (.and x (.wk (0::x) A P) Q) (.and x (.wk (0::x) A P) (kill (1::x <:+ ·) Q)) := by
  by_cases d : Gone (1::x) Q
  · rw [kill_gone k d]; exact .refl _
  · have a := V.rule .m1R h
    exact a.trans (push_live k (a.good h).and.2 d).andR

lemma sim_m1L (k : Nrm P) (h : MGood (.and x P (.wk (1::x) B Q))) :
    V (.and x P (.wk (1::x) B Q)) (.and x (kill (0::x <:+ ·) P) (.wk (1::x) B Q)) := by
  by_cases d : Gone (0::x) P
  · rw [kill_gone k d]; exact .refl _
  · have a := V.rule .m1L h
    exact a.trans (push_live k (a.good h).and.1 d).andL

lemma sim_m6R (k : Nrm P) (l : Nrm Q) (h : MGood (.and x (kill (0::x <:+ ·) P) Q)) :
    V (.and x (kill (0::x <:+ ·) P) Q)
      (.and x (kill (0::x <:+ ·) P) (kill (1::x <:+ ·) Q)) := by
  have m : P.concl (0::x) ≠ none := by have := h.1.2.2.1; rwa [concl_kill] at this
  have g : MGood P := good_kill.mp h.and.1
  by_cases d : Gone (0::x) P
  · rw [kill_gone k d] at h ⊢
    obtain ⟨C,v,a,-⟩ := expose k g m d
    have a₁ := a.andL (x := x) (t := Q)
    exact a₁.trans ((sim_m1R l (a₁.good h)).trans a.andL.symm)
  · by_cases d' : Gone (1::x) Q
    · rw [kill_gone l d']; exact .refl _
    have a := (push_live k ⟨⟨g.1,m⟩,g.2⟩ d)
    have a₁ := (a.andL (x := x) (t := Q)).symm
    have h₁ := a₁.good h
    have a₂ := V.rule .m6R h₁
    exact a₁.trans (a₂.trans ((push_live l (a₂.good h₁).and.2 d').andR.trans a.andL))

lemma sim_m6L (k : Nrm P) (l : Nrm Q) (h : MGood (.and x P (kill (1::x <:+ ·) Q))) :
    V (.and x P (kill (1::x <:+ ·) Q))
      (.and x (kill (0::x <:+ ·) P) (kill (1::x <:+ ·) Q)) := by
  have m : Q.concl (1::x) ≠ none := by have := h.1.2.2.2.1; rwa [concl_kill] at this
  have g : MGood Q := good_kill.mp h.and.2
  by_cases d : Gone (1::x) Q
  · rw [kill_gone l d] at h ⊢
    obtain ⟨C,v,a,-⟩ := expose l g m d
    have a₁ := a.andR (x := x) (t := P)
    exact a₁.trans ((sim_m1L k (a₁.good h)).trans a.andR.symm)
  · by_cases d' : Gone (0::x) P
    · rw [kill_gone k d']; exact .refl _
    have a := (push_live l ⟨⟨g.1,m⟩,g.2⟩ d)
    have a₁ := (a.andR (x := x) (t := P)).symm
    have h₁ := a₁.good h
    have a₂ := V.rule .m6L h₁
    exact a₁.trans (a₂.trans ((push_live k (a₂.good h₁).and.1 d').andL.trans a.andR))

/-! ## The simulation -/

/-- The images are joined, also after more marks above roots. -/
def Sim (p q : MPT) : Prop :=
  p.StarFree → q.StarFree → MGood p → ∀ f, Cone f p → V (kill f (hat p)) (kill f (hat q))

lemma Sim.of_eq (e : p.StarFree → MGood p → hat p = hat q) : Sim p q :=
  fun k _ h f _ => .of_eq (by rw [e k h])

lemma image (h : MGood p) (f : Addr → Prop) : MGood (kill f (hat p)) := good_kill.mpr (good_hat h)

lemma sim_rule {N : Nm} (l : N ∈ (.wandR :: .m6R :: .m6L :: Erase.basic : List Nm)) (e : R N p q) :
    Sim p q := by
  have go {N : Nm} {p q : MPT} (m : R N p q) (h : MGood p) (o : Real N := by simp [Real])
      (e : N ≠ .m3 := by simp) : V p q := .scheme o e m h
  cases e with
  | @o2b x A p =>
    intro k _ h f c
    have i : Copies 3 2 := .inr ⟨rfl,rfl⟩
    have e := kill_move (p := .wk (3::x) A p) (f := f) h c (σ := dropCopy x 2) drop_cone
      (fun _ => drop_out)
    have e' : kill f (hat (p.readdress (dropCopy x 2))) =
        (kill f (hat p)).readdress (dropCopy x 2) := by
      rw [hat_readdress h.un.wk (sole_sep i h),kill_readdress]
      congr 1
      refine kill_congr fun z _ => ?_
      by_cases s : x <:+ z
      · exact (c x h.un_seq _ (drop_cone z s)).trans (c x h.un_seq z s).symm
      · simp only [Function.comp,drop_out s]
    rw [e']
    exact .rule (.o2 i) (image (p := .un .ctr x (.wk (3::x) A p)) h f)
  | wun_or2 o => exact fun k _ h f _ => go (.wun_or2 o) (image h f)
  | wun_ctr o => exact fun k _ h f _ => go (.wun_ctr o) (image h f)
  | wandR o => exact fun k _ h f _ => go (.wandR o) (image h f)
  | wmixL => exact fun k _ h f _ => go .wmixL (image h f)
  | o4 => exact fun k _ h f _ => go .o4 (image h f)
  | o3a => exact fun k _ h f _ => go .o3a (image h f)
  | o3b => exact fun k _ h f _ => go .o3b (image h f)
  | o3d => exact fun k _ h f _ => go .o3d (image h f)
  | @absorb x y n p =>
    intro k _ h f _
    have e := image h f
    have o : hat (dax x y n) = dax x y n := ite_eq_left (.inl (List.suffix_refl _))
    change MGood (.mix (kill f (hat (dax x y n))) (kill f (hat p))) at e
    change V (.mix (kill f (hat (dax x y n))) (kill f (hat p))) _
    rw [o] at e ⊢
    exact go .absorb e
  | @m2mixL y p q a =>
    refine .of_eq fun k h => ?_
    have w : MGood (.mix (hat p) (hat q)) := good_hat (p := .mix p q) h.mark
    change MPT.mix (kill (y <:+ ·) (hat p)) (kill (y <:+ ·) (hat q)) =
      .mix (kill (y <:+ ·) (hat p)) (hat q)
    rw [kill_none (p := hat q) (nrm_hat k.2) fun z o => mix_side w (by rwa [concl_hat]) o]
  | @m2un_or2 x p =>
    refine .of_eq fun k h => ?_
    have K := nrm_hat (p := p) k
    have w : MGood (.un .or₂ x (hat p)) := good_hat (p := .un .or₂ x p) h.mark
    change MPT.un .or₂ x (kill (x <:+ ·) (hat p)) = .un .or₂ x (kill _ (kill _ (hat p)))
    rw [kill_two (i := 0) (j := 1) K w rfl]
  | @m2un_ctr x p =>
    refine .of_eq fun k h => ?_
    have K := nrm_hat (p := p) k
    have w : MGood (.un .ctr x (hat p)) := good_hat (p := .un .ctr x p) h.mark
    change MPT.un .ctr x (kill (x <:+ ·) (hat p)) = .un .ctr x (kill _ (kill _ (hat p)))
    rw [kill_two (i := 2) (j := 3) K w rfl]
  | m2side_or2 | m2side_ctr => exact .of_eq fun _ _ => rfl
  | @m2and x p q =>
    refine .of_eq fun k h => ?_
    have w : MGood (.and x (hat p) (hat q)) := good_hat (p := .and x p q) h.mark
    change MPT.and x (kill (x <:+ ·) (hat p)) (kill (x <:+ ·) (hat q)) =
      .and x (kill (0::x <:+ ·) (hat p)) (kill (1::x <:+ ·) (hat q))
    rw [← kill_congr (f := (0::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveL w o,
        ← kill_congr (f := (1::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveR w o]
  | @m2andL x y p q a n =>
    refine .of_eq fun k h => ?_
    have kk := k
    have w : MGood (.and x (hat p) (hat q)) := good_hat (p := .and x p q) h.mark
    have m : (MPT.and x (hat p) (hat q)).concl y ≠ none := by
      have := concl_hat (p := .and x p q)
      change (hat (MPT.and x p q)).concl y ≠ none
      rw [this]; exact h.1.2
    have e : y ≠ x := by rintro rfl; exact a h.mark.1.2.2.2.2.1
    have c₁ : (hat p).concl y ≠ none := by rwa [concl_hat]
    have c₂ := (w.1.2.2.2.2.2.2 y).resolve_left c₁
    change MPT.and x (kill (y <:+ ·) (hat p)) (kill (y <:+ ·) (hat q)) =
      .and x (kill (y <:+ ·) (hat p)) (hat q)
    rw [kill_none (p := hat q) (nrm_hat kk.2) fun z o => Small.other_side w m e c₂
          (fun z hz => .inr ((Small.rootsR w hz).imp_right fun s => s.2)) w.and.2 o]
  | @m2andR x y p q a n =>
    refine .of_eq fun k h => ?_
    have kk := k
    have w : MGood (.and x (hat p) (hat q)) := good_hat (p := .and x p q) h.mark
    have m : (MPT.and x (hat p) (hat q)).concl y ≠ none := by
      have := concl_hat (p := .and x p q)
      change (hat (MPT.and x p q)).concl y ≠ none
      rw [this]; exact h.1.2
    have e : y ≠ x := by rintro rfl; exact a h.mark.1.2.2.2.2.2.1
    have c₂ : (hat q).concl y ≠ none := by rwa [concl_hat]
    have c₁ := (w.1.2.2.2.2.2.2 y).resolve_right c₂
    change MPT.and x (kill (y <:+ ·) (hat p)) (kill (y <:+ ·) (hat q)) =
      .and x (hat p) (kill (y <:+ ·) (hat q))
    rw [kill_none (p := hat p) (nrm_hat kk.1) fun z o => Small.other_side w m e c₁
          (fun z hz => (Small.rootsL w hz).imp_right fun s => .inr s.2) w.and.1 o]
  | @m3 x A p =>
    refine .of_eq fun k h => ?_
    have w : MGood (.wk x A (hat p)) := good_hat (p := .wk x A p) h.mark
    change MPT.wk x A (kill (x <:+ ·) (hat p)) = .wk x A (hat p)
    rw [kill_none (nrm_hat (p := p) k) fun z o => Small.not_above w.wk (fun c hc => w.apart c hc) o]
  | @flip x y n =>
    refine .of_eq fun k h => ?_
    change kill (y <:+ ·) (.ax x y n) = kill (x <:+ ·) (.ax x y n)
    simp [kill,List.suffix_refl]
  | @m6R x p q =>
    intro k _ h f _
    have kk := k
    have a := nrm_hat (p := p) kk.1
    have a' := nrm_hat kk.2
    have g := image h f
    change MGood (.and x (kill f (kill (0::x <:+ ·) (hat p))) (kill f (hat q))) at g
    change V (.and x (kill f (kill (0::x <:+ ·) (hat p))) (kill f (hat q)))
      (.and x (kill f (kill (0::x <:+ ·) (hat p))) (kill f (kill (1::x <:+ ·) (hat q))))
    have sw {P : MPT} {y : Addr} (k : Nrm P) :
        kill f (kill (y <:+ ·) P) = kill (y <:+ ·) (kill f P) := by
      rw [kill_kill k,kill_kill k]; exact kill_congr fun _ _ => or_comm
    rw [sw a] at g ⊢
    rw [sw a']
    exact sim_m6R a.kill a'.kill g
  | @m6L x p q =>
    intro k _ h f _
    have kk := k
    have a := nrm_hat kk.1
    have a' := nrm_hat (p := q) kk.2
    have g := image h f
    change MGood (.and x (kill f (hat p)) (kill f (kill (1::x <:+ ·) (hat q)))) at g
    change V (.and x (kill f (hat p)) (kill f (kill (1::x <:+ ·) (hat q))))
      (.and x (kill f (kill (0::x <:+ ·) (hat p))) (kill f (kill (1::x <:+ ·) (hat q))))
    have sw {P : MPT} {y : Addr} (k : Nrm P) :
        kill f (kill (y <:+ ·) P) = kill (y <:+ ·) (kill f P) := by
      rw [kill_kill k,kill_kill k]; exact kill_congr fun _ _ => or_comm
    rw [sw a'] at g ⊢
    rw [sw a]
    exact sim_m6L a.kill a'.kill g
  | _ => simp [Erase.basic] at l

lemma sim_perm (e : Rotation p q) : Sim p q := by
  cases e with
  | uu d h => exact fun k _ h f _ => .perm (.uu d (image h f))
  | andL d h => exact fun k _ h f _ => .perm (.andL d (image h f))
  | andR d h => exact fun k _ h f _ => .perm (.andR d (image h f))
  | @aa00 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa00 d ?_ (image h f))
    rwa [concl_kill,concl_hat]
  | @aa01 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa01 d ?_ (image h f))
    rwa [concl_kill,concl_hat]
  | @aa10 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa10 d ?_ (image h f))
    rwa [concl_kill,concl_hat]
  | @aa11 x y P Q R d m h =>
    intro k _ h f _
    refine .perm (.aa11 d ?_ (image h f))
    rwa [concl_kill,concl_hat]
  | mixL h => exact fun k _ h f _ => .perm (.mixL (image h f))
  | mixR h => exact fun k _ h f _ => .perm (.mixR (image h f))
  | ma00 h => exact fun k _ h f _ => .perm (.ma00 (image h f))
  | ma01 h => exact fun k _ h f _ => .perm (.ma01 (image h f))
  | ma10 h => exact fun k _ h f _ => .perm (.ma10 (image h f))
  | ma11 h => exact fun k _ h f _ => .perm (.ma11 (image h f))
  | mixComm h => exact fun k _ h f _ => .perm (.mixComm (image h f))
  | mixAssoc h => exact fun k _ h f _ => .perm (.mixAssoc (image h f))
  | @ctrComm x t h =>
    intro k _ h f c
    have g : MGood (.un .ctr x (t.readdress (commMap x))) := (Rotation.ctrComm h).good
    have a := kill_move (σ := commMap x) h c (fun z s => stemMap_cone _ s)
      (fun z s => stemMap_of_not _ s)
      (hat_readdress h.un (equiv_sep g.un (PWS.LKStar.Syn.Need.comm_spec h).1))
    change V _ (.un .ctr x (kill f (hat (t.readdress (commMap x)))))
    rw [a]
    exact .perm (.ctrComm (image h f))
  | @ctrAssoc x t h =>
    intro k _ h f c
    have g : MGood (.un .ctr x (.un .ctr (3::x) (t.readdress (assocMap x)))) :=
      (Rotation.ctrAssoc h).good
    have e := hat_readdress h.un.un (equiv_sep g.un.un (PWS.LKStar.Syn.Need.assoc_spec h).1)
    change V _ (.un .ctr x (.un .ctr (3::x) (kill f (hat (t.readdress (assocMap x))))))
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
    exact .perm (.ctrAssoc (image h f))

lemma sim_ctx (C : Context) (e : Sim p q) : Sim (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact e
  | wk x A C i => exact fun k l h f c => (i k l h.wk f (c.wk h)).wk
  | un r x C i => exact fun k l h f c => (i k l h.un f (c.un h)).un
  | andL x C t i =>
    exact fun k l h f c => (i k.1 l.1 h.and.1 f (c.and h).1).andL
  | andR x t C i =>
    exact fun k l h f c => (i k.2 l.2 h.and.2 f (c.and h).2).andR
  | mark y C i =>
    intro k l h f c
    have a := i k l h.mark _ (c.mark h)
    change V (kill f (kill (y <:+ ·) (hat (C.plug p))))
      (kill f (kill (y <:+ ·) (hat (C.plug q))))
    rwa [kill_kill (nrm_hat (p := C.plug p) k),kill_kill (nrm_hat (p := C.plug q) l)]
  | mixL C t i => exact fun k l h f c => (i k.1 l.1 h.mix.1 f (cone_mix c).1).mixL
  | mixR t C i => exact fun k l h f c => (i k.2 l.2 h.mix.2 f (cone_mix c).2).mixR

/-- **A step of the 22 schemes becomes a path without M3.** -/
theorem hat_edge (e : Edge (@Erase.core Erase.six) p q) (k : p.StarFree) (l : q.StarFree)
    (h : MGood p) : V (hat p) (hat q) := by
  have a : Sim p q := by
    cases e with
    | scheme m s =>
      obtain ⟨N,mem,rfl⟩ := List.mem_map.mp m
      obtain ⟨C,l,r,⟨V,θ,w,rfl,rfl,_,_,_⟩,rfl,rfl⟩ := s
      refine sim_ctx C (sim_rule ?_ (Need.instance_of N V θ w))
      have m : N ∈ Erase.basic ++ [.wandR,.m6R,.m6L] := mem
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
      tauto
    | perm C m => exact sim_ctx C (sim_perm m)
  have a := a k l h (fun _ => False) (fun _ _ _ _ => Iff.rfl)
  rwa [kill_none (nrm_hat k) (by simp),kill_none (nrm_hat l) (by simp)] at a

/-- **M3 is redundant in the family of 40 schemes.** -/
theorem rest_presents : Presents rest := by
  intro Γ p q hp hq
  constructor
  · intro e
    obtain ⟨a,b,k⟩ := (Erase.six_presents Γ p q hp hq).mp e
    have w : V (embed p) (embed q) := by
      rw [← hat_embed p,← hat_embed q]
      change V (hat (Subtype.val ⟨embed p,a⟩)) (hat (Subtype.val ⟨embed q,b⟩))
      generalize (⟨embed p,a⟩ : Subtype (Free.FreeVertex Γ)) = u at k ⊢
      generalize (⟨embed q,b⟩ : Subtype (Free.FreeVertex Γ)) = v at k ⊢
      induction k with
      | rel u v m => exact hat_edge m u.2.2 v.2.2 u.2.1.good
      | refl => exact .refl _
      | symm _ _ _ i => exact i.symm
      | trans _ _ _ _ _ i j => exact i.trans j
    refine ⟨a,b,(MixFree.PathIn.of_eqvGen w (fun {u v} s' => ?_) a).2.2⟩
    have e := edge_step (Erase.edge_mono rest_sub s')
    obtain ⟨w,c⟩ := e.structural
    have o := e.starFree
    constructor
    · rintro ⟨⟨w₁,c₁,i⟩,k⟩; exact ⟨⟨w.mp w₁,c.symm.trans c₁,i⟩,o.mp k⟩
    · rintro ⟨⟨w₁,c₁,i⟩,k⟩; exact ⟨⟨w.mpr w₁,c.trans c₁,i⟩,o.mpr k⟩
  · rintro ⟨a,b,k⟩
    exact (linear_presents Γ p q hp hq).mpr
      ⟨a,b,Relation.EqvGen.mono (fun _ _ m => Erase.edge_mono rest_sub m) _ _ k⟩

theorem c3_m3 : ¬ Qc3 s_m3 := fun h => h rest_presents

end PWS.LKStar.G12.NoM3
