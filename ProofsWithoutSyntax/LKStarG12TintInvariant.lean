import ProofsWithoutSyntax.LKStarG12TintRot

/-! # c3: coloured tokens are an invariant, with Mix -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Tint.Col

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch Closed In In.wk In.un In.andL In.andR i₀ i₁ base St Keep Keep.sub un_roots ctr_roots comm_spec assoc_spec
  aaL_facts aaR_facts drop_equiv indep_cons base_suffix base_two base_three keep_of suffix_moved
  andS_aa00 andS_aa01 andS_aa10 andS_aa11)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self unS_comm
  mem_unS_child mem_andS_child andS_unL andS_unR input_cases)
open PWS.LKStar.Syn.Need.Col (st_ext NoOr closed_noOr move_eq)
open PWS.LKStar.G12.Erase (Real)

open PWS.LKStar.G12.Need (Invariant c3_of)

variable {ι κ : Type} {M : Col ι κ} {u v w s : St ι κ} {o o' : Set κ} {n : ℕ}
  {G : Formula → Prop} {out : Nm → Prop}
  {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}

theorem rot (L : M.Laws G out) (c : Closed G) (e : Rotation p q) (h : MGood p)
    (g : In G p.concl) : M.eval p = M.eval q := by
  funext s
  apply propext
  cases e with
  | uu i _ => exact rot_uu i
  | mixL _ => exact rot_mixL h
  | @mixR r y P Q _ =>
    have g' := (Rotation.mixComm h).good
    have g₂ := (Rotation.mixL g').good
    exact mix_comm.trans ((rot_mixL g').trans (mix_comm_in (.un r y .hole) g₂.un))
  | ma00 _ => exact rot_ma00 L c h g
  | ma01 _ => exact rot_ma01 L c h g
  | @ma10 y P Q R _ =>
    have h' := (Rotation.mixComm h).good
    have g' := (Rotation.mixComm h).sound.2.2.concl.symm ▸ g
    exact mix_comm.trans ((rot_ma00 L c h' g').trans
      (mix_comm_in (.andL y .hole Q) (Rotation.ma00 h').good.and.1))
  | @ma11 y P Q R _ =>
    have h' := (Rotation.mixComm h).good
    have g' := (Rotation.mixComm h).sound.2.2.concl.symm ▸ g
    exact mix_comm.trans ((rot_ma01 L c h' g').trans
      (mix_comm_in (.andR y P .hole) (Rotation.ma01 h').good.and.2))
  | mixComm _ => exact mix_comm
  | mixAssoc _ =>
    have as (u v w : St ι κ) : (u.add v).add w = u.add (v.add w) := by
      refine st_ext (fun z => ?_) (Set.union_assoc _ _ _)
      simp only [at_add,Set.union_assoc]
    constructor
    · rintro ⟨_,w,⟨u,v,e,f,a,rfl⟩,k,b,rfl⟩
      have b := Set.disjoint_union_left.mp b
      exact ⟨u,_,e,⟨v,w,f,k,b.2,rfl⟩,Set.disjoint_union_right.mpr ⟨a,b.1⟩,as _ _ _⟩
    · rintro ⟨u,_,e,⟨v,w,f,k,a,rfl⟩,b,rfl⟩
      have b := Set.disjoint_union_right.mp b
      exact ⟨_,w,⟨u,v,e,f,b.1,rfl⟩,k,Set.disjoint_union_left.mpr ⟨b.2,a⟩,(as _ _ _).symm⟩
  | andL i _ => exact rot_andL L i h ((g.andL c h).un c h.and.1)
  | andR i _ => exact rot_andR L i h ((g.andR c h).un c h.and.2)
  | aa00 i k _ => exact rot_aa00 L c i k h g
  | aa01 i k _ => exact rot_aa01 L c i k h g
  | aa10 i k _ => exact rot_aa10 L c i k h g
  | aa11 i k _ => exact rot_aa11 L c i k h g
  | ctrComm _ => exact rot_comm L h
  | ctrAssoc _ => exact rot_assoc L h

/-! ## Schemes -/

lemma eval_dax (L : M.Laws G out) (h : MGood (dax x y n)) : M.eval (dax x y n) s ↔ s = .none' := by
  rw [dax,eval_mark]
  constructor
  · rintro ⟨rfl | ⟨i,rfl⟩,m⟩
    · rfl
    · exact ((L.leaf h.mark).1 m).elim
  · rintro rfl; exact ⟨.inl rfl,L.perm_none St.at_none⟩

lemma eval_K (L : M.Laws G out) (hact : ∀ o, ¬ M.act ∅ ∅ o) (h : MGood (K x A B p q)) :
    M.eval (K x A B p q) s ↔ ∃ u v, M.eval p u ∧ M.eval q v ∧ Disjoint u.U v.U ∧ s = u.add v := by
  have a := h.ofK
  have fresh {t : MPT} {w : St ι κ} (g : t.WF) (e : M.eval t w)
      (d : ∀ z, t.concl z ≠ none → (MPT.mix p q).concl z ≠ none) :
      w.at' x = ∅ ∧ w.at' (0::x) = ∅ ∧ w.at' (1::x) = ∅ := by
    have i := a.apart
    refine ⟨?_,?_,?_⟩ <;> by_contra m <;> have j := i _ (d _ (roots g e m))
    · exact j.ne rfl
    · exact j.1 (List.suffix_cons _ _)
    · exact j.1 (List.suffix_cons _ _)
  have key {u v : St ι κ} (hu : M.eval p u) (hv : M.eval q v) : u.and x v ∅ = u.add v := by
    obtain ⟨a₁,a₂,a₃⟩ := fresh a.wk.mix.1.1 hu fun z m => mix_ne_none_left m
    obtain ⟨b₁,b₂,b₃⟩ := fresh a.wk.mix.2.1 hv fun z m => mix_ne_none_right m
    ext c z
    · simp only [St.and,St.add,andS,Set.mem_setOf_eq,Set.mem_union]
      by_cases e : z = x
      · subst e; simp [mem_none a₁,mem_none b₁]
      by_cases e₀ : z = 0::x
      · subst e₀; simp [mem_none a₂,mem_none b₂]
      by_cases e₁ : z = 1::x
      · subst e₁; simp [mem_none a₃,mem_none b₃]
      simp [e,e₀,e₁]
    · rfl
  unfold K
  rw [eval_and]
  constructor
  · rintro ⟨u,v,o,hu,hv,d,j,rfl⟩
    rw [eval_wk] at hu hv
    have o₀ := (fresh a.wk.mix.1.1 hu fun z m => mix_ne_none_left m).2.1
    have o₁ := (fresh a.wk.mix.2.1 hv fun z m => mix_ne_none_right m).2.2
    have : o = ∅ := by
      rcases j with j | j
      · rw [o₀,o₁] at j; exact (hact _ j).elim
      · exact j.1
    subst this
    exact ⟨u,v,hu,hv,d,key hu hv⟩
  · rintro ⟨u,v,hu,hv,d,rfl⟩
    have o₀ := (fresh a.wk.mix.1.1 hu fun z m => mix_ne_none_left m).2.1
    have o₁ := (fresh a.wk.mix.2.1 hv fun z m => mix_ne_none_right m).2.2
    exact ⟨u,v,∅,hu,hv,d,.inr ⟨rfl,.inl ⟨o₀,L.half_none o₁⟩⟩,(key hu hv).symm⟩

lemma sem_o2 (L : M.Laws G out) {c d : ℕ} (b : Copies d c)
    (h : MGood (.un .ctr x (.wk (d::x) A p))) (g : MGood (p.readdress (dropCopy x c))) :
    M.eval (.un .ctr x (.wk (d::x) A p)) s ↔ M.eval (p.readdress (dropCopy x c)) s := by
  have so := (only_copy b h).1
  have hx : p.concl x = none := by
    have := h.1.2.2
    simpa [MPT.concl,addRoot,(cons_ne_self d x).symm] using this
  obtain ⟨τ,a,e,m,o⟩ := drop_equiv h.un.wk so
  rw [e] at g ⊢
  have cc : base (c::x) = base x := by
    rcases b with ⟨-,rfl⟩ | ⟨-,rfl⟩
    · exact base_three
    · exact base_two
  have ev {u : St ι κ} : M.eval (p.readdress τ) (u.move τ) ↔ M.eval p u := by
    refine moved L h.un.wk g a fun z k => ?_
    by_cases f : z = c::x
    · subst f; rw [m,cc]
    · rw [o z k f]
  have key {u : St ι κ} (hu : M.eval p u) : u.move τ = u.un .ctr x := by
    have no : u.at' (d::x) = ∅ := absent h.un.wk.1 h.un.1.2 hu
    have self : u.at' x = ∅ := absent h.un.wk.1 hx hu
    have two (z : Addr) : (u.at' (2::x) ∪ u.at' (3::x)) = u.at' (c::x) := by
      rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [no]
    refine st_ext (fun z => ?_) rfl
    rw [St.at_move']
    by_cases f : z = x
    · subst f
      rw [St.at_un_self,show τ.symm z = c::z from by rw [Equiv.symm_apply_eq,m]]
      exact (two z).symm
    have back (n : u.at' (τ.symm z) ≠ ∅) : τ.symm z = z := by
      have r := roots h.un.wk.1 hu n
      have k := o _ r (fun e => f (by rw [← m,← e,Equiv.apply_symm_apply]))
      rwa [Equiv.apply_symm_apply,eq_comm] at k
    have dc : z = i₀ (.ctr)::x ∨ z = i₁ .ctr::x → u.at' (τ.symm z) = ∅ ∧
        (u.un .ctr x).at' z = ∅ := by
      intro k
      have q : (u.un .ctr x).at' z = ∅ := by
        ext j; simp only [St.at',St.un,Set.mem_setOf_eq,mem_unS f,Set.mem_empty_iff_false]; tauto
      refine ⟨?_,q⟩
      by_contra n
      have w := back n
      have r := roots h.un.wk.1 hu n
      rw [w] at r n
      have zc : z = c::x := by
        by_contra zc
        have : z = d::x := by
          rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [i₀,i₁] at k <;> tauto
        exact n (this ▸ no)
      have := (Equiv.symm_apply_eq τ).mp w
      rw [zc,m] at this
      exact (cons_ne_self c x) this
    by_cases f₂ : z = i₀ .ctr::x
    · rw [(dc (.inl f₂)).1,(dc (.inl f₂)).2]
    by_cases f₃ : z = i₁ .ctr::x
    · rw [(dc (.inr f₃)).1,(dc (.inr f₃)).2]
    rw [St.at_un f f₂ f₃]
    by_cases n : u.at' z = ∅
    · rw [n]; by_contra k; exact k (by rw [back k,n])
    · have k := o z (roots h.un.wk.1 hu n) (fun e => by
        rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact f₃ e
        · exact f₂ e)
      rw [show τ.symm z = z from by rw [Equiv.symm_apply_eq,k]]
  rw [eval_un]
  constructor
  · rintro ⟨u,e,-,rfl⟩
    rw [← key e]; exact ev.mpr e
  · intro e
    rw [← move_symm (u := s) (τ := τ)] at e ⊢
    generalize s.move τ.symm = u at e ⊢
    have e' := ev.mp e
    refine ⟨u,e',?_,key e'⟩
    have no : u.at' (d::x) = ∅ := absent h.un.wk.1 h.un.1.2 e'
    rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [i₀,i₁,no]
    · exact L.on_left _
    · exact L.on_right _

lemma un_absent (h : MGood (.un r x p)) (e : M.eval p u) (a : u.at' (i₀ r::x) = ∅)
    (b : u.at' (i₁ r::x) = ∅) : u.un r x = u := by
  refine st_ext (fun z => ?_) rfl
  by_cases f : z = x
  · subst f; rw [St.at_un_self,a,b,absent h.un.1 h.1.2.2 e]; simp
  by_cases f₂ : z = i₀ r::x
  · subst f₂; rw [a]; ext c; simp [St.at',St.un,mem_unS f]
  by_cases f₃ : z = i₁ r::x
  · subst f₃; rw [b]; ext c; simp [St.at',St.un,mem_unS f]
  exact St.at_un f f₂ f₃

lemma child_absent (h : MGood (.un r x p)) {d : ℕ} (m : d::x ∉ Inputs r x)
    (e : M.eval p u) : u.at' (d::x) = ∅ := by
  by_contra k
  rcases un_roots h (roots h.un.1 e k) with i | i
  · exact m i
  · exact i.2.2.1 (List.suffix_cons _ _)

lemma sem_o3 (L : M.Laws G out) (h : MGood (.un r x p))
    (a : ∀ {u}, M.eval p u → u.at' (i₀ r::x) = ∅ ∧ u.at' (i₁ r::x) = ∅) :
    M.eval (.un r x p) s ↔ M.eval p s := by
  rw [eval_un]
  constructor
  · rintro ⟨u,e,-,rfl⟩; rwa [un_absent h e (a e).1 (a e).2]
  · intro e
    refine ⟨s,e,?_,(un_absent h e (a e).1 (a e).2).symm⟩
    rw [(a e).1,(a e).2]; exact L.on_none _

lemma sem_m2un (L : M.Laws G out) (h : MGood (.un r x p)) (g : In G p.concl)
    (k : ∀ u, M.eval t u ↔ M.eval p u ∧ M.perm p.concl u (i₀ r::x) ∧ M.perm p.concl u (i₁ r::x)) :
    M.eval (.mark x (.un r x p)) s ↔ M.eval (.un r x t) s := by
  rw [eval_mark,eval_un,eval_un]
  constructor
  · rintro ⟨⟨u,e,c,rfl⟩,n⟩
    exact ⟨u,(k u).mpr ⟨e,(L.perm_root h g e c).mp n⟩,c,rfl⟩
  · rintro ⟨u,e,c,rfl⟩
    obtain ⟨e,n⟩ := (k u).mp e
    exact ⟨⟨u,e,c,rfl⟩,(L.perm_root h g e c).mpr n⟩

lemma sem_m2side (L : M.Laws G out) (h : MGood (.mark y (.un r x p))) (g : In G p.concl)
    (n : y ≠ x) (no : ¬ out (sideNm r)) :
    M.eval (.mark y (.un r x p)) s ↔ M.eval (.un r x (.mark y p)) s := by
  have i : Indep x y := roots_indep h.2 h.mark.un_seq h.1.2 n.symm
  have m : p.concl y ≠ none := by
    have := h.1.2
    simp only [MPT.concl] at this
    rwa [unOp_of_ne _ _ n (i.symm.not_mem_inputs _)] at this
  rw [eval_mark,eval_un,eval_un]
  constructor
  · rintro ⟨⟨u,e,c,rfl⟩,k⟩
    exact ⟨u,⟨e,(L.perm_un h.mark g e c i m no).mp k⟩,c,rfl⟩
  · rintro ⟨u,⟨e,k⟩,c,rfl⟩
    exact ⟨⟨u,e,c,rfl⟩,(L.perm_un h.mark g e c i m no).mpr k⟩

theorem rule (L : M.Laws G out) (cl : Closed G) (hact : ∀ o, ¬ M.act ∅ ∅ o) {n : Nm} (o : ¬ out n)
    (e : R n p q) (h : MGood p) (g : MGood q) (i : In G p.concl)
    (real : Real n) : M.eval p = M.eval q := by
  funext s
  apply propext
  cases e with
  | exchange => exact (real.1 rfl).elim
  | swap => exact (real.2.1 rfl).elim
  | drop => exact (real.2.2 rfl).elim
  | wmixL | wmixR => rfl
  | @m2mixL y p q a =>
    have w := h.mark
    rw [eval_mark,eval_mix,eval_mix]
    constructor
    · rintro ⟨⟨u,v,e,f,d,rfl⟩,k⟩
      exact ⟨u,v,⟨e,(L.perm_mix w i e f d a fun k => o k.1).mp k⟩,f,d,rfl⟩
    · rintro ⟨u,v,⟨e,k⟩,f,d,rfl⟩
      exact ⟨⟨u,v,e,f,d,rfl⟩,(L.perm_mix w i e f d a fun k => o k.1).mpr k⟩
  | @m2mixR y p q a =>
    have w := h.mark
    rw [eval_mark,eval_mix,eval_mix]
    constructor
    · rintro ⟨⟨u,v,e,f,d,rfl⟩,k⟩
      exact ⟨u,v,e,⟨f,(perm_mixR L w i e f d a fun k => o k.2).mp k⟩,d,rfl⟩
    · rintro ⟨u,v,e,⟨f,k⟩,d,rfl⟩
      exact ⟨⟨u,v,e,f,d,rfl⟩,(perm_mixR L w i e f d a fun k => o k.2).mpr k⟩
  | absorb =>
    have z (v : St ι κ) : (St.none' : St ι κ).add v = v := by ext <;> simp [St.add,St.none']
    rw [eval_mix,eval_wk,eval_wk]
    simp only [eval_dax L h.mix.1]
    constructor
    · rintro ⟨u,v,rfl,b,-,rfl⟩; rwa [z]
    · exact fun b => ⟨.none',s,rfl,b,by simp [St.none'],(z s).symm⟩
  | o4 => rw [eval_K L hact h,eval_wk,eval_mix]
  | o2a => exact sem_o2 L (.inl ⟨rfl,rfl⟩) h g
  | o2b => exact sem_o2 L (.inr ⟨rfl,rfl⟩) h g
  | ww | wun_or0 | wun_or1 | wun_or2 | wun_ctr => rfl
  | wandL | wandR => rfl
  | @o3a x A p =>
    rw [eval_un,eval_un]
    refine exists_congr fun u => ?_
    rw [eval_wk]
    refine and_congr_right fun a => ?_
    have n : u.at' (0::x) = ∅ := absent h.un.wk.1 h.un.1.2 a
    simp only [i₀,i₁,n,L.on_or₁ (B := A)]; rfl
  | @o3b x B p =>
    rw [eval_un,eval_un]
    refine exists_congr fun u => ?_
    rw [eval_wk]
    refine and_congr_right fun a => ?_
    have n : u.at' (1::x) = ∅ := absent h.un.wk.1 h.un.1.2 a
    simp only [i₀,i₁,n,L.on_or₀ (B := B)]; rfl
  | @o3c x A B p =>
    exact sem_o3 L h fun {u} a => ⟨absent h.un.wk.1 h.un.1.2 a,
      child_absent h (d:=1) (by simp [URule.digits]) a⟩
  | @o3d x A B p =>
    exact sem_o3 L h fun {u} a => ⟨child_absent h (d:=0) (by simp [URule.digits]) a,
      absent h.un.wk.1 h.un.1.2 a⟩
  | @m2un_or0 x B p =>
    exact sem_m2un L h.mark (In.un cl h.mark i) fun u => ⟨fun k => ⟨k.1,k.2,
      L.perm_none (child_absent h.mark (d:=1) (by simp [URule.digits]) k.1)⟩,fun k => ⟨k.1,k.2.1⟩⟩
  | @m2un_or1 x B p =>
    exact sem_m2un L h.mark (In.un cl h.mark i) fun u => ⟨fun k => ⟨k.1,
      L.perm_none (child_absent h.mark (d:=0) (by simp [URule.digits]) k.1),k.2⟩,
      fun k => ⟨k.1,k.2.2⟩⟩
  | @m2un_or2 x p | @m2un_ctr x p =>
    exact sem_m2un L h.mark (In.un cl h.mark i) fun u =>
      ⟨fun k => ⟨k.1.1,k.2,k.1.2⟩,fun k => ⟨⟨k.1,k.2.2⟩,k.2.1⟩⟩
  | m2side_or0 n | m2side_or1 n | m2side_or2 n | m2side_ctr n =>
    exact sem_m2side L h (In.un cl h.mark i) n o
  | @m2wk x y A p n =>
    rw [eval_mark,eval_wk,eval_wk,eval_mark]
    refine and_congr_right fun e => L.perm_wk h.mark i e ?_ o
    have := h.1.2
    simpa [MPT.concl,addRoot,n] using this
  | m2comm => simp only [eval_mark]; exact and_right_comm
  | m2idem => simp only [eval_mark]; exact ⟨fun k => k.1,fun k => ⟨k,k.2⟩⟩
  | m3 => exact ⟨fun k => k.1,fun k => ⟨k,L.perm_none (absent h.mark.wk.1 h.mark.1.2 k)⟩⟩
  | @flip x y n =>
    rw [eval_dax L g,eval_mark]
    constructor
    · rintro ⟨rfl | ⟨i,rfl⟩,k⟩
      · rfl
      · exact ((L.leaf h.mark).2 k).elim
    · rintro rfl; exact ⟨.inl rfl,L.perm_none St.at_none⟩
  | exch =>
    rw [eval_wk,eval_wk,eval_wk,eval_wk,eval_dax L h.wk.wk,eval_dax L g.wk.wk]
  | @m1R x A p q | @m6R x p q =>
    rw [eval_and,eval_and]
    refine exists_congr fun u => exists_congr fun v => exists_congr fun o => ?_
    refine and_congr_right fun a => ⟨?_,fun ⟨b,c⟩ => ⟨b.1,c⟩⟩
    rintro ⟨b,d,j,rfl⟩
    refine ⟨⟨b,?_⟩,d,j,rfl⟩
    have jq := i.andR cl h
    rcases j with j | ⟨-,⟨-,j⟩ | ⟨j,-⟩⟩
    · first
      | (rw [show u.at' (0::x) = ∅ from absent h.and.1.wk.1 h.and.1.1.2 a] at j
         by_cases k : v.at' (1::x) = ∅
         · rw [k] at j; exact (hact _ j).elim
         · exact ((L.act_perm h i a b d (by
            rw [show u.at' (0::x) = ∅ from absent h.and.1.wk.1 h.and.1.1.2 a]; exact j)).1
            (L.perm_none (absent h.and.1.wk.1 h.and.1.1.2 a))).elim)
      | (have hp : MGood (.and x p q) := (plug_good (.andL x .hole q) (p := .mark (0::x) p) (q := p)
            rfl (iff_of_true h.and.1.1 h.and.1.1.1)).mp h
         exact ((L.act_perm hp i a.1 b d j).1 a.2).elim)
    · exact L.half_perm h.and.2 jq h.1.2.2.2.1 b j
    · exact L.perm_none j
  | @m1L x B p q | @m6L x p q =>
    rw [eval_and,eval_and]
    refine exists_congr fun u => exists_congr fun v => exists_congr fun o => ?_
    refine ⟨?_,fun ⟨a,c⟩ => ⟨a.1,c⟩⟩
    rintro ⟨a,b,d,j,rfl⟩
    refine ⟨⟨a,?_⟩,b,d,j,rfl⟩
    have jp := i.andL cl h
    rcases j with j | ⟨-,⟨j,-⟩ | ⟨-,j⟩⟩
    · first
      | exact ((L.act_perm h i a b d j).2.1
            (L.perm_none (absent h.and.2.wk.1 h.and.2.1.2 b))).elim
      | (have hp : MGood (.and x p q) := (plug_good (.andR x p .hole) (p := .mark (1::x) q) (q := q)
            rfl (iff_of_true h.and.2.1 h.and.2.1.1)).mp h
         exact ((L.act_perm hp i a b.1 d j).2.1 b.2).elim)
    · exact L.perm_none j
    · exact L.half_perm h.and.1 jp h.1.2.2.1 a j
  | @m2and x p q =>
    have w := h.mark
    rw [eval_mark,eval_and,eval_and]
    constructor
    · rintro ⟨⟨u,v,o,a,b,d,j,rfl⟩,k⟩
      rcases j with j | ⟨rfl,j⟩
      · exact ((L.act_perm w i a b d j).2.2 k).elim
      refine ⟨u,v,∅,⟨a,?_⟩,⟨b,?_⟩,d,.inr ⟨rfl,j⟩,rfl⟩
      · rcases j with ⟨j,-⟩ | ⟨-,j⟩
        · exact L.perm_none j
        · exact L.half_perm w.and.1 (i.andL cl w) w.1.2.2.1 a j
      · rcases j with ⟨-,j⟩ | ⟨j,-⟩
        · exact L.half_perm w.and.2 (i.andR cl w) w.1.2.2.2.1 b j
        · exact L.perm_none j
    · rintro ⟨u,v,o,⟨a,a'⟩,⟨b,b'⟩,d,j,rfl⟩
      rcases j with j | ⟨rfl,j⟩
      · exact ((L.act_perm w i a b d j).1 a').elim
      exact ⟨⟨u,v,∅,a,b,d,.inr ⟨rfl,j⟩,rfl⟩,L.perm_none St.at_and_self⟩
  | @m2andL x y p q a n =>
    have w := h.mark
    have nx : y ≠ x := by rintro rfl; exact a w.1.2.2.2.2.1
    have id : Indep x y := roots_indep w.2 w.and_self h.1.2 nx.symm
    rw [eval_mark,eval_and,eval_and]
    constructor
    · rintro ⟨⟨u,v,o,e,f,d,j,rfl⟩,k⟩
      exact ⟨u,v,o,⟨e,(L.perm_andL w i e f d j id a ‹_›).mp k⟩,f,d,j,rfl⟩
    · rintro ⟨u,v,o,⟨e,k⟩,f,d,j,rfl⟩
      exact ⟨⟨u,v,o,e,f,d,j,rfl⟩,(L.perm_andL w i e f d j id a ‹_›).mpr k⟩
  | @m2andR x y p q a n =>
    have w := h.mark
    have nx : y ≠ x := by rintro rfl; exact a w.1.2.2.2.2.2.1
    have id : Indep x y := roots_indep w.2 w.and_self h.1.2 nx.symm
    rw [eval_mark,eval_and,eval_and]
    constructor
    · rintro ⟨⟨u,v,o,e,f,d,j,rfl⟩,k⟩
      exact ⟨u,v,o,e,⟨f,(L.perm_andR w i e f d j id a ‹_›).mp k⟩,d,j,rfl⟩
    · rintro ⟨u,v,o,e,⟨f,k⟩,d,j,rfl⟩
      exact ⟨⟨u,v,o,e,f,d,j,rfl⟩,(L.perm_andR w i e f d j id a ‹_›).mpr k⟩

theorem invariant (L : M.Laws G out) (cl : Closed G) (hact : ∀ o, ¬ M.act ∅ ∅ o) :
    Invariant M.eval G out where
  ctx C c e _ := ctx C c e
  rule k o e h g i _ _ := rule L cl hact o e h g i k
  rot e h _ g _ := rot L cl e h g

/-- A choice of tokens that tells two equal proofs apart shows that a scheme is needed. -/
theorem c3_single {k : Nm} (L : M.Laws G (· = k)) (c : Closed G) (hact : ∀ o, ¬ M.act ∅ ∅ o) {n : ℕ}
    {a b : Weak.WPT} (e : PWS.LKStar.Syn.Need.Check.same n a b = true) (g : In G a.concl)
    (ne : M.eval (embed a) ≠ M.eval (embed b)) : Qc3 (sch k) := by
  obtain ⟨ha,hb,i⟩ := PWS.LKStar.Syn.Need.Check.same_spec e
  exact c3_of (invariant L c hact) c ha hb g i ne

lemma ne_of {ι κ : Type} {M : Col ι κ} {a b : Weak.WPT} {x y z : Addr}
    (e : ∃ u, M.eval (embed a) u ∧ u.at' z ≠ ∅) {n : ℕ}
    (h : M.eval (embed b) = M.eval (.ax x y n)) (k : z ≠ x) (k' : z ≠ y) :
    M.eval (embed a) ≠ M.eval (embed b) := by
  intro f
  obtain ⟨u,hu,m⟩ := e
  rw [f,h] at hu
  rcases hu with rfl | ⟨i,rfl⟩
  · exact m St.at_none
  · exact m (one_at k k')

end PWS.LKStar.G12.Tint.Col

namespace PWS.LKStar.G12.Tint.Col

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch Closed In In.wk In.un In.andL In.andR i₀ i₁ base St Keep Keep.sub un_roots ctr_roots comm_spec assoc_spec
  aaL_facts aaR_facts drop_equiv indep_cons base_suffix base_two base_three keep_of suffix_moved
  andS_aa00 andS_aa01 andS_aa10 andS_aa11)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self unS_comm
  mem_unS_child mem_andS_child andS_unL andS_unR input_cases)
open PWS.LKStar.Syn.Need.Col (st_ext NoOr closed_noOr move_eq)
open PWS.LKStar.G12.Erase (Real)

variable {p q t : MPT} {x y z : Addr}

/-- A root of a unary rule holds one contact exactly when its premise does. -/
lemma single_un {ι κ : Type} {M : Col ι κ} {u : St ι κ} {r : URule} {p : MPT} {y z : Addr} {c : κ}
    (h : MGood (.un r y p)) (e : M.eval p u) (i : Indep y z) :
    (u.un r y).S c = {z} ↔ u.S c = {z} := by
  have ny : y ∉ u.S c := mem_none (absent h.un.1 h.1.2.2 e)
  have n₀ := i.cons_ne (i₀ r)
  have n₁ := i.cons_ne (i₁ r)
  constructor
  · intro k
    have hz : z ∈ (u.un r y).S c := by rw [k]; rfl
    have hz' := ((mem_unS i.ne.symm).mp hz).1
    ext w
    refine ⟨fun m => ?_,by rintro rfl; exact hz'⟩
    have in_ (a : w = i₀ r::y ∨ w = i₁ r::y) : False := by
      have : y ∈ (u.un r y).S c := mem_unS_self.mpr (by rcases a with rfl | rfl <;> simp [m])
      rw [k] at this; exact i.ne this
    have ne : w ≠ y := by rintro rfl; exact ny m
    have : w ∈ (u.un r y).S c := (mem_unS ne).mpr ⟨m,fun a => in_ (.inl a),fun a => in_ (.inr a)⟩
    rwa [k] at this
  · intro k
    ext w
    by_cases ew : w = y
    · subst ew; simp [St.un,mem_unS_self,k,n₀,n₁,i.ne]
    · simp only [St.un]; rw [mem_unS ew,k]
      simp only [Set.mem_singleton_iff]
      exact ⟨fun a => a.1,by rintro rfl; exact ⟨rfl,n₀.symm,n₁.symm⟩⟩

/-- The premise `t` of a conjunction at `x` with input `i::x` and state `w`, the other premise
having state `w'`, and the state `s` of the conclusion. -/
structure View {ι κ : Type} (M : Col ι κ) (x : Addr) (i : ℕ) (t : MPT) (w w' : St ι κ) (o : Set κ)
    (s : St ι κ) : Prop where
  good : MGood t
  ev : M.eval t w
  U : ∀ c, c ∈ s.U ↔ c ∈ w.U ∨ c ∈ w'.U
  apart : Disjoint w.U w'.U
  /-- contacts of a colour that the other premise does not have -/
  mem : ∀ c, w'.S c = ∅ → ∀ z, z ∈ s.S c ↔ z = x ∧ c ∈ o ∨ z ∈ w.S c ∧ z ≠ i::x
  at' : ∀ z, Indep x z → t.concl z ≠ none → s.at' z = w.at' z
  self : w.at' x = ∅

variable {ι κ : Type} {M : Col ι κ} {p q : MPT} {x z : Addr} {u v : St ι κ} {o : Set κ}

lemma child_none_and (h : MGood (.and x p q)) :
    (∀ j, j ≠ 0 → p.concl (j::x) = none) ∧ ∀ j, j ≠ 1 → q.concl (j::x) = none := by
  have w := h.1
  have k (j : ℕ) (a : j ≠ 0) (b : j ≠ 1) : p.concl (j::x) = none ∧ q.concl (j::x) = none := by
    have := h.child_none h.and_self j
    rw [Weak.Marked.and_concl_of_ne (cons_ne_self _ _) (by simpa using a) (by simpa using b)] at this
    exact Option.or_eq_none_iff.mp this
  refine ⟨fun j a => ?_,fun j b => ?_⟩
  · by_cases b : j = 1
    · subst b; exact (w.2.2.2.2.2.2 _).resolve_right w.2.2.2.1
    · exact (k j a b).1
  · by_cases a : j = 0
    · subst a; exact (w.2.2.2.2.2.2 _).resolve_left w.2.2.1
    · exact (k j a b).2

lemma viewL (h : MGood (.and x p q)) (e : M.eval p u) (f : M.eval q v) (d : Disjoint u.U v.U) :
    View M x 0 p u v o (u.and x v o) where
  good := h.and.1
  ev := e
  U _ := Iff.rfl
  apart := d
  self := absent h.and.1.1 h.1.2.2.2.2.1 e
  mem c hc z := by
    by_cases f : z = x
    · subst f
      simp [St.and,mem_andS_self,mem_none (absent h.and.1.1 h.1.2.2.2.2.1 e)]
    · simp only [St.and]; rw [mem_andS f,hc]
      have : z ∈ u.S c → z ≠ 1::x := by
        rintro m rfl; exact mem_none (absent h.and.1.1 ((child_none_and h).1 1 (by simp)) e) m
      simp only [Set.mem_empty_iff_false,or_false,f,false_and,false_or]
      tauto
  at' z i m := by
    rw [St.at_and i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1),
      absent h.and.2.1 ((h.1.2.2.2.2.2.2 z).resolve_left m) f,Set.union_empty]

lemma viewR (h : MGood (.and x p q)) (e : M.eval p u) (f : M.eval q v) (d : Disjoint u.U v.U) :
    View M x 1 q v u o (u.and x v o) where
  good := h.and.2
  ev := f
  U _ := or_comm
  apart := d.symm
  self := absent h.and.2.1 h.1.2.2.2.2.2.1 f
  mem c hc z := by
    by_cases f' : z = x
    · subst f'
      simp [St.and,mem_andS_self,mem_none (absent h.and.2.1 h.1.2.2.2.2.2.1 f)]
    · simp only [St.and]; rw [mem_andS f',hc]
      have : z ∈ v.S c → z ≠ 0::x := by
        rintro m rfl; exact mem_none (absent h.and.2.1 ((child_none_and h).2 0 (by simp)) f) m
      simp only [Set.mem_empty_iff_false,false_or,f',false_and]
      tauto
  at' z i m := by
    rw [St.at_and i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1),
      absent h.and.1.1 ((h.1.2.2.2.2.2.2 z).resolve_right m) e,Set.empty_union]

end PWS.LKStar.G12.Tint.Col
