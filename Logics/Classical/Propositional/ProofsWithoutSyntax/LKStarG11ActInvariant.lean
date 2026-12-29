import ProofsWithoutSyntax.LKStarG11ActLaws

/-! # Active roots are an invariant

`Act.invariant`: a choice with the laws of every scheme outside `out` gives an invariant of these
schemes and of the rotations. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.Act

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)

variable {M : Act} {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}
  {G : Formula → Prop} {out : Nm → Prop} {u v s : Set Addr} {n : ℕ}

lemma rot_comm (L : M.Laws out) (h : MGood (.un .ctr x p)) :
    M.sem.eval (.un .ctr x p) s ↔ M.sem.eval (.un .ctr x (p.readdress (commMap x))) s := by
  obtain ⟨d,a,b,c⟩ := comm_spec h
  have key {u : Set Addr} (hu : M.sem.eval p u) (o : Prop) :
      unS .ctr x (M.equi.act (commMap x) u : Set Addr) o = unS .ctr x u o := by
    ext z
    by_cases f : z = x
    · subst f; simp [mem_unS_self]
    rw [mem_unS f,mem_unS f]
    have g : z ≠ 2::x → z ≠ 3::x → ((commMap x).symm z ∈ u ↔ z ∈ u) := by
      intro n₂ n₃
      constructor
      · intro w
        rcases ctr_roots h (M.roots h.un.1 hu _ w) with e | e | e
        · exact (n₃ (by rw [← a,← e,Equiv.apply_symm_apply])).elim
        · exact (n₂ (by rw [← b,← e,Equiv.apply_symm_apply])).elim
        · have := c _ e
          rw [Equiv.apply_symm_apply] at this
          exact this ▸ w
      · intro w
        rcases ctr_roots h (M.roots h.un.1 hu _ w) with e | e | e
        · exact (n₂ e).elim
        · exact (n₃ e).elim
        · rwa [show (commMap x).symm z = z from by rw [Equiv.symm_apply_eq,c _ e]]
    change ((commMap x).symm z ∈ u ∧ z ≠ 2::x ∧ z ≠ 3::x) ↔ (z ∈ u ∧ z ≠ 2::x ∧ z ≠ 3::x)
    constructor
    · rintro ⟨w,m,k⟩; exact ⟨(g m k).mp w,m,k⟩
    · rintro ⟨w,m,k⟩; exact ⟨(g m k).mpr w,m,k⟩
  have two : (commMap x).symm (2::x) = 3::x := commMap_symm_two x
  have three : (commMap x).symm (3::x) = 2::x := commMap_symm_three x
  constructor
  · rintro ⟨u,e,o,k,rfl⟩
    refine ⟨_,(M.equi.eval d).mpr e,o,?_,(key e o).symm⟩
    change M.on .ctr ((commMap x).symm (2::x) ∈ u) ((commMap x).symm (3::x) ∈ u) o
    rw [two,three]; exact L.comm _ _ _ k
  · rintro ⟨w,e,o,k,rfl⟩
    have back : M.equi.act (commMap x) (M.equi.act (commMap x).symm w) = w := M.equi.symm _ _
    rw [← back] at e k ⊢
    rw [M.equi.eval d] at e
    generalize M.equi.act (commMap x).symm w = u at e k ⊢
    refine ⟨u,e,o,?_,key e o⟩
    change M.on .ctr ((commMap x).symm (2::x) ∈ u) ((commMap x).symm (3::x) ∈ u) o at k
    rw [two,three] at k; exact L.comm _ _ _ k

lemma rot_assoc (L : M.Laws out) (h : MGood (.un .ctr x (.un .ctr (2::x) p))) :
    M.sem.eval (.un .ctr x (.un .ctr (2::x) p)) s ↔
      M.sem.eval (.un .ctr x (.un .ctr (3::x) (p.readdress (assocMap x)))) s := by
  obtain ⟨d,a,b,c,e⟩ := assoc_spec h
  have s₁ : (assocMap x).symm (2::x) = 2::2::x := assocMap_symm_2 x
  have s₂ : (assocMap x).symm (2::3::x) = 3::2::x := assocMap_symm_23 x
  have s₃ : (assocMap x).symm (3::3::x) = 3::x := assocMap_symm_33 x
  have s₄ : (assocMap x).symm (3::x) = 2::x := assocMap_symm_3 x
  have s₅ : (assocMap x).symm x = x := assocMap_symm_self x
  have n₀ (d : ℕ) : d::x ≠ x := cons_ne_self d x
  have n₁ (d e : ℕ) : d::e::x ≠ x := by intro f; have := congrArg List.length f; simp at this; omega
  have n₂ (d e k : ℕ) : d::e::x ≠ k::x := by intro f; have := congrArg List.length f; simp at this
  have n₃ (d e k : ℕ) : k::x ≠ d::e::x := (n₂ d e k).symm
  have root {u : Set Addr} {z : Addr} (hu : M.sem.eval p u) (w : z ∈ u) :
      z = 2::2::x ∨ z = 3::2::x ∨ z = 3::x ∨ Indep x z := by
    rcases ctr_roots h.un (M.roots h.un.un.1 hu _ w) with i | i | i
    · exact .inl i
    · exact .inr (.inl i)
    have m : (MPT.un .ctr (2::x) p).concl z ≠ none := by
      simp only [MPT.concl]
      rw [unOp_of_ne _ _ i.ne.symm (i.symm.not_mem_inputs _)]
      exact M.roots h.un.un.1 hu _ w
    rcases ctr_roots h m with j | j | j
    · exact (i.ne j.symm).elim
    · exact .inr (.inr (.inl j))
    · exact .inr (.inr (.inr j))
  have key {u : Set Addr} (hu : M.sem.eval p u) (m k o : Prop) :
      unS .ctr x (unS .ctr (2::x) u m) o =
        unS .ctr x (unS .ctr (3::x) (M.equi.act (assocMap x) u : Set Addr) k) o := by
    ext z
    by_cases f : z = x
    · subst f; simp [mem_unS_self]
    rw [mem_unS f,mem_unS f]
    change (_ ∧ z ≠ 2::x ∧ z ≠ 3::x) ↔ (_ ∧ z ≠ 2::x ∧ z ≠ 3::x)
    refine and_congr_left fun ⟨g₂,g₃⟩ => ?_
    rw [mem_unS g₂,mem_unS g₃]
    change (z ∈ u ∧ z ≠ 2::2::x ∧ z ≠ 3::2::x) ↔
      ((assocMap x).symm z ∈ u ∧ z ≠ 2::3::x ∧ z ≠ 3::3::x)
    constructor
    · rintro ⟨w,h₂,h₃⟩
      rcases root hu w with i | i | i | i
      · exact (h₂ i).elim
      · exact (h₃ i).elim
      · exact (g₃ i).elim
      refine ⟨by rwa [show (assocMap x).symm z = z from by rw [Equiv.symm_apply_eq,e _ i]],?_,?_⟩
      · rintro rfl; exact i.1 ⟨[2,3],rfl⟩
      · rintro rfl; exact i.1 ⟨[3,3],rfl⟩
    · rintro ⟨w,h₂,h₃⟩
      rcases root hu w with i | i | i | i
      · exact (g₂ (by rw [← a,← i,Equiv.apply_symm_apply])).elim
      · exact (h₂ (by rw [← b,← i,Equiv.apply_symm_apply])).elim
      · exact (h₃ (by rw [← c,← i,Equiv.apply_symm_apply])).elim
      have j := e _ i
      rw [Equiv.apply_symm_apply] at j
      rw [← j] at w i
      refine ⟨w,?_,?_⟩
      · rintro rfl; exact i.1 ⟨[2,2],rfl⟩
      · rintro rfl; exact i.1 ⟨[3,2],rfl⟩
  have l₂ {u : Set Addr} {m : Prop} : (2::x ∈ unS .ctr (2::x) u m) ↔ m := mem_unS_self
  have l₃ {u : Set Addr} {m : Prop} : (3::x ∈ unS .ctr (2::x) u m) ↔ 3::x ∈ u := by
    rw [mem_unS (by simp)]; simp [i₀,i₁,n₃]
  have k₃ {u : Set Addr} {m : Prop} : (3::x ∈ unS .ctr (3::x) u m) ↔ m := mem_unS_self
  have k₂ {u : Set Addr} {m : Prop} : (2::x ∈ unS .ctr (3::x) u m) ↔ 2::x ∈ u := by
    rw [mem_unS (by simp)]; simp [i₀,i₁,n₃]
  constructor
  · rintro ⟨_,⟨u,g,m,j,rfl⟩,o,j',rfl⟩
    change M.on .ctr (2::x ∈ unS .ctr (2::x) u m) (3::x ∈ unS .ctr (2::x) u m) o at j'
    rw [l₂,l₃] at j'
    obtain ⟨k,f,f'⟩ := L.assoc _ _ _ _ _ j j'
    refine ⟨_,⟨_,(M.equi.eval d).mpr g,k,?_,rfl⟩,o,?_,key g m k o⟩
    · change M.on .ctr ((assocMap x).symm (2::3::x) ∈ u) ((assocMap x).symm (3::3::x) ∈ u) k
      rw [s₂,s₃]; exact f
    · change M.on .ctr (2::x ∈ unS .ctr (3::x) _ k) (3::x ∈ unS .ctr (3::x) _ k) o
      rw [k₂,k₃]
      change M.on .ctr ((assocMap x).symm (2::x) ∈ u) k o
      rw [s₁]; exact f'
  · rintro ⟨_,⟨w,g,k,j,rfl⟩,o,j',rfl⟩
    have back : M.equi.act (assocMap x) (M.equi.act (assocMap x).symm w) = w := M.equi.symm _ _
    rw [← back] at g j j' ⊢
    rw [M.equi.eval d] at g
    generalize M.equi.act (assocMap x).symm w = u at g j j' ⊢
    change M.on .ctr ((assocMap x).symm (2::3::x) ∈ u) ((assocMap x).symm (3::3::x) ∈ u) k at j
    rw [s₂,s₃] at j
    change M.on .ctr (2::x ∈ unS .ctr (3::x) _ k) (3::x ∈ unS .ctr (3::x) _ k) o at j'
    rw [k₂,k₃] at j'
    change M.on .ctr ((assocMap x).symm (2::x) ∈ u) k o at j'
    rw [s₁] at j'
    -- associativity in the other direction, from commutativity
    obtain ⟨m,f,f'⟩ := L.assoc _ _ _ _ _ (L.comm _ _ _ j) (L.comm _ _ _ j')
    refine ⟨_,⟨u,g,m,L.comm _ _ _ f,rfl⟩,o,?_,(key g m k o).symm⟩
    change M.on .ctr (2::x ∈ unS .ctr (2::x) u m) (3::x ∈ unS .ctr (2::x) u m) o
    rw [l₂,l₃]; exact L.comm _ _ _ f'

theorem rot (L : M.Laws out) (e : Rotation p q) (h : MGood p) (m : mMixes p = 0) :
    M.sem.eval p = M.sem.eval q := by
  funext s
  apply propext
  cases e with
  | uu i _ => exact rot_uu i
  | mixL | mixR | ma00 | ma01 | ma10 | ma11 | mixComm | mixAssoc => simp [mMixes] at m
  | andL i _ => exact rot_andL i h
  | andR i _ => exact rot_andR i h
  | aa00 i k _ => exact rot_aa00 i k h
  | aa01 i k _ => exact rot_aa01 i k h
  | aa10 i k _ => exact rot_aa10 i k h
  | aa11 i k _ => exact rot_aa11 i k h
  | ctrComm _ => exact rot_comm L h
  | ctrAssoc _ => exact rot_assoc L h

lemma sem_mark_right (L : ∀ b o, M.con False b o → ¬ b)
    (k : ∀ u, M.sem.eval p u → 0::x ∉ u) :
    M.sem.eval (.and x p q) s ↔ M.sem.eval (.and x p (.mark (1::x) q)) s := by
  rw [eval_and,eval_and]
  refine exists_congr fun u => exists_congr fun v => ?_
  rw [eval_mark]
  constructor
  · rintro ⟨a,b,o,c,e⟩
    refine ⟨a,⟨b,?_⟩,o,c,e⟩
    simp only [k u a] at c
    exact L _ _ c
  · rintro ⟨a,b,c⟩; exact ⟨a,b.1,c⟩

lemma sem_mark_left (L : ∀ a o, M.con a False o → ¬ a)
    (k : ∀ v, M.sem.eval q v → 1::x ∉ v) :
    M.sem.eval (.and x p q) s ↔ M.sem.eval (.and x (.mark (0::x) p) q) s := by
  rw [eval_and,eval_and]
  refine exists_congr fun u => exists_congr fun v => ?_
  rw [eval_mark]
  constructor
  · rintro ⟨a,b,o,c,e⟩
    refine ⟨⟨a,?_⟩,b,o,c,e⟩
    simp only [k v b] at c
    exact L _ _ c
  · rintro ⟨a,b,c⟩; exact ⟨a.1,b,c⟩

theorem rule (L : M.Laws out) {n : Nm} (o : ¬ out n) (e : R n p q) (h : MGood p) (g : MGood q)
    (m : mMixes p = 0) (m' : mMixes q = 0) : M.sem.eval p = M.sem.eval q := by
  funext s
  apply propext
  cases e with
  | wmixL | wmixR | m2mixL | m2mixR | absorb => simp [mMixes] at m
  | o4 => simp [mMixes] at m'
  | exchange => rw [eval_wk,eval_wk,eval_K L h.wk,eval_K L g.wk]
  | swap =>
    rw [eval_K L h,eval_K L g]
    constructor
    · rintro ⟨u,v,a,b,rfl⟩; exact ⟨v,u,b,a,Set.union_comm _ _⟩
    · rintro ⟨u,v,a,b,rfl⟩; exact ⟨v,u,b,a,Set.union_comm _ _⟩
  | drop =>
    rw [eval_K L h,eval_wk,eval_wk,eval_wk]
    simp only [eval_dax L]
    constructor
    · rintro ⟨u,v,rfl,b,rfl⟩; simpa using b
    · exact fun b => ⟨∅,s,rfl,b,by simp⟩
  | o2a => exact sem_o2 (.inl ⟨rfl,rfl⟩) h fun a k => by simpa using L.o2a o a k
  | o2b => exact sem_o2 (.inr ⟨rfl,rfl⟩) h fun a k => by simpa using L.o2b o a k
  | ww | wun_or0 | wun_or1 | wun_or2 | wun_ctr => simp only [eval_wk,eval_un]
  | wandL | wandR => simp only [eval_wk,eval_and]
  | @o3a x A p =>
    rw [eval_un,eval_un]
    refine exists_congr fun u => ?_
    rw [eval_wk]
    refine and_congr_right fun a => exists_congr fun k => ?_
    have n : 0::x ∉ u := absent h.un.wk.1 h.un.1.2 a
    simp only [i₀,i₁,n,L.o3a o A]; rfl
  | @o3b x B p =>
    rw [eval_un,eval_un]
    refine exists_congr fun u => ?_
    rw [eval_wk]
    refine and_congr_right fun a => exists_congr fun k => ?_
    have n : 1::x ∉ u := absent h.un.wk.1 h.un.1.2 a
    simp only [i₀,i₁,n,L.o3b o B]; rfl
  | @o3c x A B p =>
    rw [sem_o3 h (fun {u} a => ?_) (L.o3c o B),eval_wk,eval_wk]
    rw [eval_wk] at a
    exact ⟨absent h.un.wk.1 h.un.1.2 a,fun k => child_absent h (d:=1) (by simp [URule.digits])
      (show M.sem.eval (.wk (0::x) A p) u from eval_wk.mpr a) k⟩
  | @o3d x A B p =>
    rw [sem_o3 h (fun {u} a => ?_) (L.o3d o A),eval_wk,eval_wk]
    rw [eval_wk] at a
    exact ⟨fun k => child_absent h (d:=0) (by simp [URule.digits])
      (show M.sem.eval (.wk (1::x) B p) u from eval_wk.mpr a) k,absent h.un.wk.1 h.un.1.2 a⟩
  | @m2un_or0 x B p =>
    have one {u} (e : M.sem.eval p u) : 1::x ∉ u := child_absent h.mark (by simp [URule.digits]) e
    refine sem_m2un _ (fun u => ?_) (fun u e c => ?_) (L.m2un_or0 o B False).2
    · rw [eval_mark]
      exact ⟨fun k => ⟨k.1,k.2,one k.1⟩,fun k => ⟨k.1,k.2.1⟩⟩
    · have n : i₁ (.or₀ B)::x ∉ u := one e
      simp only [n] at c
      exact ⟨(L.m2un_or0 o B _).1 c,n⟩
  | @m2un_or1 x B p =>
    have one {u} (e : M.sem.eval p u) : 0::x ∉ u := child_absent h.mark (by simp [URule.digits]) e
    refine sem_m2un _ (fun u => ?_) (fun u e c => ?_) (L.m2un_or1 o B False).2
    · rw [eval_mark]
      exact ⟨fun k => ⟨k.1,one k.1,k.2⟩,fun k => ⟨k.1,k.2.2⟩⟩
    · have n : i₀ (.or₁ B)::x ∉ u := one e
      simp only [n] at c
      exact ⟨n,(L.m2un_or1 o B _).1 c⟩
  | @m2un_or2 x p =>
    exact sem_m2un _ (fun u => eval_marks2) (fun _ _ => (L.m2un_or2 o _ _).1)
      (L.m2un_or2 o False False).2
  | @m2un_ctr x p =>
    exact sem_m2un _ (fun u => eval_marks2) (fun _ _ => (L.m2un_ctr o _ _).1)
      (L.m2un_ctr o False False).2
  | m2side_or0 n | m2side_or1 n | m2side_or2 n | m2side_ctr n => exact sem_m2side h n
  | m2wk => simp only [eval_mark,eval_wk]
  | m2comm => simp only [eval_mark]; tauto
  | m2idem => simp only [eval_mark]; tauto
  | m3 =>
    rw [eval_mark,eval_wk]
    exact ⟨fun k => k.1,fun k => ⟨k,absent h.mark.wk.1 h.mark.1.2 k⟩⟩
  | flip => rw [eval_dax L,eval_mark,eval_ax,L.flip o]
  | exch => simp only [eval_wk,eval_dax L]
  | m1R => exact sem_mark_right (L.right (.inl o)) fun u a => absent h.and.1.wk.1 h.and.1.1.2 (eval_wk.mp a)
  | m6R => exact sem_mark_right (L.right (.inr o)) fun u a => (eval_mark.mp a).2
  | m1L => exact sem_mark_left (L.left (.inl o)) fun u a => absent h.and.2.wk.1 h.and.2.1.2 (eval_wk.mp a)
  | m6L => exact sem_mark_left (L.left (.inr o)) fun u a => (eval_mark.mp a).2
  | @m2and x p q =>
    rw [eval_mark,eval_and,eval_and]
    constructor
    · rintro ⟨⟨u,v,a,b,k,c,rfl⟩,n⟩
      rw [mem_andS_self] at n
      have : k = False := by simpa using n
      subst this
      have d := L.m2and o _ _ c
      exact ⟨u,v,eval_mark.mpr ⟨a,d.1⟩,eval_mark.mpr ⟨b,d.2⟩,False,c,rfl⟩
    · rintro ⟨u,v,a,b,k,c,rfl⟩
      rw [eval_mark] at a b
      refine ⟨⟨u,v,a.1,b.1,k,c,rfl⟩,?_⟩
      rw [mem_andS_self]
      simp only [a.2,b.2] at c
      exact (L.kk k).mp c
  | @m2andL x y p q a n =>
    have w := h.mark
    have nx : y ≠ x := by rintro rfl; exact a w.1.2.2.2.2.1
    have n1 : y ≠ 1::x := by rintro rfl; exact (w.1.2.2.2.2.2.2 _).elim a w.1.2.2.2.1
    have b := (w.1.2.2.2.2.2.2 y).resolve_left a
    rw [eval_mark,eval_and,eval_and]
    constructor
    · rintro ⟨⟨u,v,i,j,k,c,rfl⟩,m⟩
      rw [mem_andS nx] at m
      exact ⟨u,v,eval_mark.mpr ⟨i,fun f => m ⟨.inl f,n,n1⟩⟩,j,k,c,rfl⟩
    · rintro ⟨u,v,i,j,k,c,rfl⟩
      rw [eval_mark] at i
      refine ⟨⟨u,v,i.1,j,k,c,rfl⟩,fun m => ?_⟩
      rw [mem_andS nx] at m
      exact m.1.elim i.2 (absent w.and.2.1 b j)
  | @m2andR x y p q a n =>
    have w := h.mark
    have nx : y ≠ x := by rintro rfl; exact a w.1.2.2.2.2.2.1
    have n1 : y ≠ 0::x := by rintro rfl; exact (w.1.2.2.2.2.2.2 _).elim w.1.2.2.1 a
    have b := (w.1.2.2.2.2.2.2 y).resolve_right a
    rw [eval_mark,eval_and,eval_and]
    constructor
    · rintro ⟨⟨u,v,i,j,k,c,rfl⟩,m⟩
      rw [mem_andS nx] at m
      exact ⟨u,v,i,eval_mark.mpr ⟨j,fun f => m ⟨.inr f,n1,n⟩⟩,k,c,rfl⟩
    · rintro ⟨u,v,i,j,k,c,rfl⟩
      rw [eval_mark] at j
      refine ⟨⟨u,v,i,j.1,k,c,rfl⟩,fun m => ?_⟩
      rw [mem_andS nx] at m
      exact m.1.elim (absent w.and.1.1 b i) j.2

theorem invariant (L : M.Laws out) (G : Formula → Prop) : Invariant M.sem.eval G out where
  ctx C _ e _ := Sem.ctx _ C e
  rule o e h g _ m m' _ := rule L o e h g m m'
  rot e h _ _ m := rot L e h m

end PWS.LKStar.Syn.Need.Act
