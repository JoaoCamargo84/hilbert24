import ProofsWithoutSyntax.LKStarG11ColourLaws

/-! # Coloured tokens are an invariant -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.Col

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self)

variable {ι κ : Type} {M : Col ι κ} {u v w s : St ι κ} {o o' : Set κ} {n : ℕ}
  {G : Formula → Prop} {out : Nm → Prop}
  {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}

/-- States with the same contacts at every address. -/
lemma st_ext (h : ∀ z, u.at' z = v.at' z) (k : u.U = v.U) : u = v := by
  ext c z
  · exact Set.ext_iff.mp (h z) c
  · rw [k]

lemma rot_comm (L : M.Laws G out) (h : MGood (.un .ctr x p)) :
    M.eval (.un .ctr x p) s ↔ M.eval (.un .ctr x (p.readdress (commMap x))) s := by
  obtain ⟨d,a,b,c⟩ := comm_spec h
  have h' : MGood (.un .ctr x (p.readdress (commMap x))) := (Rotation.ctrComm h).good
  have ev {u : St ι κ} : M.eval (p.readdress (commMap x)) (u.move (commMap x)) ↔ M.eval p u := by
    refine moved L h.un h'.un d fun z m => ?_
    rcases ctr_roots h m with rfl | rfl | i
    · rw [a,base_two,base_three]
    · rw [b,base_two,base_three]
    · rw [c z i]
  have two : (commMap x).symm (2::x) = 3::x := commMap_symm_two x
  have three : (commMap x).symm (3::x) = 2::x := commMap_symm_three x
  have key {u : St ι κ} (hu : M.eval p u) : (u.move (commMap x)).un .ctr x = u.un .ctr x := by
    refine st_ext (fun z => ?_) rfl
    by_cases f : z = x
    · subst f
      rw [St.at_un_self,St.at_un_self]
      change (u.at' ((commMap z).symm (2::z)) ∪ u.at' ((commMap z).symm (3::z))) = _
      rw [two,three,Set.union_comm]; rfl
    by_cases f₂ : z = 2::x
    · subst f₂; ext c; simp [St.at',St.un,mem_unS f,i₀]
    by_cases f₃ : z = 3::x
    · subst f₃; ext c; simp [St.at',St.un,mem_unS f,i₁]
    rw [St.at_un (r := .ctr) f f₂ f₃,St.at_un (r := .ctr) f f₂ f₃,St.at_move']
    by_cases i : Indep x z
    · rw [show (commMap x).symm z = z from by rw [Equiv.symm_apply_eq,c z i]]
    have e₁ : p.concl z = none := by
      by_contra m; rcases ctr_roots h m with e | e | e
      exacts [f₂ e,f₃ e,i e]
    have e₂ : p.concl ((commMap x).symm z) = none := by
      by_contra m; rcases ctr_roots h m with e | e | e
      · exact f₃ (by rw [← a,← e,Equiv.apply_symm_apply])
      · exact f₂ (by rw [← b,← e,Equiv.apply_symm_apply])
      · have := c _ e; rw [Equiv.apply_symm_apply] at this; exact i (this ▸ e)
    rw [absent h.un.1 e₁ hu,absent h.un.1 e₂ hu]
  constructor
  · rintro ⟨u,e,k,rfl⟩
    refine ⟨_,ev.mpr e,?_,(key e).symm⟩
    change M.on .ctr (u.at' ((commMap x).symm (2::x))) (u.at' ((commMap x).symm (3::x)))
    rw [two,three]; exact L.on_comm k
  · rintro ⟨w,e,k,rfl⟩
    rw [← move_symm (u := w) (τ := commMap x)] at e k ⊢
    generalize w.move (commMap x).symm = u at e k ⊢
    have e' := ev.mp e
    refine ⟨u,e',?_,key e'⟩
    change M.on .ctr (u.at' ((commMap x).symm (2::x))) (u.at' ((commMap x).symm (3::x))) at k
    rw [two,three] at k; exact L.on_comm k

lemma rot_assoc (L : M.Laws G out) (h : MGood (.un .ctr x (.un .ctr (2::x) p))) :
    M.eval (.un .ctr x (.un .ctr (2::x) p)) s ↔
      M.eval (.un .ctr x (.un .ctr (3::x) (p.readdress (assocMap x)))) s := by
  obtain ⟨d,a,b,c,e⟩ := assoc_spec h
  have h' : MGood (.un .ctr x (.un .ctr (3::x) (p.readdress (assocMap x)))) :=
    (Rotation.ctrAssoc h).good
  have s₁ : (assocMap x).symm (2::x) = 2::2::x := assocMap_symm_2 x
  have s₂ : (assocMap x).symm (2::3::x) = 3::2::x := assocMap_symm_23 x
  have s₃ : (assocMap x).symm (3::3::x) = 3::x := assocMap_symm_33 x
  have root {z : Addr} (w : p.concl z ≠ none) :
      z = 2::2::x ∨ z = 3::2::x ∨ z = 3::x ∨ Indep x z := by
    rcases ctr_roots h.un w with i | i | i
    · exact .inl i
    · exact .inr (.inl i)
    have m : (MPT.un .ctr (2::x) p).concl z ≠ none := by
      simp only [MPT.concl]
      rw [unOp_of_ne _ _ i.ne.symm (i.symm.not_mem_inputs _)]
      exact w
    rcases ctr_roots h m with j | j | j
    · exact (i.ne j.symm).elim
    · exact .inr (.inr (.inl j))
    · exact .inr (.inr (.inr j))
  have ev {u : St ι κ} : M.eval (p.readdress (assocMap x)) (u.move (assocMap x)) ↔ M.eval p u := by
    refine moved L h.un.un h'.un.un d fun z m => ?_
    rcases root m with rfl | rfl | rfl | i
    · rw [a,base_two,base_two,base_two]
    · rw [b,base_two,base_three,base_three,base_two]
    · rw [c,base_three]
    · rw [e z i]
  have n₀ (d : ℕ) : d::x ≠ x := cons_ne_self d x
  have n₂ (d e k : ℕ) : d::e::x ≠ k::x := by intro f; have := congrArg List.length f; simp at this
  have n₃ (d e k : ℕ) : k::x ≠ d::e::x := (n₂ d e k).symm
  have l₂ {u : St ι κ} : (u.un .ctr (2::x)).at' (2::x) = u.at' (2::2::x) ∪ u.at' (3::2::x) :=
    St.at_un_self
  have l₃ {u : St ι κ} : (u.un .ctr (2::x)).at' (3::x) = u.at' (3::x) :=
    St.at_un (by simp) (n₃ _ _ _) (n₃ _ _ _)
  have k₃ {u : St ι κ} : (u.un .ctr (3::x)).at' (3::x) = u.at' (2::3::x) ∪ u.at' (3::3::x) :=
    St.at_un_self
  have k₂ {u : St ι κ} : (u.un .ctr (3::x)).at' (2::x) = u.at' (2::x) :=
    St.at_un (by simp) (n₃ _ _ _) (n₃ _ _ _)
  have key {u : St ι κ} (hu : M.eval p u) :
      ((u.move (assocMap x)).un .ctr (3::x)).un .ctr x = (u.un .ctr (2::x)).un .ctr x := by
    refine st_ext (fun z => ?_) rfl
    by_cases f : z = x
    · subst f
      rw [St.at_un_self,St.at_un_self]
      change ((u.move (assocMap z)).un .ctr (3::z)).at' (2::z) ∪
        ((u.move (assocMap z)).un .ctr (3::z)).at' (3::z) =
        (u.un .ctr (2::z)).at' (2::z) ∪ (u.un .ctr (2::z)).at' (3::z)
      rw [l₂,l₃,k₂,k₃,St.at_move',St.at_move',St.at_move',s₁,s₂,s₃,Set.union_assoc]
    by_cases f₂ : z = 2::x
    · subst f₂; ext c; simp [St.at',St.un,mem_unS f,i₀]
    by_cases f₃ : z = 3::x
    · subst f₃; ext c; simp [St.at',St.un,mem_unS f,i₁]
    rw [St.at_un (r := .ctr) f f₂ f₃,St.at_un (r := .ctr) f f₂ f₃]
    by_cases g₁ : z = 2::2::x
    · subst g₁
      rw [St.at_un f₃ (by simp [i₀]) (by simp [i₁]),St.at_move']
      have q₁ : (u.un .ctr (2::x)).at' (2::2::x) = ∅ := by
        ext c; simp [St.at',St.un,mem_unS f₂,i₀]
      rw [q₁]
      by_contra m
      have w := roots h.un.un.1 hu m
      have j := Equiv.apply_symm_apply (assocMap x) (2::2::x)
      rcases root w with e' | e' | e' | e'
      · rw [e',a] at j; exact n₃ _ _ _ j
      · rw [e',b] at j; simp at j
      · rw [e',c] at j; simp at j
      · have := e _ e'; rw [j] at this; rw [← this] at e'; exact e'.1 ⟨[2,2],rfl⟩
    by_cases g₂ : z = 3::2::x
    · subst g₂
      rw [St.at_un f₃ (by simp [i₀]) (by simp [i₁]),St.at_move']
      have q₁ : (u.un .ctr (2::x)).at' (3::2::x) = ∅ := by
        ext c; simp [St.at',St.un,mem_unS f₂,i₁]
      rw [q₁]
      by_contra m
      have w := roots h.un.un.1 hu m
      have j := Equiv.apply_symm_apply (assocMap x) (3::2::x)
      rcases root w with e' | e' | e' | e'
      · rw [e',a] at j; exact n₃ _ _ _ j
      · rw [e',b] at j; simp at j
      · rw [e',c] at j; simp at j
      · have := e _ e'; rw [j] at this; rw [← this] at e'; exact e'.1 ⟨[3,2],rfl⟩
    rw [St.at_un (r := .ctr) f₂ g₁ g₂]
    by_cases g₃ : z = 2::3::x
    · subst g₃
      have q₁ : ((u.move (assocMap x)).un .ctr (3::x)).at' (2::3::x) = ∅ := by
        ext c; simp [St.at',St.un,mem_unS f₃,i₀]
      rw [q₁]
      by_contra m
      rcases root (roots h.un.un.1 hu (Ne.symm m)) with e' | e' | e' | e'
      · simp at e'
      · simp at e'
      · simp at e'
      · exact e'.1 ⟨[2,3],rfl⟩
    by_cases g₄ : z = 3::3::x
    · subst g₄
      have q₁ : ((u.move (assocMap x)).un .ctr (3::x)).at' (3::3::x) = ∅ := by
        ext c; simp [St.at',St.un,mem_unS f₃,i₁]
      rw [q₁]
      by_contra m
      rcases root (roots h.un.un.1 hu (Ne.symm m)) with e' | e' | e' | e'
      · simp at e'
      · simp at e'
      · simp at e'
      · exact e'.1 ⟨[3,3],rfl⟩
    rw [St.at_un (r := .ctr) f₃ g₃ g₄,St.at_move']
    by_cases i : Indep x z
    · rw [show (assocMap x).symm z = z from by rw [Equiv.symm_apply_eq,e z i]]
    have e₁ : p.concl z = none := by
      by_contra m; rcases root m with k | k | k | k
      exacts [g₁ k,g₂ k,f₃ k,i k]
    have e₂ : p.concl ((assocMap x).symm z) = none := by
      by_contra m
      have j := Equiv.apply_symm_apply (assocMap x) z
      rcases root m with k | k | k | k
      · rw [k,a] at j; exact f₂ j.symm
      · rw [k,b] at j; exact g₃ j.symm
      · rw [k,c] at j; exact g₄ j.symm
      · have := e _ k; rw [j] at this; exact i (this ▸ k)
    rw [absent h.un.un.1 e₁ hu,absent h.un.un.1 e₂ hu]
  constructor
  · rintro ⟨_,⟨u,g,j,rfl⟩,j',rfl⟩
    change M.on .ctr ((u.un .ctr (2::x)).at' (2::x)) ((u.un .ctr (2::x)).at' (3::x)) at j'
    rw [l₂,l₃] at j'
    obtain ⟨f,f'⟩ := L.on_assoc j j'
    refine ⟨_,⟨_,ev.mpr g,?_,rfl⟩,?_,(key g).symm⟩
    · change M.on .ctr (u.at' ((assocMap x).symm (2::3::x))) (u.at' ((assocMap x).symm (3::3::x)))
      rw [s₂,s₃]; exact f
    · change M.on .ctr (((u.move (assocMap x)).un .ctr (3::x)).at' (2::x))
        (((u.move (assocMap x)).un .ctr (3::x)).at' (3::x))
      rw [k₂,k₃,St.at_move',St.at_move',St.at_move',s₁,s₂,s₃]; exact f'
  · rintro ⟨_,⟨w,g,j,rfl⟩,j',rfl⟩
    rw [← move_symm (u := w) (τ := assocMap x)] at g j j' ⊢
    generalize w.move (assocMap x).symm = u at g j j' ⊢
    have g' := ev.mp g
    change M.on .ctr (u.at' ((assocMap x).symm (2::3::x))) (u.at' ((assocMap x).symm (3::3::x))) at j
    change M.on .ctr (((u.move (assocMap x)).un .ctr (3::x)).at' (2::x))
        (((u.move (assocMap x)).un .ctr (3::x)).at' (3::x)) at j'
    rw [k₂,k₃,St.at_move',St.at_move',St.at_move',s₁,s₂,s₃] at j'
    rw [s₂,s₃] at j
    obtain ⟨f,f'⟩ := L.on_assoc (L.on_comm j) (by rw [Set.union_comm]; exact L.on_comm j')
    refine ⟨_,⟨u,g',L.on_comm f,rfl⟩,?_,key g'⟩
    change M.on .ctr ((u.un .ctr (2::x)).at' (2::x)) ((u.un .ctr (2::x)).at' (3::x))
    rw [l₂,l₃,Set.union_comm]; exact L.on_comm f'

theorem rot (L : M.Laws G out) (c : Closed G) (e : Rotation p q) (h : MGood p)
    (g : In G p.concl) (m : mMixes p = 0) : M.eval p = M.eval q := by
  funext s
  apply propext
  cases e with
  | uu i _ => exact rot_uu i
  | mixL | mixR | ma00 | ma01 | ma10 | ma11 | mixComm | mixAssoc => simp [mMixes] at m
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
    (m : mMixes p = 0) (m' : mMixes q = 0) : M.eval p = M.eval q := by
  funext s
  apply propext
  cases e with
  | wmixL | wmixR | m2mixL | m2mixR | absorb => simp [mMixes] at m
  | o4 => simp [mMixes] at m'
  | exchange => rw [eval_wk,eval_wk,eval_K L hact h.wk,eval_K L hact g.wk]
  | swap =>
    rw [eval_K L hact h,eval_K L hact g]
    constructor
    · rintro ⟨u,v,a,b,d,rfl⟩; exact ⟨v,u,b,a,d.symm,St.add_comm _ _⟩
    · rintro ⟨u,v,a,b,d,rfl⟩; exact ⟨v,u,b,a,d.symm,St.add_comm _ _⟩
  | drop =>
    rw [eval_K L hact h,eval_wk,eval_wk,eval_wk]
    have z (v : St ι κ) : (St.none' : St ι κ).add v = v := by ext <;> simp [St.add,St.none']
    simp only [eval_dax L h.and.1.wk]
    constructor
    · rintro ⟨u,v,rfl,b,-,rfl⟩; rwa [z]
    · exact fun b => ⟨.none',s,rfl,b,by simp [St.none'],(z s).symm⟩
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
  rule o e h g i m m' _ := rule L cl hact o e h g i m m'
  rot e h _ g m := rot L cl e h g m

end PWS.LKStar.Syn.Need.Col
