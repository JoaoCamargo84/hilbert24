import ProofsWithoutSyntax.LKStarG11BarrierLaws

/-! # `wun_ctr` is needed

The barrier is an invariant of the rotations and of all schemes but `wun_ctr`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.Barrier

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (unS mem_unS mem_unS_self mem_unS_child unS_comm)
open Col (NoOr closed_noOr)

variable {p q t : MPT} {x y z i j k l : Addr} {A B : Formula} {Γ Δ Θ Λ : ASeq}
  {n : ℕ} {u v w s : Bs} {P Q R : Bs → Prop}

/-! ## Permutations of addresses -/

def act (τ : Addr ≃ Addr) (s : Bs) : Bs := ⟨{z | τ.symm z ∈ s.a},{z | τ.symm z ∈ s.dn},s.two,s.b⟩

lemma act_symm (τ : Addr ≃ Addr) (s : Bs) : act τ (act τ.symm s) = s := by
  refine Bs.ext ?_ ?_ rfl rfl <;> ext z <;> simp [act]

lemma act_low {τ : Addr ≃ Addr} : Low (fun z => Γ (τ.symm z)) (act τ u) ↔ Low Γ u := by
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨r,C,D,f,g,h⟩; exact ⟨τ.symm r,C,D,f,g,h⟩
  · rintro ⟨r,C,D,f,g,h⟩
    exact ⟨τ r,C,D,by simpa using f,by simpa [act] using g,by simpa [act] using h⟩

lemma act_un {τ : Addr ≃ Addr} (d : ∀ d, τ (d::x) = d::τ x) :
    act τ (un .ctr x u) = un .ctr (τ x) (act τ u) := by
  have e (k : ℕ) (z) : τ.symm z = k::x ↔ z = k::τ x := by rw [Equiv.symm_apply_eq,d]
  have e' (z) : τ.symm z = x ↔ z = τ x := Equiv.symm_apply_eq _
  have m (k : ℕ) : τ.symm (k::τ x) = k::x := (e k _).mpr rfl
  have me : Meets .ctr (τ x) (act τ u) ↔ Meets .ctr x u := by
    simp only [Meets,act,Set.mem_setOf_eq,i₀,i₁,m]
  refine Bs.ext ?_ ?_ rfl ?_
  · ext z
    simp only [act,un,unS,Set.mem_setOf_eq,e',i₀,i₁,m,ne_eq,e]
  · ext z
    simp only [un]; rw [me]
    simp only [act,unS,Set.mem_setOf_eq,e',i₀,i₁,m,ne_eq,e]
  · simp only [un]; rw [me]; rfl

lemma act_comb {τ : Addr ≃ Addr} {P' Q' : Bs → Prop} (hp : ∀ {u}, P u → P' (act τ u))
    (hq : ∀ {u}, Q u → Q' (act τ u)) (h : Comb i j x Γ Δ P Q s) :
    Comb (τ i) (τ j) (τ x) (fun z => Γ (τ.symm z)) (fun z => Δ (τ.symm z)) P' Q' (act τ s) := by
  have m (k u) : τ k ∈ (act τ u).a ↔ k ∈ u.a := by simp [act]
  have m' (k u) : τ k ∈ (act τ u).dn ↔ k ∈ u.dn := by simp [act]
  have e (z k) : τ.symm z = k ↔ z = τ k := Equiv.symm_apply_eq _
  have a (i j Δ u) : act τ (side i (fresh x j Δ) u) =
      side (τ i) (fresh (τ x) (τ j) fun z => Δ (τ.symm z)) (act τ u) := by
    refine Bs.ext rfl ?_ rfl rfl
    ext z
    simp only [side]; rw [m']
    simp only [act,fresh,Set.mem_setOf_eq,ne_eq,e]
  rcases h with ⟨u,h,n,rfl⟩ | ⟨v,h,n,rfl⟩ | ⟨u,v,h,h',n,n',o,o',rfl⟩
  · exact .inl ⟨_,hp h,by rwa [m],a ..⟩
  · exact .inr (.inl ⟨_,hq h,by rwa [m],a ..⟩)
  · refine .inr (.inr ⟨_,_,hp h,hq h',by rwa [m],by rwa [m],o,o',Bs.ext ?_ rfl rfl rfl⟩)
    ext z
    simp only [act,join,Set.mem_setOf_eq,ne_eq,e]

lemma forward {τ : Addr ≃ Addr} (h : MGood p) (g : In NoOr p.concl) (d : Respects τ p)
    (e : eval p s) : eval (p.readdress τ) (act τ s) := by
  induction p generalizing s with
  | ax a b n =>
    subst e
    refine Bs.ext ?_ rfl rfl rfl
    ext z
    simp [act,Equiv.symm_apply_eq]
  | star | mix => exact e.elim
  | mark x p i =>
    exact ⟨i h.mark g (fun y a => d y a) e.1,by simpa [act] using e.2⟩
  | wk x A p i =>
    obtain ⟨u,e,rfl⟩ := e
    refine ⟨_,i h.wk (g.wk h) (fun y a => d y a) e,?_⟩
    rw [show (p.readdress τ).concl = fun z => p.concl (τ.symm z) from
      funext (concl_readdress τ p fun y a => d y a),act_low]
    refine Bs.ext rfl ?_ rfl rfl
    ext z
    simp [act,add,Equiv.symm_apply_eq]
  | un r x p i =>
    obtain ⟨u,e,rfl⟩ := e
    obtain rfl := Direct.no_disj (by simp [NoOr]) h g
    exact ⟨_,i h.un (g.un closed_noOr h) (fun y a => d y (.inr a)) e,act_un (d x (.inl rfl))⟩
  | and x p q i j =>
    have k := act_comb (fun e => i h.and.1 (g.andL closed_noOr h) (fun y a => d y (.inr (.inl a))) e)
      (fun e => j h.and.2 (g.andR closed_noOr h) (fun y a => d y (.inr (.inr a))) e) e
    rw [d x (.inl rfl),d x (.inl rfl)] at k
    simp only [MPT.readdress,eval]
    rwa [show (p.readdress τ).concl = fun z => p.concl (τ.symm z) from
      funext (concl_readdress τ p fun y a => d y (.inr (.inl a))),
      show (q.readdress τ).concl = fun z => q.concl (τ.symm z) from
      funext (concl_readdress τ q fun y a => d y (.inr (.inr a)))]

lemma eval_act {τ : Addr ≃ Addr} (h : MGood p) (g : In NoOr p.concl) (h' : MGood (p.readdress τ))
    (d : Respects τ p) : eval (p.readdress τ) s ↔ ∃ u, eval p u ∧ s = act τ u := by
  constructor
  · intro e
    have g' : In NoOr (p.readdress τ).concl := fun z A e => g _ A (by rwa [concl_readdress τ p d] at e)
    have a := forward h' g' (respects_symm d) e
    rw [readdress_twice] at a
    have i : p.readdress (τ.symm ∘ τ) = p := by
      clear h h' g g' a d e
      induction p <;> simp only [MPT.readdress, Function.comp_apply, Equiv.symm_apply_apply, *]
    rw [i] at a
    exact ⟨_,a,(act_symm τ s).symm⟩
  · rintro ⟨u,e,rfl⟩; exact forward h g d e

/-! ## Contraction -/

lemma eval_un : eval (.un .ctr x p) s ↔ ∃ u, eval p u ∧ s = un .ctr x u := Iff.rfl

lemma drop_state {c d : ℕ} {τ : Addr ≃ Addr} (b : Copies d c) (I : Inv Γ u) (hx : Γ x = none)
    (no : Γ (d::x) = none) (m : τ (c::x) = x) (o : ∀ z, Γ z ≠ none → z ≠ c::x → τ z = z) :
    un .ctr x (add {d::x} (Low Γ u) u) = act τ u := by
  have key {S : Set Addr} (hS : ∀ z ∈ S, Γ z ≠ none) (z : Addr) :
      τ.symm z ∈ S ↔ (z = x ∧ c::x ∈ S) ∨ (z ≠ x ∧ z ≠ c::x ∧ z ∈ S) := by
    by_cases f : z = x
    · subst f
      rw [show τ.symm z = c::z from by rw [Equiv.symm_apply_eq,m]]; simp
    constructor
    · intro w
      have n : τ.symm z ≠ c::x := fun e => f (by rw [← m,← e,Equiv.apply_symm_apply])
      have g := o _ (hS _ w) n
      rw [Equiv.apply_symm_apply] at g
      exact .inr ⟨f,fun e => n (g ▸ e),g ▸ w⟩
    · rintro (⟨e,-⟩ | ⟨-,n,w⟩)
      · exact (f e).elim
      rwa [show τ.symm z = z from by rw [Equiv.symm_apply_eq,o z (hS z w) n]]
  have na := I.na no
  have nd := I.nd no
  have me : ¬ Meets .ctr x (add {d::x} (Low Γ u) u) := by
    rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun k => na k.1
    · exact fun k => na k.2.1
  refine Bs.ext ?_ ?_ rfl (propext ⟨fun h => h.elim id fun h => (me h).elim,.inl⟩)
  · ext z
    change _ ↔ τ.symm z ∈ u.a
    rw [key I.a]
    by_cases f : z = x
    · subst f
      rw [mem_un_a_self]
      change 2::z ∈ u.a ∨ 3::z ∈ u.a ↔ _
      rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [na]
    · rw [mem_un_a f]
      change z ∈ u.a ∧ _ ↔ _
      have : z = d::x → z ∉ u.a := by rintro rfl; exact na
      rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  · ext z
    change _ ↔ τ.symm z ∈ u.dn
    rw [key I.dn]
    have lo := fun k : c::x ∈ u.dn => I.isLow k
    have ne : c::x ≠ d::x := by rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    by_cases f : z = x
    · subst f
      rw [mem_un_dn_self]
      rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · change _ ∧ (2::z ∈ u.dn ∨ _ ∧ 2::z = 2::z) ∧ (3::z ∈ u.dn ∨ _ ∧ 3::z = 2::z) ↔ _
        simp only [ne]; tauto
      · change _ ∧ (2::z ∈ u.dn ∨ _ ∧ 2::z = 3::z) ∧ (3::z ∈ u.dn ∨ _ ∧ 3::z = 3::z) ↔ _
        simp only [ne]; tauto
    · rw [mem_un_dn f]
      change _ ∧ (z ∈ u.dn ∨ _ ∧ z = d::x) ∧ _ ↔ _
      have : z = d::x → z ∉ u.dn := by rintro rfl; exact nd
      rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

lemma eval_o2 {c d : ℕ} (b : Copies d c) (h : MGood (.un .ctr x (.wk (d::x) A p)))
    (g : In NoOr (MPT.un .ctr x (.wk (d::x) A p)).concl) (h' : MGood (p.readdress (dropCopy x c))) :
    eval (.un .ctr x (.wk (d::x) A p)) s ↔ eval (p.readdress (dropCopy x c)) s := by
  have so := (only_copy b h).1
  have hx : p.concl x = none := by
    have := h.1.2.2
    simpa [MPT.concl,addRoot,(cons_ne_self d x).symm] using this
  have gp := (g.un closed_noOr h).wk h.un
  obtain ⟨τ,a,e,m,o⟩ := drop_equiv h.un.wk so
  rw [e] at h' ⊢
  rw [eval_act h.un.wk gp h' a]
  constructor
  · rintro ⟨_,⟨u,k,rfl⟩,rfl⟩
    exact ⟨u,k,drop_state b (inv h.un.wk gp k) hx h.un.1.2 m o⟩
  · rintro ⟨u,k,rfl⟩
    exact ⟨_,⟨u,k,rfl⟩,(drop_state b (inv h.un.wk gp k) hx h.un.1.2 m o).symm⟩

lemma un_swap (i : Indep x y) : un .ctr x (un .ctr y u) = un .ctr y (un .ctr x u) := by
  have m {x y} (i : Indep x y) (u) : Meets .ctr x (un .ctr y u) ↔ Meets .ctr x u := by
    unfold Meets
    exact and_congr (mem_unS_child i) (and_congr (mem_unS_child i) Iff.rfl)
  have a := m i u
  have b := m i.symm u
  refine Bs.ext ?_ ?_ rfl ?_
  · change unS .ctr x (unS .ctr y u.a _) _ = unS .ctr y (unS .ctr x u.a _) _
    rw [unS_comm i]
    simp only [un,mem_unS_child i,mem_unS_child i.symm]
  · ext z
    have n := i.ne
    have c (d : ℕ) : d::x ≠ y ∧ d::x ≠ 2::y ∧ d::x ≠ 3::y :=
      ⟨i.cons_ne d,i.cons_ne_cons _ _,i.cons_ne_cons _ _⟩
    have c' (d : ℕ) : d::y ≠ x ∧ d::y ≠ 2::x ∧ d::y ≠ 3::x :=
      ⟨i.symm.cons_ne d,i.symm.cons_ne_cons _ _,i.symm.cons_ne_cons _ _⟩
    have e (k : ℕ) : k::x ∈ (un .ctr y u).dn ↔ ¬ Meets .ctr y u ∧ k::x ∈ u.dn := by
      rw [mem_un_dn (c k).1]; have := c k; tauto
    have e' (k : ℕ) : k::y ∈ (un .ctr x u).dn ↔ ¬ Meets .ctr x u ∧ k::y ∈ u.dn := by
      rw [mem_un_dn (c' k).1]; have := c' k; tauto
    by_cases f : z = x
    · subst f
      rw [mem_un_dn_self,mem_un_dn n,mem_un_dn_self,a,b,e,e]
      have := i.ne_cons 2; have := i.ne_cons 3; tauto
    by_cases f' : z = y
    · subst f'
      rw [mem_un_dn_self,mem_un_dn f,mem_un_dn_self,a,b,e',e']
      have := i.symm.ne_cons 2; have := i.symm.ne_cons 3; tauto
    rw [mem_un_dn f,mem_un_dn f',mem_un_dn f',mem_un_dn f,a,b]
    tauto
  · change ((u.b ∨ Meets .ctr y u) ∨ Meets .ctr x (un .ctr y u)) =
      ((u.b ∨ Meets .ctr x u) ∨ Meets .ctr y (un .ctr x u))
    rw [a,b]; exact propext or_right_comm

lemma rot_comm (h : MGood (.un .ctr x p)) (g : In NoOr (MPT.un .ctr x p).concl) :
    eval (.un .ctr x p) s ↔ eval (.un .ctr x (p.readdress (commMap x))) s := by
  obtain ⟨d,a,b,c⟩ := comm_spec h
  have h' := (Rotation.ctrComm h).good.un
  have gp := g.un closed_noOr h
  have two : (commMap x).symm (2::x) = 3::x := commMap_symm_two x
  have three : (commMap x).symm (3::x) = 2::x := commMap_symm_three x
  have key {u} (e : eval p u) : un .ctr x u = un .ctr x (act (commMap x) u) := by
    have I := inv h.un gp e
    have m {S : Set Addr} (hS : ∀ z ∈ S, p.concl z ≠ none) {z : Addr} (n₂ : z ≠ 2::x)
        (n₃ : z ≠ 3::x) : (commMap x).symm z ∈ S ↔ z ∈ S := by
      constructor
      · intro w
        rcases ctr_roots h (hS _ w) with e | e | e
        · exact (n₃ (by rw [← a,← e,Equiv.apply_symm_apply])).elim
        · exact (n₂ (by rw [← b,← e,Equiv.apply_symm_apply])).elim
        · have := c _ e
          rw [Equiv.apply_symm_apply] at this
          exact this ▸ w
      · intro w
        rcases ctr_roots h (hS _ w) with e | e | e
        · exact (n₂ e).elim
        · exact (n₃ e).elim
        · rwa [show (commMap x).symm z = z from by rw [Equiv.symm_apply_eq,c _ e]]
    have me : Meets .ctr x (act (commMap x) u) ↔ Meets .ctr x u := by
      simp only [Meets,act,Set.mem_setOf_eq,i₀,i₁,two,three]; tauto
    refine Bs.ext ?_ ?_ rfl ?_
    · ext z
      by_cases f : z = x
      · subst f
        rw [mem_un_a_self,mem_un_a_self]
        simp only [act,Set.mem_setOf_eq,two,three]; exact or_comm
      · rw [mem_un_a f,mem_un_a f]
        exact and_congr_left fun n => (m I.a n.1 n.2).symm
    · ext z
      by_cases f : z = x
      · subst f
        rw [mem_un_dn_self,mem_un_dn_self,me]
        simp only [act,Set.mem_setOf_eq,two,three]; tauto
      · rw [mem_un_dn f,mem_un_dn f,me]
        exact and_congr_right fun _ => and_congr_left fun n => (m I.dn n.1 n.2).symm
    · simp only [un]; rw [me]; rfl
  rw [eval_un,eval_un]
  constructor
  · rintro ⟨u,e,rfl⟩; exact ⟨_,(eval_act h.un gp h' d).mpr ⟨u,e,rfl⟩,key e⟩
  · rintro ⟨_,e,rfl⟩
    obtain ⟨u,k,rfl⟩ := (eval_act h.un gp h' d).mp e
    exact ⟨u,k,(key k).symm⟩

lemma assoc_dn {A B C T a b c : Prop} : ¬ ((A ∨ B) ∧ C ∧ T) ∧ (¬ (A ∧ B ∧ T) ∧ a ∧ b) ∧
    ¬ (A ∧ B ∧ T) ∧ c ↔ ¬ (A ∧ (B ∨ C) ∧ T) ∧ (¬ (B ∧ C ∧ T) ∧ a) ∧ ¬ (B ∧ C ∧ T) ∧ b ∧ c := by
  by_cases A <;> by_cases B <;> by_cases C <;> by_cases T <;> simp_all [and_assoc]

lemma assoc_other {A B C T a b : Prop} : ¬ ((A ∨ B) ∧ C ∧ T) ∧ (¬ (A ∧ B ∧ T) ∧ a) ∧ b ↔
    ¬ (A ∧ (B ∨ C) ∧ T) ∧ (¬ (B ∧ C ∧ T) ∧ a) ∧ b := by
  by_cases A <;> by_cases B <;> by_cases C <;> by_cases T <;> simp_all

lemma assoc_b {A B C T b : Prop} : (b ∨ A ∧ B ∧ T) ∨ (A ∨ B) ∧ C ∧ T ↔
    (b ∨ B ∧ C ∧ T) ∨ A ∧ (B ∨ C) ∧ T := by
  by_cases A <;> by_cases B <;> by_cases C <;> by_cases T <;> simp_all

set_option maxHeartbeats 1000000 in
lemma rot_assoc (h : MGood (.un .ctr x (.un .ctr (2::x) p)))
    (g : In NoOr (MPT.un .ctr x (.un .ctr (2::x) p)).concl) :
    eval (.un .ctr x (.un .ctr (2::x) p)) s ↔
      eval (.un .ctr x (.un .ctr (3::x) (p.readdress (assocMap x)))) s := by
  obtain ⟨d,a,b,c,e⟩ := assoc_spec h
  have h' := (Rotation.ctrAssoc h).good.un.un
  have gp := (g.un closed_noOr h).un closed_noOr h.un
  have s₁ : (assocMap x).symm (2::x) = 2::2::x := assocMap_symm_2 x
  have s₂ : (assocMap x).symm (2::3::x) = 3::2::x := assocMap_symm_23 x
  have s₃ : (assocMap x).symm (3::3::x) = 3::x := assocMap_symm_33 x
  have n₁ (d e : ℕ) : d::e::x ≠ x := by intro f; have := congrArg List.length f; simp at this; omega
  have n₂ (d e k : ℕ) : d::e::x ≠ k::x := by intro f; have := congrArg List.length f; simp at this
  have n₃ (d e k : ℕ) : k::x ≠ d::e::x := (n₂ d e k).symm
  have root {z : Addr} (w : p.concl z ≠ none) :
      z = 2::2::x ∨ z = 3::2::x ∨ z = 3::x ∨ Indep x z := by
    rcases ctr_roots h.un w with i | i | i
    · exact .inl i
    · exact .inr (.inl i)
    have m : (MPT.un .ctr (2::x) p).concl z ≠ none := by
      simp only [MPT.concl]
      rwa [unOp_of_ne _ _ i.ne.symm (i.symm.not_mem_inputs _)]
    rcases ctr_roots h m with j | j | j
    · exact (i.ne j.symm).elim
    · exact .inr (.inr (.inl j))
    · exact .inr (.inr (.inr j))
  have key {u} (hu : eval p u) : un .ctr x (un .ctr (2::x) u) =
      un .ctr x (un .ctr (3::x) (act (assocMap x) u)) := by
    have I := inv h.un.un gp hu
    -- roots other than the three copies
    have away {S : Set Addr} (hS : ∀ z ∈ S, p.concl z ≠ none) {z : Addr} (g₂ : z ≠ 2::x)
        (g₃ : z ≠ 3::x) : (z ∈ S ∧ z ≠ 2::2::x ∧ z ≠ 3::2::x) ↔
          ((assocMap x).symm z ∈ S ∧ z ≠ 2::3::x ∧ z ≠ 3::3::x) := by
      constructor
      · rintro ⟨w,h₂,h₃⟩
        rcases root (hS _ w) with i | i | i | i
        · exact (h₂ i).elim
        · exact (h₃ i).elim
        · exact (g₃ i).elim
        refine ⟨by rwa [show (assocMap x).symm z = z from by rw [Equiv.symm_apply_eq,e _ i]],?_,?_⟩
        · rintro rfl; exact i.1 ⟨[2,3],rfl⟩
        · rintro rfl; exact i.1 ⟨[3,3],rfl⟩
      · rintro ⟨w,h₂,h₃⟩
        rcases root (hS _ w) with i | i | i | i
        · exact (g₂ (by rw [← a,← i,Equiv.apply_symm_apply])).elim
        · exact (h₂ (by rw [← b,← i,Equiv.apply_symm_apply])).elim
        · exact (h₃ (by rw [← c,← i,Equiv.apply_symm_apply])).elim
        have j := e _ i
        rw [Equiv.apply_symm_apply] at j
        rw [← j] at w i
        refine ⟨w,?_,?_⟩
        · rintro rfl; exact i.1 ⟨[2,2],rfl⟩
        · rintro rfl; exact i.1 ⟨[3,2],rfl⟩
    have ne32 : (3::x : Addr) ≠ 2::x := by simp
    have ne23 : (2::x : Addr) ≠ 3::x := by simp
    have M₁ : Meets .ctr (2::x) u ↔ 2::2::x ∈ u.a ∧ 3::2::x ∈ u.a ∧ u.two := Iff.rfl
    have M₂ : Meets .ctr (3::x) (act (assocMap x) u) ↔ 3::2::x ∈ u.a ∧ 3::x ∈ u.a ∧ u.two := by
      simp only [Meets,act,Set.mem_setOf_eq,i₀,i₁,s₂,s₃]
    have l₂ : 2::x ∈ (un .ctr (2::x) u).a ↔ 2::2::x ∈ u.a ∨ 3::2::x ∈ u.a := mem_un_a_self
    have l₃ : 3::x ∈ (un .ctr (2::x) u).a ↔ 3::x ∈ u.a := by
      rw [mem_un_a ne32]; simp [n₃]
    have k₃ : 3::x ∈ (un .ctr (3::x) (act (assocMap x) u)).a ↔ 3::2::x ∈ u.a ∨ 3::x ∈ u.a := by
      rw [mem_un_a_self]; simp only [act,Set.mem_setOf_eq,s₂,s₃]
    have k₂ : 2::x ∈ (un .ctr (3::x) (act (assocMap x) u)).a ↔ 2::2::x ∈ u.a := by
      rw [mem_un_a ne23]; simp only [act,Set.mem_setOf_eq,s₁]; simp [n₃]
    have L₂ : 2::x ∈ (un .ctr (2::x) u).dn ↔ ¬ Meets .ctr (2::x) u ∧ 2::2::x ∈ u.dn ∧
        3::2::x ∈ u.dn := mem_un_dn_self
    have L₃ : 3::x ∈ (un .ctr (2::x) u).dn ↔ ¬ Meets .ctr (2::x) u ∧ 3::x ∈ u.dn := by
      rw [mem_un_dn ne32]; simp [n₃]
    have K₃ : 3::x ∈ (un .ctr (3::x) (act (assocMap x) u)).dn ↔
        ¬ Meets .ctr (3::x) (act (assocMap x) u) ∧ 3::2::x ∈ u.dn ∧ 3::x ∈ u.dn := by
      rw [mem_un_dn_self]; simp only [act,Set.mem_setOf_eq,s₂,s₃]
    have K₂ : 2::x ∈ (un .ctr (3::x) (act (assocMap x) u)).dn ↔
        ¬ Meets .ctr (3::x) (act (assocMap x) u) ∧ 2::2::x ∈ u.dn := by
      rw [mem_un_dn ne23]; simp only [act,Set.mem_setOf_eq,s₁]; simp [n₃]
    have N₁ : Meets .ctr x (un .ctr (2::x) u) ↔ (2::2::x ∈ u.a ∨ 3::2::x ∈ u.a) ∧ 3::x ∈ u.a ∧
        u.two := and_congr l₂ (and_congr l₃ Iff.rfl)
    have N₂ : Meets .ctr x (un .ctr (3::x) (act (assocMap x) u)) ↔ 2::2::x ∈ u.a ∧
        (3::2::x ∈ u.a ∨ 3::x ∈ u.a) ∧ u.two := and_congr k₂ (and_congr k₃ Iff.rfl)
    have d₂ := I.apart (2::2::x)
    have d₃ := I.apart (3::2::x)
    have d₄ := I.apart (3::x)
    refine Bs.ext ?_ ?_ rfl ?_
    · ext z
      by_cases f : z = x
      · subst f; rw [mem_un_a_self (u := un .ctr (2::z) u),mem_un_a_self (u := un .ctr (3::z) _),l₂,l₃,k₂,k₃]; exact or_assoc
      rw [mem_un_a f,mem_un_a f]
      refine and_congr_left fun g => ?_
      rw [mem_un_a g.1,mem_un_a g.2]
      exact away I.a g.1 g.2
    · ext z
      by_cases f : z = x
      · subst f; rw [mem_un_dn_self (u := un .ctr (2::z) u),mem_un_dn_self (u := un .ctr (3::z) _),L₂,L₃,K₂,K₃,N₁,N₂,M₁,M₂]; exact assoc_dn
      rw [mem_un_dn f,mem_un_dn f,N₁,N₂]
      by_cases g₂ : z = 2::x
      · exact iff_of_false (fun h => h.2.2.1 g₂) (fun h => h.2.2.1 g₂)
      by_cases g₃ : z = 3::x
      · exact iff_of_false (fun h => h.2.2.2 g₃) (fun h => h.2.2.2 g₃)
      rw [mem_un_dn g₂,mem_un_dn g₃,M₁,M₂]
      have := away I.dn g₂ g₃
      change _ ↔ _ ∧ (_ ∧ (assocMap x).symm z ∈ u.dn ∧ _) ∧ _
      rw [← this]; exact assoc_other
    · change ((u.b ∨ _) ∨ _) = ((u.b ∨ _) ∨ _)
      rw [N₁,N₂,M₁,M₂]; exact propext assoc_b
  constructor
  · rintro ⟨_,⟨u,k,rfl⟩,rfl⟩
    exact ⟨_,⟨_,(eval_act h.un.un gp h' d).mpr ⟨u,k,rfl⟩,rfl⟩,key k⟩
  · rintro ⟨_,⟨_,k,rfl⟩,rfl⟩
    obtain ⟨u,o,rfl⟩ := (eval_act h.un.un gp h' d).mp k
    exact ⟨_,⟨u,o,rfl⟩,(key o).symm⟩

/-! ## A contraction and a conjunction -/

lemma un_live (h : MGood (.un .ctr y p)) :
    (MPT.un .ctr y p).concl z ≠ none ↔ z = y ∨ z ≠ 2::y ∧ z ≠ 3::y ∧ p.concl z ≠ none := by
  by_cases f : z = y
  · subst f; exact iff_of_true h.un_seq (.inl rfl)
  by_cases a : z = 2::y
  · subst a; simp [h.child_none h.un_seq 2]
  by_cases b : z = 3::y
  · subst b; simp [h.child_none h.un_seq 3]
  rw [un_away f a b]; simp [f,a,b]

lemma rot_andL (i : Indep x y) (h : MGood (.and x (.un .ctr y p) q))
    (h' : MGood (.un .ctr y (.and x p q)))
    (g : In NoOr (MPT.and x (.un .ctr y p) q).concl) :
    eval (.and x (.un .ctr y p) q) s ↔ eval (.un .ctr y (.and x p q)) s := by
  have gp := (g.andL closed_noOr h)
  obtain ⟨A,a,b,-⟩ := ctr_copies h.and.1
  exact comb_un (concl_and h'.un) (fun e => inv h.and.1.un (gp.un closed_noOr h.and.1) e)
    (fun e => inv h.and.2 (g.andR closed_noOr h) e) (i.cons_ne 0) (i.cons_ne_cons _ _)
    (i.cons_ne_cons _ _) i.ne (i.ne_cons 2) (i.ne_cons 3) (by rw [a]; simp) (a.trans b.symm)
    h.and.1.1.2.2 ((h.1.2.2.2.2.2.2 y).resolve_left h.and.1.un_seq) fun _ => un_live h.and.1

lemma rot_andR (i : Indep x y) (h : MGood (.and x q (.un .ctr y p)))
    (h' : MGood (.un .ctr y (.and x q p)))
    (g : In NoOr (MPT.and x q (.un .ctr y p)).concl) :
    eval (.and x q (.un .ctr y p)) s ↔ eval (.un .ctr y (.and x q p)) s := by
  have gp := (g.andR closed_noOr h)
  obtain ⟨A,a,b,-⟩ := ctr_copies h.and.2
  refine comb_comm.trans ((comb_un (concl_and h'.un).symm
    (fun e => inv h.and.2.un (gp.un closed_noOr h.and.2) e)
    (fun e => inv h.and.1 (g.andL closed_noOr h) e) (i.cons_ne 1) (i.cons_ne_cons _ _)
    (i.cons_ne_cons _ _) i.ne (i.ne_cons 2) (i.ne_cons 3) (by rw [a]; simp) (a.trans b.symm)
    h.and.2.1.2.2 ((h.1.2.2.2.2.2.2 y).resolve_right h.and.2.un_seq)
    fun _ => un_live h.and.2).trans ?_)
  exact exists_congr fun u => and_congr_left fun _ => comb_comm

lemma comb_symm : Comb i j x Γ Δ P Q = Comb j i x Δ Γ Q P := funext fun _ => propext comb_comm

theorem rot (e : Rotation p q) (h : MGood p) (h' : MGood q) (g : In NoOr p.concl)
    (m : mMixes p = 0) : eval p = eval q := by
  funext s
  apply propext
  cases e with
  | mixL | mixR | ma00 | ma01 | ma10 | ma11 | mixComm | mixAssoc => simp [mMixes] at m
  | uu i _ =>
    obtain rfl := Direct.no_disj (by simp [NoOr]) h g
    obtain rfl := Direct.no_disj (by simp [NoOr]) h.un (g.un closed_noOr h)
    constructor
    · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩; exact ⟨_,⟨u,e,rfl⟩,un_swap i⟩
    · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩; exact ⟨_,⟨u,e,rfl⟩,un_swap i.symm⟩
  | andL i _ =>
    obtain rfl := Direct.no_disj (by simp [NoOr]) h.and.1 (g.andL closed_noOr h)
    exact rot_andL i h h' g
  | andR i _ =>
    obtain rfl := Direct.no_disj (by simp [NoOr]) h.and.2 (g.andR closed_noOr h)
    exact rot_andR i h h' g
  | aa00 i k _ =>
    have g₁ := g.andL closed_noOr h
    exact comb_comb (concl_and h.and.1) (concl_and h'.and.1) (i.cons_ne_cons _ _) (i.ne_cons 0)
      (i.symm.ne_cons 0) (fun e => inv h.and.1.and.1 (g₁.andL closed_noOr h.and.1) e)
      (fun e => inv h.and.1.and.2 (g₁.andR closed_noOr h.and.1) e)
      (fun e => inv h.and.2 (g.andR closed_noOr h) e)
  | aa01 i k _ =>
    have g₁ := g.andL closed_noOr h
    have c := comb_comb (s := s) (concl_and h.and.1).symm (concl_and h'.and.2) (i.cons_ne_cons _ _)
      (i.ne_cons 1) (i.symm.ne_cons 0) (fun e => inv h.and.1.and.2 (g₁.andR closed_noOr h.and.1) e)
      (fun e => inv h.and.1.and.1 (g₁.andL closed_noOr h.and.1) e)
      (fun e => inv h.and.2 (g.andR closed_noOr h) e)
    rw [comb_symm (i := 1::_) (j := 0::_) (x := _) (P := eval _) (Q := eval _)] at c
    exact c.trans comb_comm
  | aa10 i k _ =>
    have g₁ := g.andR closed_noOr h
    have c := comb_comb (s := s) (concl_and h.and.2) (concl_and h'.and.1).symm (i.cons_ne_cons _ _)
      (i.ne_cons 0) (i.symm.ne_cons 1) (fun e => inv h.and.2.and.1 (g₁.andL closed_noOr h.and.2) e)
      (fun e => inv h.and.2.and.2 (g₁.andR closed_noOr h.and.2) e)
      (fun e => inv h.and.1 (g.andL closed_noOr h) e)
    refine comb_comm.trans (c.trans ?_)
    rw [comb_symm (i := 1::_) (j := 0::_) (P := eval _) (Q := eval _)]; rfl
  | aa11 i k _ =>
    have g₁ := g.andR closed_noOr h
    have c := comb_comb (s := s) (concl_and h.and.2).symm (concl_and h'.and.2).symm
      (i.cons_ne_cons _ _) (i.ne_cons 1) (i.symm.ne_cons 1)
      (fun e => inv h.and.2.and.2 (g₁.andR closed_noOr h.and.2) e)
      (fun e => inv h.and.2.and.1 (g₁.andL closed_noOr h.and.2) e)
      (fun e => inv h.and.1 (g.andL closed_noOr h) e)
    refine comb_comm.trans (Iff.trans ?_ (c.trans (Iff.trans ?_ comb_comm)))
    · simp only [eval]; rw [comb_symm (i := 0::_) (j := 1::_) (P := eval _) (Q := eval _)]
    · simp only [eval]; rw [comb_symm (i := 1::_) (j := 0::_) (P := eval _) (Q := eval _)]
  | ctrComm _ => exact rot_comm h g
  | ctrAssoc _ => exact rot_assoc h g

/-! ## The schemes -/

lemma no_or {r : URule} (n : r ≠ .ctr) (h : MGood (.un r x p)) (g : In NoOr (MPT.un r x p).concl) :
    False := n (Direct.no_disj (by simp [NoOr]) h g)

theorem rule {n : Nm} (o : n ≠ .wun_ctr) (e : Need.R n p q) (h : MGood p) (h' : MGood q)
    (g : In NoOr p.concl) (m : mMixes p = 0) (m' : mMixes q = 0) : eval p = eval q := by
  funext s
  apply propext
  cases e with
  | wun_ctr => exact (o rfl).elim
  | wmixL | wmixR | m2mixL | m2mixR | absorb => simp [mMixes] at m
  | o4 => simp [mMixes] at m'
  | wun_or0 | wun_or1 | wun_or2 | o3a | o3b | o3c | o3d => exact (no_or (by simp) h g).elim
  | m2un_or0 | m2un_or1 | m2un_or2 | m2side_or0 | m2side_or1 | m2side_or2 =>
    exact (no_or (by simp) h.mark g).elim
  | @exchange x y A B D E p q =>
    have gK := g.wk h
    have Ip {u} (e : eval p u) := inv h.wk.and.1.wk ((gK.andL closed_noOr h.wk).wk h.wk.and.1) e
    have Iq {u} (e : eval q u) := inv h.wk.and.2.wk ((gK.andR closed_noOr h.wk).wk h.wk.and.2) e
    have li z : (MPT.wk x (.conj A B) (K y D E p q)).concl z ≠ none ↔
        (MPT.wk y (.conj D E) (K x A B p q)).concl z ≠ none := by
      rw [wk_live,wk_live,K_live h.wk,K_live h'.wk]; tauto
    have a {u} (e : eval p u) := up_up (Ip e) (le_K h.wk).1 (le_wk h)
    have a' {u} (e : eval q u) := up_up (Iq e) (le_K h.wk).2 (le_wk h)
    have b {u} (e : eval p u) := up_up (Ip e) (le_K h'.wk).1 (le_wk h')
    have b' {u} (e : eval q u) := up_up (Iq e) (le_K h'.wk).2 (le_wk h')
    rw [eval_wk h,eval_wk h']
    simp only [eval_K h.wk Ip Iq,eval_K h'.wk Ip Iq]
    constructor
    · rintro ⟨_,⟨u,e,rfl⟩ | ⟨u,e,rfl⟩,rfl⟩
      · exact ⟨_,.inl ⟨u,e,rfl⟩,(a e).trans ((up_congr li).trans (b e).symm)⟩
      · exact ⟨_,.inr ⟨u,e,rfl⟩,(a' e).trans ((up_congr li).trans (b' e).symm)⟩
    · rintro ⟨_,⟨u,e,rfl⟩ | ⟨u,e,rfl⟩,rfl⟩
      · exact ⟨_,.inl ⟨u,e,rfl⟩,(b e).trans ((up_congr li).symm.trans (a e).symm)⟩
      · exact ⟨_,.inr ⟨u,e,rfl⟩,(b' e).trans ((up_congr li).symm.trans (a' e).symm)⟩
  | @swap x A B p q =>
    have Ip {u} (e : eval p u) := inv h.and.1.wk ((g.andL closed_noOr h).wk h.and.1) e
    have Iq {u} (e : eval q u) := inv h.and.2.wk ((g.andR closed_noOr h).wk h.and.2) e
    have li z : (K x A B p q).concl z ≠ none ↔ (K x A B q p).concl z ≠ none := by
      rw [K_live h,K_live h']; tauto
    rw [eval_K h Ip Iq,eval_K h' Iq Ip,or_comm]
    simp only [up_congr li]
  | @drop x a b A B n p =>
    have Iq {u} (e : eval p u) := inv h.and.2.wk ((g.andR closed_noOr h).wk h.and.2) e
    have Ip {u} (e : eval (dax a b n) u) : Inv (dax a b n).concl u := (eval_dax e).elim
    have li z : (K x A B (dax a b n) p).concl z ≠ none ↔ (MPT.wk x (.conj A B)
        (.wk a (.lit n false) (.wk b (.lit n true) p))).concl z ≠ none := by
      rw [K_live h,wk_live,wk_live,wk_live,dax_live]; tauto
    have l₁ := le_wk h'.wk.wk
    have l₂ := le_wk h'.wk
    have l₃ : Le p.concl (MPT.wk a (.lit n false) (.wk b (.lit n true) p)).concl := fun z m =>
      (l₂ z (by rwa [l₁ z m])).trans (l₁ z m)
    have key {u} (e : eval p u) := (congrArg _ (up_up (Iq e) l₁ l₂)).trans
      (up_up (Iq e) l₃ (le_wk h'))
    rw [eval_K h Ip Iq,eval_wk h']
    simp only [eval_wk h'.wk,eval_wk h'.wk.wk]
    constructor
    · rintro (⟨u,e,-⟩ | ⟨u,e,rfl⟩)
      · exact (eval_dax e).elim
      · exact ⟨_,⟨_,⟨u,e,rfl⟩,rfl⟩,(up_congr li).trans (key e).symm⟩
    · rintro ⟨_,⟨_,⟨u,e,rfl⟩,rfl⟩,rfl⟩
      exact .inr ⟨u,e,(key e).trans (up_congr li).symm⟩
  | o2a => exact eval_o2 (.inl ⟨rfl,rfl⟩) h g h'
  | o2b => exact eval_o2 (.inr ⟨rfl,rfl⟩) h g h'
  | @ww x y A B p =>
    have I {u} (e : eval p u) := inv h.wk.wk ((g.wk h).wk h.wk) e
    have li z : (MPT.wk y B (.wk x A p)).concl z ≠ none ↔ (MPT.wk x A (.wk y B p)).concl z ≠ none := by
      simp only [wk_live]; tauto
    have a {u} (e : eval p u) := up_up (I e) (le_wk h.wk) (le_wk h)
    have b {u} (e : eval p u) := up_up (I e) (le_wk h'.wk) (le_wk h')
    rw [eval_wk h,eval_wk h']
    simp only [eval_wk h.wk,eval_wk h'.wk]
    constructor
    · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
      exact ⟨_,⟨u,e,rfl⟩,(a e).trans ((up_congr li).trans (b e).symm)⟩
    · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
      exact ⟨_,⟨u,e,rfl⟩,(b e).trans ((up_congr li).symm.trans (a e).symm)⟩
  | wandL b =>
    exact comb_wk (concl_and h'.wk) (fun e => inv h.and.1.wk ((g.andL closed_noOr h).wk h.and.1) e)
      (fun e => inv h.and.2 (g.andR closed_noOr h) e) b h.and.1.1.2
  | wandR b =>
    refine comb_comm.trans ((comb_wk (concl_and h'.wk).symm
      (fun e => inv h.and.2.wk ((g.andR closed_noOr h).wk h.and.2) e)
      (fun e => inv h.and.1 (g.andL closed_noOr h) e) b h.and.2.1.2).trans ?_)
    exact exists_congr fun u => and_congr_left fun _ => comb_comm
  | @m2un_ctr x p =>
    constructor
    · rintro ⟨⟨u,e,rfl⟩,k⟩
      rw [mem_un_a_self,not_or] at k
      exact ⟨u,⟨⟨e,k.2⟩,k.1⟩,rfl⟩
    · rintro ⟨u,⟨⟨e,k₃⟩,k₂⟩,rfl⟩
      exact ⟨⟨u,e,rfl⟩,by rw [mem_un_a_self,not_or]; exact ⟨k₂,k₃⟩⟩
  | @m2side_ctr x y p n =>
    have c (d : ℕ) : y ≠ d::x := fun e => h.1.2 (e ▸ h.mark.child_none h.mark.un_seq d)
    constructor
    · rintro ⟨⟨u,e,rfl⟩,k⟩
      rw [mem_un_a n] at k
      exact ⟨u,⟨e,fun a => k ⟨a,c 2,c 3⟩⟩,rfl⟩
    · rintro ⟨u,⟨e,k⟩,rfl⟩
      exact ⟨⟨u,e,rfl⟩,by rw [mem_un_a n]; exact fun a => k a.1⟩
  | m2wk =>
    constructor
    · rintro ⟨⟨u,e,rfl⟩,k⟩; exact ⟨u,⟨e,k⟩,rfl⟩
    · rintro ⟨u,⟨e,k⟩,rfl⟩; exact ⟨⟨u,e,rfl⟩,k⟩
  | m2and =>
    have w := h.mark
    exact comb_both (fun e => inv w.and.1 (In.andL closed_noOr w g) e)
      (fun e => inv w.and.2 (In.andR closed_noOr w g) e) w.1.2.2.2.2.1 w.1.2.2.2.2.2.1
  | m2andL a n =>
    have w := h.mark
    exact comb_mark (fun e => inv w.and.1 (In.andL closed_noOr w g) e)
      (fun e => inv w.and.2 (In.andR closed_noOr w g) e) n
      (by rintro rfl; exact a w.1.2.2.2.2.1) ((w.1.2.2.2.2.2.2 _).resolve_left a)
  | m2andR a n =>
    have w := h.mark
    refine (and_congr_left fun _ => comb_comm).trans ((comb_mark
      (fun e => inv w.and.2 (In.andR closed_noOr w g) e)
      (fun e => inv w.and.1 (In.andL closed_noOr w g) e) n
      (by rintro rfl; exact a w.1.2.2.2.2.2.1) ((w.1.2.2.2.2.2.2 _).resolve_right a)).trans comb_comm)
  | m2comm => simp only [eval]; tauto
  | m2idem => simp only [eval]; tauto
  | m3 =>
    refine ⟨fun k => k.1,fun k => ⟨k,?_⟩⟩
    obtain ⟨u,e,rfl⟩ := k
    exact (inv h'.wk (g.wk h') e).na h'.1.2
  | m1R =>
    refine comb_other fun {u} e => ?_
    obtain ⟨u,e,rfl⟩ := e
    exact (inv h.and.1.wk ((g.andL closed_noOr h).wk h.and.1) e).na h.and.1.1.2
  | m6R => exact comb_other fun e => e.2
  | m1L =>
    refine comb_comm.trans ((comb_other fun {u} e => ?_).trans comb_comm)
    obtain ⟨u,e,rfl⟩ := e
    exact (inv h.and.2.wk ((g.andR closed_noOr h).wk h.and.2) e).na h.and.2.1.2
  | m6L => exact comb_comm.trans ((comb_other fun e => e.2).trans comb_comm)
  | flip =>
    refine iff_of_false ?_ eval_dax
    rintro ⟨rfl,k⟩; exact k (.inr rfl)
  | exch =>
    refine iff_of_false ?_ ?_
    · rintro ⟨_,⟨_,e,-⟩,-⟩; exact eval_dax e
    · rintro ⟨_,⟨_,e,-⟩,-⟩; exact eval_dax e

lemma ctx (C : Context) (c : p.concl = q.concl) (e : eval p = eval q) :
    eval (C.plug p) = eval (C.plug q) := by
  induction C with
  | hole => exact e
  | _ =>
    rename_i i
    have k := fun C : Context => plug_concl C c
    simp only [Context.plug,eval,i,k]

theorem invariant : Invariant eval NoOr (· = .wun_ctr) where
  ctx C c e _ := ctx C c e
  rule o e h h' g m m' _ := rule o e h h' g m m'
  rot e h h' g m := rot e h h' g m

/-! ## Two proofs -/

open Act (l d)
open Weak.WPT

def goodB : Formula → Bool
  | .lit _ _ => true
  | .conj A B => goodB A && goodB B
  | .disj _ _ => false

lemma good_ofB : ∀ A : Formula, goodB A = true → NoOr A
  | .lit _ _,_ => trivial
  | .conj A B,h => by
    simp only [goodB,Bool.and_eq_true] at h
    exact ⟨good_ofB A h.1,good_ofB B h.2⟩

def core : Weak.WPT := .and [4] (.ax [2,5] [0,4] 1) (.ax [3,5] [1,4] 1)

lemma core_state (e : eval (embed core) s) : s = join [0,4] [1,4] [4]
    ⟨{[2,5],[0,4]},∅,False,False⟩ ⟨{[3,5],[1,4]},∅,False,False⟩ := by
  rcases e with ⟨_,rfl,m,-⟩ | ⟨_,rfl,m,-⟩ | ⟨_,_,rfl,rfl,-,-,-,-,rfl⟩
  · exact (m (.inr rfl)).elim
  · exact (m (.inr rfl)).elim
  · rfl

lemma core_conj {r : Addr} {C D : Formula}
    (k : (embed (Weak.WPT.un .ctr [5] core)).concl r = some (.conj C D)) : r = [4] := by
  by_contra o
  have no (a : Addr) (h : (embed (Weak.WPT.un .ctr [5] core)).concl a = none) : r ≠ a := by
    rintro rfl; rw [h] at k; cases k
  have h₅ : r ≠ [5] := by
    rintro rfl
    rw [show (embed (Weak.WPT.un .ctr [5] core)).concl [5] = some (.lit 1 false) by decide +kernel] at k
    cases k
  have h₁ := no [2,5] (by decide +kernel)
  have h₂ := no [3,5] (by decide +kernel)
  have h₃ := no [0,4] (by decide +kernel)
  have h₄ := no [1,4] (by decide +kernel)
  have e := un_away (p := embed core) h₅ h₁ h₂
  have e' : (embed core).concl r = none := by
    refine (Weak.Marked.and_concl_of_ne o h₃ h₄).trans ?_
    refine Option.or_eq_none_iff.mpr ⟨?_,?_⟩
    · change (MPT.ax [2,5] [0,4] 1).concl r = none
      simp [MPT.concl,axOp,h₁,h₃]
    · change (MPT.ax [3,5] [1,4] 1).concl r = none
      simp [MPT.concl,axOp,h₂,h₄]
  exact absurd (k.symm.trans (e.trans e')) (by simp)

/-- **A weakening has to pass a contraction.** Without `wun_ctr` no family of the other schemes
presents equality of Mix-free proofs. -/
theorem wun_ctr_needed : Needed FreePresents mixless s_wun_ctr := by
  obtain ⟨ha,hb,i⟩ := Check.same_spec (n := 9) (a := Weak.WPT.un .ctr [5] (wk [6] (l 5) core))
    (b := wk [6] (l 5) (Weak.WPT.un .ctr [5] core)) (by decide +kernel)
  refine needed_one (n := .wun_ctr) invariant closed_noOr ha hb rfl rfl
    (Direct.in_of good_ofB (by decide +kernel)) i ?_
  intro e
  let c := join [0,4] [1,4] [4] ⟨{[2,5],[0,4]},∅,False,False⟩ ⟨{[3,5],[1,4]},∅,False,False⟩
  have hc : eval (embed core) c :=
    .inr (.inr ⟨_,_,rfl,rfl,.inr rfl,.inr rfl,id,id,rfl⟩)
  let f := un .ctr [5] c
  have hf : eval (embed (Weak.WPT.un .ctr [5] core)) f := ⟨c,hc,rfl⟩
  have two : Meets .ctr [5] c := ⟨by simp [c,join,i₀],by simp [c,join,i₁],trivial⟩
  have lo : Low (embed (Weak.WPT.un .ctr [5] core)).concl f := by
    refine ⟨.inr two,fun ⟨r,C,D,k,n,_⟩ => ?_⟩
    have hr : r = [4] := by
      exact core_conj k
    subst hr
    exact n ((mem_un_a (by simp)).mpr ⟨.inl rfl,by simp,by simp⟩)
  have := (congrFun e (add {[6]} (Low (embed (Weak.WPT.un .ctr [5] core)).concl f) f)).mpr
    ⟨f,hf,rfl⟩
  obtain ⟨_,⟨u,hu,rfl⟩,k⟩ := this
  obtain rfl := core_state hu
  have m : [6] ∈ (add {[6]} (Low (embed (Weak.WPT.un .ctr [5] core)).concl f) f).dn := .inr ⟨lo,rfl⟩
  rw [k,mem_un_dn (by simp)] at m
  rcases m.2.1 with m | m
  · exact m
  · exact m.1.1

end PWS.LKStar.Syn.Need.Barrier
