import ProofsWithoutSyntax.LKStarG12Need

/-! # c3: sets of active roots, with Mix

The choices of G11-b and their laws are used unchanged. A state of Mix is the union of states of
its premises. So a scheme is needed also with Mix, if a choice of G11-b shows it (`Act.needed`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Need.Act

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch In Closed Act i₀ i₁ un_roots ctr_roots comm_spec assoc_spec
  aaL_facts aaR_facts drop_equiv)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_unS_self mem_andS mem_andS_self input_cases
  unS_comm mem_unS_child mem_andS_child andS_unL andS_unR Laws)
open PWS.LKStar.G12.Erase (Real)

variable {M : Act} {p q t P Q T : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}
  {G : Formula → Prop} {out : Nm → Prop} {u v w s : Set Addr} {n : ℕ}

def sm (M : Act) : Sem (Set Addr) where
  ax x y _ s := M.leaf x y s
  un r x u s := ∃ o : Prop, M.on r (i₀ r::x ∈ u) (i₁ r::x ∈ u) o ∧ s = unS r x u o
  and x u v s := ∃ o : Prop, M.con (0::x ∈ u) (1::x ∈ v) o ∧ s = andS x u v o
  wk _ _ u s := s = u
  mark x u s := s = u ∧ x ∉ u
  mix u v s := s = u ∪ v

/-- Active roots are roots. -/
lemma roots (h : p.WF) {s : Set Addr} (e : (sm M).eval p s) : ∀ z ∈ s, p.concl z ≠ none := by
  induction p generalizing s with
  | ax a b n =>
    intro z m
    rcases M.sub e m with rfl | rfl <;> simp [MPT.concl,axOp]
    split_ifs <;> simp
  | star => exact e.elim
  | mix p q i j =>
    obtain ⟨u,v,e,f,rfl⟩ := e
    intro z m
    rcases m with m | m
    · exact mix_ne_none_left (i h.1 e z m)
    · exact mix_ne_none_right (j h.2.1 f z m)
  | mark x p i =>
    obtain ⟨u,e,rfl,-⟩ := e
    exact i h.1 e
  | wk x A p i =>
    obtain ⟨u,e,rfl⟩ := e
    intro z m
    simp only [MPT.concl,addRoot]
    split_ifs
    · simp
    · exact i h.1 e z m
  | un r x p i =>
    obtain ⟨u,e,o,-,rfl⟩ := e
    intro z m
    by_cases n : z = x
    · subst n; simpa only [MPT.concl,unOp_self] using h.2.1
    obtain ⟨m,a,b⟩ := (mem_unS n).mp m
    simp only [MPT.concl]
    rw [unOp_of_ne _ _ n (by cases r <;> simpa [URule.digits,i₀,i₁] using (by
      first | exact a | exact b | exact ⟨a,b⟩))]
    exact i h.1 e z m
  | and x p q i j =>
    obtain ⟨u,v,e,f,o,-,rfl⟩ := e
    intro z m
    by_cases n : z = x
    · subst n; simpa only [MPT.concl,andOp_self] using andSeq_live h.2.2.1 h.2.2.2.1
    obtain ⟨m,a,b⟩ := (mem_andS n).mp m
    rw [Weak.Marked.and_concl_of_ne n a b]
    rcases m with m | m
    · exact or_ne_none_left (i h.1 e z m)
    · have := j h.2.1 f z m
      cases p.concl z <;> simp_all

def equi (M : Act) : (sm M).Equivariant where
  act τ s := {z | τ.symm z ∈ s}
  symm τ s := by ext z; simp
  ax τ x y n s h := M.move τ h
  un τ r x u s d := by
    rintro ⟨o,a,rfl⟩
    refine ⟨o,?_,?_⟩
    · simpa [← d] using a
    ext z
    have e (k : ℕ) : τ.symm z = k::x ↔ z = k::τ x := by rw [Equiv.symm_apply_eq,d]
    have e' : τ.symm z = x ↔ z = τ x := Equiv.symm_apply_eq _
    simp only [unS,Set.mem_setOf_eq,ne_eq,e,e']
  and τ x u v s d := by
    rintro ⟨o,a,rfl⟩
    refine ⟨o,?_,?_⟩
    · simpa [← d] using a
    ext z
    have e (k : ℕ) : τ.symm z = k::x ↔ z = k::τ x := by rw [Equiv.symm_apply_eq,d]
    have e' : τ.symm z = x ↔ z = τ x := Equiv.symm_apply_eq _
    simp only [andS,Set.mem_setOf_eq,ne_eq,e,e']
  wk τ x A u s := by rintro rfl; rfl
  mark τ x u s := by rintro ⟨rfl,h⟩; exact ⟨rfl,by simpa using h⟩
  mix τ u v s := by rintro rfl; rfl

lemma eval_un {s : Set Addr} : (sm M).eval (.un r x p) s ↔ ∃ u, (sm M).eval p u ∧
    ∃ o : Prop, M.on r (i₀ r::x ∈ u) (i₁ r::x ∈ u) o ∧ s = unS r x u o := Iff.rfl
lemma eval_and {s : Set Addr} : (sm M).eval (.and x p q) s ↔ ∃ u v, (sm M).eval p u ∧
    (sm M).eval q v ∧ ∃ o : Prop, M.con (0::x ∈ u) (1::x ∈ v) o ∧ s = andS x u v o := Iff.rfl
lemma eval_wk {s : Set Addr} : (sm M).eval (.wk x A p) s ↔ (sm M).eval p s := by
  constructor
  · rintro ⟨u,h,rfl⟩; exact h
  · exact fun h => ⟨s,h,rfl⟩
lemma eval_mark {s : Set Addr} : (sm M).eval (.mark x p) s ↔ (sm M).eval p s ∧ x ∉ s := by
  constructor
  · rintro ⟨u,h,rfl,k⟩; exact ⟨h,k⟩
  · exact fun h => ⟨s,h.1,rfl,h.2⟩
lemma eval_ax {n : ℕ} {s : Set Addr} : (sm M).eval (.ax x y n) s ↔ M.leaf x y s := Iff.rfl

lemma eval_mix {s : Set Addr} : (sm M).eval (.mix p q) s ↔ ∃ u v, (sm M).eval p u ∧
    (sm M).eval q v ∧ s = u ∪ v := Iff.rfl

lemma absent (h : p.WF) (e : p.concl x = none) {s : Set Addr} (k : (sm M).eval p s) : x ∉ s :=
  fun m => roots h k x m e

lemma eval_dax (L : M.Laws out) {n : ℕ} {s : Set Addr} : (sm M).eval (dax x y n) s ↔ s = ∅ := by
  rw [dax,eval_mark,eval_ax,L.dead]

/-- The states of a proof whose unused copy is dropped. -/
lemma eval_drop {c : ℕ} (h : MGood p) (k : Sole p.concl x c) (hx : p.concl x = none)
    {s : Set Addr} : (sm M).eval (p.readdress (dropCopy x c)) s ↔ ∃ u, (sm M).eval p u ∧
      ∀ z, z ∈ s ↔ (z = x ∧ c::x ∈ u) ∨ (z ≠ x ∧ z ≠ c::x ∧ z ∈ u) := by
  obtain ⟨τ,a,e,m,o⟩ := drop_equiv h k
  have key {u : Set Addr} (hu : (sm M).eval p u) (z : Addr) :
      τ.symm z ∈ u ↔ (z = x ∧ c::x ∈ u) ∨ (z ≠ x ∧ z ≠ c::x ∧ z ∈ u) := by
    by_cases f : z = x
    · subst f
      rw [show τ.symm z = c::z from by rw [Equiv.symm_apply_eq,m]]
      simp
    constructor
    · intro w
      have n : τ.symm z ≠ c::x := fun e => f (by rw [← m,← e,Equiv.apply_symm_apply])
      have g := o _ (roots h.1 hu _ w) n
      rw [Equiv.apply_symm_apply] at g
      exact .inr ⟨f,fun e => n (g ▸ e),g ▸ w⟩
    · rintro (⟨e,-⟩ | ⟨-,n,w⟩)
      · exact (f e).elim
      rwa [show τ.symm z = z from by rw [Equiv.symm_apply_eq,o z (roots h.1 hu z w) n]]
  rw [e]
  constructor
  · intro w
    have b : (equi M).act τ ((equi M).act τ.symm s) = s := (equi M).symm τ s
    rw [← b,(equi M).eval a] at w
    refine ⟨_,w,fun z => ?_⟩
    rw [← key w z]
    change z ∈ s ↔ τ.symm.symm (τ.symm z) ∈ s
    simp
  · rintro ⟨u,w,l⟩
    have : s = (equi M).act τ u := by
      ext z; rw [l z,← key w z]; rfl
    rw [this]; exact ((equi M).eval a).mpr w

lemma eval_K {s : Set Addr} (L : M.Laws out) (h : MGood (K x A B p q)) :
    (sm M).eval (K x A B p q) s ↔ ∃ u v, (sm M).eval p u ∧ (sm M).eval q v ∧ s = u ∪ v := by
  have a := h.ofK
  have fresh {t : MPT} {w : Set Addr} (g : t.WF) (e : (sm M).eval t w)
      (d : ∀ z, t.concl z ≠ none → (MPT.mix p q).concl z ≠ none) :
      x ∉ w ∧ 0::x ∉ w ∧ 1::x ∉ w := by
    have i := a.apart
    exact ⟨fun m => (i x (d _ (roots g e _ m))).ne rfl,
      fun m => (i _ (d _ (roots g e _ m))).1 (List.suffix_cons _ _),
      fun m => (i _ (d _ (roots g e _ m))).1 (List.suffix_cons _ _)⟩
  have key {u v : Set Addr} (hu : (sm M).eval p u) (hv : (sm M).eval q v) :
      andS x u v False = u ∪ v := by
    have hu' := fresh a.wk.mix.1.1 hu fun z m => mix_ne_none_left m
    have hv' := fresh a.wk.mix.2.1 hv fun z m => mix_ne_none_right m
    ext z
    by_cases e : z = x
    · subst e; simp [andS,hu'.1,hv'.1]
    rw [mem_andS e]
    constructor
    · exact fun m => m.1
    · rintro (m | m)
      · exact ⟨.inl m,fun e => hu'.2.1 (e ▸ m),fun e => hu'.2.2 (e ▸ m)⟩
      · exact ⟨.inr m,fun e => hv'.2.1 (e ▸ m),fun e => hv'.2.2 (e ▸ m)⟩
  unfold K
  rw [eval_and]
  constructor
  · rintro ⟨u,v,hu,hv,o,c,rfl⟩
    rw [eval_wk] at hu hv
    have o₀ := (fresh a.wk.mix.1.1 hu fun z m => mix_ne_none_left m).2.1
    have o₁ := (fresh a.wk.mix.2.1 hv fun z m => mix_ne_none_right m).2.2
    simp only [o₀,o₁] at c
    have : o = False := by simpa using (L.kk o).mp c
    subst this
    exact ⟨u,v,hu,hv,key hu hv⟩
  · rintro ⟨u,v,hu,hv,rfl⟩
    have o₀ := (fresh a.wk.mix.1.1 hu fun z m => mix_ne_none_left m).2.1
    have o₁ := (fresh a.wk.mix.2.1 hv fun z m => mix_ne_none_right m).2.2
    refine ⟨u,v,eval_wk.mpr hu,eval_wk.mpr hv,False,?_,(key hu hv).symm⟩
    simp only [o₀,o₁]; exact (L.kk _).mpr id

lemma child_absent (h : MGood (.un r x p)) {d : ℕ} (m : d::x ∉ Inputs r x)
    (e : (sm M).eval p u) : d::x ∉ u := fun k => by
  rcases un_roots h (roots h.un.1 e _ k) with i | i
  · exact m i
  · exact i.2.2.1 (List.suffix_cons _ _)

lemma self_absent (h : MGood (.un r x p)) (e : (sm M).eval p u) : x ∉ u := absent h.un.1 h.1.2.2 e

lemma unS_id (h : MGood (.un r x p)) (e : (sm M).eval p u) (a : i₀ r::x ∉ u) (b : i₁ r::x ∉ u) :
    unS r x u False = u := by
  ext z
  by_cases f : z = x
  · subst f; simp [unS,self_absent h e]
  rw [mem_unS f]
  exact ⟨fun m => m.1,fun m => ⟨m,fun e => a (e ▸ m),fun e => b (e ▸ m)⟩⟩

lemma sem_o3 (h : MGood (.un r x p)) (a : ∀ {u}, (sm M).eval p u → i₀ r::x ∉ u ∧ i₁ r::x ∉ u)
    (L : ∀ o, M.on r False False o ↔ ¬ o) : (sm M).eval (.un r x p) s ↔ (sm M).eval p s := by
  rw [eval_un]
  constructor
  · rintro ⟨u,e,o,c,rfl⟩
    simp only [a e] at c
    have : o = False := by simpa using (L o).mp c
    subst this
    rwa [unS_id h e (a e).1 (a e).2]
  · intro e
    refine ⟨s,e,False,?_,(unS_id h e (a e).1 (a e).2).symm⟩
    simp only [a e]; exact (L _).mpr id

lemma sem_o2 {c d : ℕ} (b : Copies d c) (h : MGood (.un .ctr x (.wk (d::x) A p)))
    (L : ∀ a o, M.on .ctr (if d = 2 then False else a) (if d = 2 then a else False) o ↔ (o ↔ a)) :
    (sm M).eval (.un .ctr x (.wk (d::x) A p)) s ↔ (sm M).eval (p.readdress (dropCopy x c)) s := by
  have so := (only_copy b h).1
  have hx : p.concl x = none := by
    have := h.1.2.2
    simpa [MPT.concl,addRoot,(cons_ne_self d x).symm] using this
  rw [eval_drop h.un.wk so hx,eval_un]
  refine exists_congr fun u => ?_
  rw [eval_wk]
  refine and_congr_right fun e => ?_
  have no : d::x ∉ u := absent h.un.wk.1 h.un.1.2 e
  have self := absent h.un.wk.1 hx e
  constructor
  · rintro ⟨o,k,rfl⟩ z
    have o' : o ↔ c::x ∈ u := by
      rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have := (L (3::x ∈ u) o); simp only [i₀,i₁,no,ite_true] at k this; exact this.mp k
      · have := (L (2::x ∈ u) o); simp [i₀,i₁,no] at k this; exact this.mp k
    by_cases f : z = x
    · subst f; simp [mem_unS_self,o']
    rw [mem_unS f]
    rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [i₀,i₁,f] <;> grind
  · intro k
    refine ⟨c::x ∈ u,?_,?_⟩
    · rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have := (L (3::x ∈ u) (3::x ∈ u)); simp [i₀,i₁,no] at this ⊢; exact this
      · have := (L (2::x ∈ u) (2::x ∈ u)); simp [i₀,i₁,no] at this ⊢; exact this
    · ext z
      rw [k z]
      by_cases f : z = x
      · subst f; simp [mem_unS_self]
      rw [mem_unS f]
      rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [i₀,i₁,f] <;> grind

lemma eval_marks2 {a b : Addr} : (sm M).eval (.mark a (.mark b p)) u ↔
    (sm M).eval p u ∧ a ∉ u ∧ b ∉ u := by
  rw [eval_mark,eval_mark]; tauto

/-- A mark on the principal root of a unary rule. -/
lemma sem_m2un (t : MPT) (k : ∀ u, (sm M).eval t u ↔ (sm M).eval p u ∧ i₀ r::x ∉ u ∧ i₁ r::x ∉ u)
    (L : ∀ u, (sm M).eval p u → M.on r (i₀ r::x ∈ u) (i₁ r::x ∈ u) False →
      i₀ r::x ∉ u ∧ i₁ r::x ∉ u) (L' : ∀ o, M.on r False False o → ¬ o) :
    (sm M).eval (.mark x (.un r x p)) s ↔ (sm M).eval (.un r x t) s := by
  rw [eval_mark,eval_un,eval_un]
  constructor
  · rintro ⟨⟨u,e,o,c,rfl⟩,n⟩
    rw [mem_unS_self] at n
    have : o = False := by simpa using n
    subst this
    exact ⟨u,(k u).mpr ⟨e,L u e c⟩,False,c,rfl⟩
  · rintro ⟨u,e,o,c,rfl⟩
    obtain ⟨e,a,b⟩ := (k u).mp e
    refine ⟨⟨u,e,o,c,rfl⟩,?_⟩
    rw [mem_unS_self]
    simp only [a,b] at c
    exact L' o c

lemma sem_m2side (h : MGood (.mark y (.un r x p))) (n : y ≠ x) :
    (sm M).eval (.mark y (.un r x p)) s ↔ (sm M).eval (.un r x (.mark y p)) s := by
  have c (d : ℕ) : y ≠ d::x := fun e => h.1.2 (e ▸ h.mark.child_none h.mark.un_seq d)
  rw [eval_mark,eval_un,eval_un]
  constructor
  · rintro ⟨⟨u,e,o,k,rfl⟩,m⟩
    rw [mem_unS n] at m
    exact ⟨u,eval_mark.mpr ⟨e,fun i => m ⟨i,c _,c _⟩⟩,o,k,rfl⟩
  · rintro ⟨u,e,o,k,rfl⟩
    rw [eval_mark] at e
    exact ⟨⟨u,e.1,o,k,rfl⟩,fun m => e.2 ((mem_unS n).mp m).1⟩

lemma rot_uu (i : Indep x y) :
    (sm M).eval (.un r x (.un r' y p)) s ↔ (sm M).eval (.un r' y (.un r x p)) s := by
  suffices ∀ {r r' : URule} {x y : Addr}, Indep x y → (sm M).eval (.un r x (.un r' y p)) s →
      (sm M).eval (.un r' y (.un r x p)) s from ⟨this i,this i.symm⟩
  intro r r' x y i
  rintro ⟨_,⟨u,e,o,k,rfl⟩,o',k',rfl⟩
  refine ⟨_,⟨u,e,o',?_,rfl⟩,o,?_,unS_comm i⟩
  · simpa only [mem_unS_child i] using k'
  · simpa only [mem_unS_child i.symm] using k

lemma rot_andL (i : Indep x y) (h : MGood (.and x (.un r y p) q)) :
    (sm M).eval (.and x (.un r y p) q) s ↔ (sm M).eval (.un r y (.and x p q)) s := by
  have ab {v} (hv : (sm M).eval q v) : y ∉ v ∧ ∀ d, d::y ∉ v := by
    have m := h.and.1.un_seq
    have k := (h.1.2.2.2.2.2.2 y).resolve_left m
    refine ⟨absent h.and.2.1 k hv,fun d j => ?_⟩
    have g := roots h.and.2.1 hv _ j
    have l : (MPT.and x (.un r y p) q).concl y ≠ none := by
      rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1)]
      exact or_ne_none_left m
    have l' := h.child_none l d
    rw [Weak.Marked.and_concl_of_ne (i.symm.cons_ne d) (i.symm.cons_ne_cons d 0)
      (i.symm.cons_ne_cons d 1)] at l'
    exact g (Option.or_eq_none_iff.mp l').2
  constructor
  · rintro ⟨_,v,⟨u,e,o,k,rfl⟩,f,o',k',rfl⟩
    refine ⟨_,⟨u,v,e,f,o',?_,rfl⟩,o,?_,andS_unL i (ab f).1 (ab f).2⟩
    · simpa only [mem_unS_child i] using k'
    · simpa only [mem_andS_child i.symm,(ab f).2,or_false] using k
  · rintro ⟨_,⟨u,v,e,f,o',k',rfl⟩,o,k,rfl⟩
    refine ⟨_,v,⟨u,e,o,?_,rfl⟩,f,o',?_,(andS_unL i (ab f).1 (ab f).2).symm⟩
    · simpa only [mem_andS_child i.symm,(ab f).2,or_false] using k
    · simpa only [mem_unS_child i] using k'

lemma rot_andR (i : Indep x y) (h : MGood (.and x q (.un r y p))) :
    (sm M).eval (.and x q (.un r y p)) s ↔ (sm M).eval (.un r y (.and x q p)) s := by
  have ab {v} (hv : (sm M).eval q v) : y ∉ v ∧ ∀ d, d::y ∉ v := by
    have m := h.and.2.un_seq
    have k := (h.1.2.2.2.2.2.2 y).resolve_right m
    refine ⟨absent h.and.1.1 k hv,fun d j => ?_⟩
    have g := roots h.and.1.1 hv _ j
    have l : (MPT.and x q (.un r y p)).concl y ≠ none := by
      rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1),k]
      simpa using m
    have l' := h.child_none l d
    rw [Weak.Marked.and_concl_of_ne (i.symm.cons_ne d) (i.symm.cons_ne_cons d 0)
      (i.symm.cons_ne_cons d 1)] at l'
    exact g (Option.or_eq_none_iff.mp l').1
  constructor
  · rintro ⟨u,_,f,⟨v,e,o,k,rfl⟩,o',k',rfl⟩
    refine ⟨_,⟨u,v,f,e,o',?_,rfl⟩,o,?_,andS_unR i (ab f).1 (ab f).2⟩
    · simpa only [mem_unS_child i] using k'
    · simpa only [mem_andS_child i.symm,(ab f).2,false_or] using k
  · rintro ⟨_,⟨u,v,f,e,o',k',rfl⟩,o,k,rfl⟩
    refine ⟨u,_,f,⟨v,e,o,?_,rfl⟩,o',?_,(andS_unR i (ab f).1 (ab f).2).symm⟩
    · simpa only [mem_andS_child i.symm,(ab f).2,false_or] using k
    · simpa only [mem_unS_child i] using k'

lemma rot_aa00 (i : Indep x y) (k : P.concl (0::x) ≠ none) (h : MGood (.and x (.and y P Q) T)) :
    (sm M).eval (.and x (.and y P Q) T) s ↔ (sm M).eval (.and y (.and x P T) Q) s := by
  obtain ⟨a,b,c⟩ := aaL_facts i h
  have q0 : Q.concl (0::x) = none := (h.and.1.1.2.2.2.2.2.2 _).resolve_left k
  have wP := h.and.1.and.1.1
  have wQ := h.and.1.and.2.1
  have wR := h.and.2.1
  have key {u v w : Set Addr} (hu : (sm M).eval P u) (hv : (sm M).eval Q v) (hw : (sm M).eval T w)
      (o o' : Prop) : andS x (andS y u v o) w o' = andS y (andS x u w o') v o := by
    have := absent wQ b.1 hv
    have := absent wQ b.2.2.1 hv
    have := absent wQ q0 hv
    have := absent wR c.2.1 hw
    have := absent wR c.2.2.2.1 hw
    have := absent wR c.2.2.2.2 hw
    have n := i.ne
    have d := fun k => i.ne_cons k
    have e := fun k => i.symm.ne_cons k
    ext z
    simp only [andS,Set.mem_setOf_eq,ne_eq]
    by_cases f : z = x
    · subst f; simp [n,d, *]
    by_cases g : z = y
    · subst g; simp [n.symm,e, *]
    simp only [f,g,ite_false]
    by_cases z0 : z = 0::x <;> by_cases z1 : z = 1::x <;> by_cases z2 : z = 0::y <;>
      by_cases z3 : z = 1::y <;> simp_all <;> tauto
  constructor
  · rintro ⟨_,w,⟨u,v,hu,hv,o,l,rfl⟩,hw,o',l',rfl⟩
    refine ⟨_,v,⟨u,w,hu,hw,o',?_,rfl⟩,hv,o,?_,key hu hv hw o o'⟩
    · simpa only [mem_andS_child i,absent wQ q0 hv,or_false] using l'
    · simpa only [mem_andS_child i.symm,absent wR c.2.2.2.1 hw,or_false] using l
  · rintro ⟨_,v,⟨u,w,hu,hw,o',l',rfl⟩,hv,o,l,rfl⟩
    refine ⟨_,w,⟨u,v,hu,hv,o,?_,rfl⟩,hw,o',?_,(key hu hv hw o o').symm⟩
    · simpa only [mem_andS_child i.symm,absent wR c.2.2.2.1 hw,or_false] using l
    · simpa only [mem_andS_child i,absent wQ q0 hv,or_false] using l'

lemma rot_aa01 (i : Indep x y) (k : Q.concl (0::x) ≠ none) (h : MGood (.and x (.and y P Q) T)) :
    (sm M).eval (.and x (.and y P Q) T) s ↔ (sm M).eval (.and y P (.and x Q T)) s := by
  obtain ⟨a,b,c⟩ := aaL_facts i h
  have p0 : P.concl (0::x) = none := (h.and.1.1.2.2.2.2.2.2 _).resolve_right k
  have wP := h.and.1.and.1.1
  have wQ := h.and.1.and.2.1
  have wR := h.and.2.1
  have key {u v w : Set Addr} (hu : (sm M).eval P u) (hv : (sm M).eval Q v) (hw : (sm M).eval T w)
      (o o' : Prop) : andS x (andS y u v o) w o' = andS y u (andS x v w o') o := by
    have := absent wP a.1 hu
    have := absent wP a.2.2.1 hu
    have := absent wP p0 hu
    have := absent wR c.2.1 hw
    have := absent wR c.2.2.2.1 hw
    have := absent wR c.2.2.2.2 hw
    have n := i.ne
    have d := fun k => i.ne_cons k
    have e := fun k => i.symm.ne_cons k
    ext z
    simp only [andS,Set.mem_setOf_eq,ne_eq]
    by_cases f : z = x
    · subst f; simp [n,d, *]
    by_cases g : z = y
    · subst g; simp [n.symm,e, *]
    simp only [f,g,ite_false]
    by_cases z0 : z = 0::x <;> by_cases z1 : z = 1::x <;> by_cases z2 : z = 0::y <;>
      by_cases z3 : z = 1::y <;> simp_all <;> tauto
  constructor
  · rintro ⟨_,w,⟨u,v,hu,hv,o,l,rfl⟩,hw,o',l',rfl⟩
    refine ⟨u,_,hu,⟨v,w,hv,hw,o',?_,rfl⟩,o,?_,key hu hv hw o o'⟩
    · simpa only [mem_andS_child i,absent wP p0 hu,false_or] using l'
    · simpa only [mem_andS_child i.symm,absent wR c.2.2.2.2 hw,or_false] using l
  · rintro ⟨u,_,hu,⟨v,w,hv,hw,o',l',rfl⟩,o,l,rfl⟩
    refine ⟨_,w,⟨u,v,hu,hv,o,?_,rfl⟩,hw,o',?_,(key hu hv hw o o').symm⟩
    · simpa only [mem_andS_child i.symm,absent wR c.2.2.2.2 hw,or_false] using l
    · simpa only [mem_andS_child i,absent wP p0 hu,false_or] using l'

lemma rot_aa10 (i : Indep x y) (k : P.concl (1::x) ≠ none) (h : MGood (.and x T (.and y P Q))) :
    (sm M).eval (.and x T (.and y P Q)) s ↔ (sm M).eval (.and y (.and x T P) Q) s := by
  obtain ⟨a,b,c⟩ := aaR_facts i h
  have q0 : Q.concl (1::x) = none := (h.and.2.1.2.2.2.2.2.2 _).resolve_left k
  have wP := h.and.2.and.1.1
  have wQ := h.and.2.and.2.1
  have wR := h.and.1.1
  have key {u v w : Set Addr} (hu : (sm M).eval P u) (hv : (sm M).eval Q v) (hw : (sm M).eval T w)
      (o o' : Prop) : andS x w (andS y u v o) o' = andS y (andS x w u o') v o := by
    have := absent wQ b.1 hv
    have := absent wQ b.2.2.1 hv
    have := absent wQ q0 hv
    have := absent wR c.2.1 hw
    have := absent wR c.2.2.2.1 hw
    have := absent wR c.2.2.2.2 hw
    have n := i.ne
    have d := fun k => i.ne_cons k
    have e := fun k => i.symm.ne_cons k
    ext z
    simp only [andS,Set.mem_setOf_eq,ne_eq]
    by_cases f : z = x
    · subst f; simp [n,d, *]
    by_cases g : z = y
    · subst g; simp [n.symm,e, *]
    simp only [f,g,ite_false]
    by_cases z0 : z = 0::x <;> by_cases z1 : z = 1::x <;> by_cases z2 : z = 0::y <;>
      by_cases z3 : z = 1::y <;> simp_all <;> tauto
  constructor
  · rintro ⟨w,_,hw,⟨u,v,hu,hv,o,l,rfl⟩,o',l',rfl⟩
    refine ⟨_,v,⟨w,u,hw,hu,o',?_,rfl⟩,hv,o,?_,key hu hv hw o o'⟩
    · simpa only [mem_andS_child i,absent wQ q0 hv,or_false] using l'
    · simpa only [mem_andS_child i.symm,absent wR c.2.2.2.1 hw,false_or] using l
  · rintro ⟨_,v,⟨w,u,hw,hu,o',l',rfl⟩,hv,o,l,rfl⟩
    refine ⟨w,_,hw,⟨u,v,hu,hv,o,?_,rfl⟩,o',?_,(key hu hv hw o o').symm⟩
    · simpa only [mem_andS_child i.symm,absent wR c.2.2.2.1 hw,false_or] using l
    · simpa only [mem_andS_child i,absent wQ q0 hv,or_false] using l'

lemma rot_aa11 (i : Indep x y) (k : Q.concl (1::x) ≠ none) (h : MGood (.and x T (.and y P Q))) :
    (sm M).eval (.and x T (.and y P Q)) s ↔ (sm M).eval (.and y P (.and x T Q)) s := by
  obtain ⟨a,b,c⟩ := aaR_facts i h
  have p0 : P.concl (1::x) = none := (h.and.2.1.2.2.2.2.2.2 _).resolve_right k
  have wP := h.and.2.and.1.1
  have wQ := h.and.2.and.2.1
  have wR := h.and.1.1
  have key {u v w : Set Addr} (hu : (sm M).eval P u) (hv : (sm M).eval Q v) (hw : (sm M).eval T w)
      (o o' : Prop) : andS x w (andS y u v o) o' = andS y u (andS x w v o') o := by
    have := absent wP a.1 hu
    have := absent wP a.2.2.1 hu
    have := absent wP p0 hu
    have := absent wR c.2.1 hw
    have := absent wR c.2.2.2.1 hw
    have := absent wR c.2.2.2.2 hw
    have n := i.ne
    have d := fun k => i.ne_cons k
    have e := fun k => i.symm.ne_cons k
    ext z
    simp only [andS,Set.mem_setOf_eq,ne_eq]
    by_cases f : z = x
    · subst f; simp [n,d, *]
    by_cases g : z = y
    · subst g; simp [n.symm,e, *]
    simp only [f,g,ite_false]
    by_cases z0 : z = 0::x <;> by_cases z1 : z = 1::x <;> by_cases z2 : z = 0::y <;>
      by_cases z3 : z = 1::y <;> simp_all <;> tauto
  constructor
  · rintro ⟨w,_,hw,⟨u,v,hu,hv,o,l,rfl⟩,o',l',rfl⟩
    refine ⟨u,_,hu,⟨w,v,hw,hv,o',?_,rfl⟩,o,?_,key hu hv hw o o'⟩
    · simpa only [mem_andS_child i,absent wP p0 hu,false_or] using l'
    · simpa only [mem_andS_child i.symm,absent wR c.2.2.2.2 hw,false_or] using l
  · rintro ⟨u,_,hu,⟨w,v,hw,hv,o',l',rfl⟩,o,l,rfl⟩
    refine ⟨w,_,hw,⟨u,v,hu,hv,o,?_,rfl⟩,o',?_,(key hu hv hw o o').symm⟩
    · simpa only [mem_andS_child i.symm,absent wR c.2.2.2.2 hw,false_or] using l
    · simpa only [mem_andS_child i,absent wP p0 hu,false_or] using l'

lemma rot_comm (L : M.Laws out) (h : MGood (.un .ctr x p)) :
    (sm M).eval (.un .ctr x p) s ↔ (sm M).eval (.un .ctr x (p.readdress (commMap x))) s := by
  obtain ⟨d,a,b,c⟩ := comm_spec h
  have key {u : Set Addr} (hu : (sm M).eval p u) (o : Prop) :
      unS .ctr x ((equi M).act (commMap x) u : Set Addr) o = unS .ctr x u o := by
    ext z
    by_cases f : z = x
    · subst f; simp [mem_unS_self]
    rw [mem_unS f,mem_unS f]
    have g : z ≠ 2::x → z ≠ 3::x → ((commMap x).symm z ∈ u ↔ z ∈ u) := by
      intro n₂ n₃
      constructor
      · intro w
        rcases ctr_roots h (roots h.un.1 hu _ w) with e | e | e
        · exact (n₃ (by rw [← a,← e,Equiv.apply_symm_apply])).elim
        · exact (n₂ (by rw [← b,← e,Equiv.apply_symm_apply])).elim
        · have := c _ e
          rw [Equiv.apply_symm_apply] at this
          exact this ▸ w
      · intro w
        rcases ctr_roots h (roots h.un.1 hu _ w) with e | e | e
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
    refine ⟨_,((equi M).eval d).mpr e,o,?_,(key e o).symm⟩
    change M.on .ctr ((commMap x).symm (2::x) ∈ u) ((commMap x).symm (3::x) ∈ u) o
    rw [two,three]; exact L.comm _ _ _ k
  · rintro ⟨w,e,o,k,rfl⟩
    have back : (equi M).act (commMap x) ((equi M).act (commMap x).symm w) = w := (equi M).symm _ _
    rw [← back] at e k ⊢
    rw [(equi M).eval d] at e
    generalize (equi M).act (commMap x).symm w = u at e k ⊢
    refine ⟨u,e,o,?_,key e o⟩
    change M.on .ctr ((commMap x).symm (2::x) ∈ u) ((commMap x).symm (3::x) ∈ u) o at k
    rw [two,three] at k; exact L.comm _ _ _ k

lemma rot_assoc (L : M.Laws out) (h : MGood (.un .ctr x (.un .ctr (2::x) p))) :
    (sm M).eval (.un .ctr x (.un .ctr (2::x) p)) s ↔
      (sm M).eval (.un .ctr x (.un .ctr (3::x) (p.readdress (assocMap x)))) s := by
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
  have root {u : Set Addr} {z : Addr} (hu : (sm M).eval p u) (w : z ∈ u) :
      z = 2::2::x ∨ z = 3::2::x ∨ z = 3::x ∨ Indep x z := by
    rcases ctr_roots h.un (roots h.un.un.1 hu _ w) with i | i | i
    · exact .inl i
    · exact .inr (.inl i)
    have m : (MPT.un .ctr (2::x) p).concl z ≠ none := by
      simp only [MPT.concl]
      rw [unOp_of_ne _ _ i.ne.symm (i.symm.not_mem_inputs _)]
      exact roots h.un.un.1 hu _ w
    rcases ctr_roots h m with j | j | j
    · exact (i.ne j.symm).elim
    · exact .inr (.inr (.inl j))
    · exact .inr (.inr (.inr j))
  have key {u : Set Addr} (hu : (sm M).eval p u) (m k o : Prop) :
      unS .ctr x (unS .ctr (2::x) u m) o =
        unS .ctr x (unS .ctr (3::x) ((equi M).act (assocMap x) u : Set Addr) k) o := by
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
    refine ⟨_,⟨_,((equi M).eval d).mpr g,k,?_,rfl⟩,o,?_,key g m k o⟩
    · change M.on .ctr ((assocMap x).symm (2::3::x) ∈ u) ((assocMap x).symm (3::3::x) ∈ u) k
      rw [s₂,s₃]; exact f
    · change M.on .ctr (2::x ∈ unS .ctr (3::x) _ k) (3::x ∈ unS .ctr (3::x) _ k) o
      rw [k₂,k₃]
      change M.on .ctr ((assocMap x).symm (2::x) ∈ u) k o
      rw [s₁]; exact f'
  · rintro ⟨_,⟨w,g,k,j,rfl⟩,o,j',rfl⟩
    have back : (equi M).act (assocMap x) ((equi M).act (assocMap x).symm w) = w := (equi M).symm _ _
    rw [← back] at g j j' ⊢
    rw [(equi M).eval d] at g
    generalize (equi M).act (assocMap x).symm w = u at g j j' ⊢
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

/-! ## Mix -/

lemma mix_child (h : MGood (.mix (.un r y p) q)) (e : (sm M).eval q v) : y ∉ v ∧ ∀ d, d::y ∉ v := by
  have m := h.mix.1.un_seq
  refine ⟨absent h.mix.2.1 ((h.1.2.2 y).resolve_left m) e,fun d j => ?_⟩
  exact mix_ne_none_right (t₁ := .un r y p) (roots h.mix.2.1 e _ j) (h.child_none (mix_ne_none_left m) d)

lemma union_un (a : y ∉ v) (b : ∀ d, d::y ∉ v) {o : Prop} :
    unS r y u o ∪ v = unS r y (u ∪ v) o := by
  ext z
  by_cases f : z = y
  · subst f; rw [Set.mem_union,mem_unS_self,mem_unS_self]; simp [a]
  rw [Set.mem_union,mem_unS f,mem_unS f,Set.mem_union]
  have : z ∈ v → z ≠ i₀ r::y ∧ z ≠ i₁ r::y := fun m => ⟨fun e => b _ (e ▸ m),fun e => b _ (e ▸ m)⟩
  tauto

lemma rot_mixL (h : MGood (.mix (.un r y p) q)) :
    (sm M).eval (.mix (.un r y p) q) s ↔ (sm M).eval (.un r y (.mix p q)) s := by
  constructor
  · rintro ⟨_,v,⟨u,e,o,k,rfl⟩,f,rfl⟩
    have ab := mix_child h f
    refine ⟨_,⟨u,v,e,f,rfl⟩,o,?_,union_un ab.1 ab.2⟩
    simpa only [Set.mem_union,ab.2,or_false] using k
  · rintro ⟨_,⟨u,v,e,f,rfl⟩,o,k,rfl⟩
    have ab := mix_child h f
    refine ⟨_,v,⟨u,e,o,?_,rfl⟩,f,(union_un ab.1 ab.2).symm⟩
    simpa only [Set.mem_union,ab.2,or_false] using k

lemma mix_comm : (sm M).eval (.mix p q) s ↔ (sm M).eval (.mix q p) s := by
  constructor <;> · rintro ⟨u,v,e,f,rfl⟩; exact ⟨v,u,f,e,Set.union_comm _ _⟩

lemma eval_ctx {p q : MPT} (e : ∀ s, (sm M).eval p s ↔ (sm M).eval q s) (C : Context) :
    (sm M).eval (C.plug p) s ↔ (sm M).eval (C.plug q) s := by
  rw [Sem.ctx (sm M) C (funext fun s => propext (e s))]

lemma union_andL (a : x ∉ w) (b : 0::x ∉ w) (c : 1::x ∉ w) {o : Prop} :
    andS x u v o ∪ w = andS x (u ∪ w) v o := by
  ext z
  by_cases f : z = x
  · subst f; rw [Set.mem_union,mem_andS_self,mem_andS_self]; simp [a]
  rw [Set.mem_union,mem_andS f,mem_andS f,Set.mem_union]
  have : z ∈ w → z ≠ 0::x ∧ z ≠ 1::x := fun m => ⟨fun e => b (e ▸ m),fun e => c (e ▸ m)⟩
  tauto

lemma mix_and (h : MGood (.mix (.and x p q) t)) (e : (sm M).eval t w) :
    x ∉ w ∧ ∀ d, d::x ∉ w := by
  have m := h.mix.1.and_self
  refine ⟨absent h.mix.2.1 ((h.1.2.2 x).resolve_left m) e,fun d j => ?_⟩
  exact mix_ne_none_right (t₁ := .and x p q) (roots h.mix.2.1 e _ j) (h.child_none (mix_ne_none_left m) d)

lemma rot_ma00 (h : MGood (.mix (.and x p q) t)) :
    (sm M).eval (.mix (.and x p q) t) s ↔ (sm M).eval (.and x (.mix p t) q) s := by
  constructor
  · rintro ⟨_,w,⟨u,v,e,f,o,k,rfl⟩,g,rfl⟩
    have ab := mix_and h g
    refine ⟨_,v,⟨u,w,e,g,rfl⟩,f,o,?_,union_andL ab.1 (ab.2 0) (ab.2 1)⟩
    simpa only [Set.mem_union,ab.2,or_false] using k
  · rintro ⟨_,v,⟨u,w,e,g,rfl⟩,f,o,k,rfl⟩
    have ab := mix_and h g
    refine ⟨_,w,⟨u,v,e,f,o,?_,rfl⟩,g,(union_andL ab.1 (ab.2 0) (ab.2 1)).symm⟩
    simpa only [Set.mem_union,ab.2,or_false] using k

lemma andS_swap {o : Prop} : andS x u v o = andS x v u o := by
  ext z; simp only [andS,Set.mem_setOf_eq,or_comm]

lemma rot_ma01 (h : MGood (.mix (.and x p q) t)) :
    (sm M).eval (.mix (.and x p q) t) s ↔ (sm M).eval (.and x p (.mix q t)) s := by
  constructor
  · rintro ⟨_,w,⟨u,v,e,f,o,k,rfl⟩,g,rfl⟩
    have ab := mix_and h g
    refine ⟨u,_,e,⟨v,w,f,g,rfl⟩,o,?_,?_⟩
    · simpa only [Set.mem_union,ab.2,or_false] using k
    · rw [andS_swap,union_andL ab.1 (ab.2 0) (ab.2 1),andS_swap]
  · rintro ⟨u,_,e,⟨v,w,f,g,rfl⟩,o,k,rfl⟩
    have ab := mix_and h g
    refine ⟨_,w,⟨u,v,e,f,o,?_,rfl⟩,g,?_⟩
    · simpa only [Set.mem_union,ab.2,or_false] using k
    · change andS x u (v ∪ w) o = andS x u v o ∪ w
      rw [andS_swap,← union_andL ab.1 (ab.2 0) (ab.2 1),andS_swap]

theorem rot (L : M.Laws out) (e : Rotation p q) (h : MGood p) :
    (sm M).eval p = (sm M).eval q := by
  funext s
  apply propext
  cases e with
  | uu i _ => exact rot_uu i
  | mixL _ => exact rot_mixL h
  | @mixR r y P Q _ =>
    have g := (Rotation.mixComm h).good
    exact mix_comm.trans ((rot_mixL g).trans (eval_ctx (fun _ => mix_comm) (.un r y .hole)))
  | ma00 _ => exact rot_ma00 h
  | ma01 _ => exact rot_ma01 h
  | @ma10 y P Q R _ =>
    have g := (Rotation.mixComm h).good
    exact mix_comm.trans ((rot_ma00 g).trans (eval_ctx (fun _ => mix_comm) (.andL y .hole Q)))
  | @ma11 y P Q R _ =>
    have g := (Rotation.mixComm h).good
    exact mix_comm.trans ((rot_ma01 g).trans (eval_ctx (fun _ => mix_comm) (.andR y P .hole)))
  | mixComm _ => exact mix_comm
  | mixAssoc _ =>
    constructor
    · rintro ⟨_,w,⟨u,v,e,f,rfl⟩,g,rfl⟩; exact ⟨u,_,e,⟨v,w,f,g,rfl⟩,Set.union_assoc _ _ _⟩
    · rintro ⟨u,_,e,⟨v,w,f,g,rfl⟩,rfl⟩
      exact ⟨_,w,⟨u,v,e,f,rfl⟩,g,(Set.union_assoc _ _ _).symm⟩
  | andL i _ => exact rot_andL i h
  | andR i _ => exact rot_andR i h
  | aa00 i k _ => exact rot_aa00 i k h
  | aa01 i k _ => exact rot_aa01 i k h
  | aa10 i k _ => exact rot_aa10 i k h
  | aa11 i k _ => exact rot_aa11 i k h
  | ctrComm _ => exact rot_comm L h
  | ctrAssoc _ => exact rot_assoc L h

lemma sem_mark_right (L : ∀ b o, M.con False b o → ¬ b)
    (k : ∀ u, (sm M).eval p u → 0::x ∉ u) :
    (sm M).eval (.and x p q) s ↔ (sm M).eval (.and x p (.mark (1::x) q)) s := by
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
    (k : ∀ v, (sm M).eval q v → 1::x ∉ v) :
    (sm M).eval (.and x p q) s ↔ (sm M).eval (.and x (.mark (0::x) p) q) s := by
  rw [eval_and,eval_and]
  refine exists_congr fun u => exists_congr fun v => ?_
  rw [eval_mark]
  constructor
  · rintro ⟨a,b,o,c,e⟩
    refine ⟨⟨a,?_⟩,b,o,c,e⟩
    simp only [k v b] at c
    exact L _ _ c
  · rintro ⟨a,b,c⟩; exact ⟨a.1,b,c⟩

theorem rule (L : M.Laws out) {n : Nm} (o : ¬ out n) (e : R n p q) (h : MGood p) (_ : MGood q)
    (real : Real n) : (sm M).eval p = (sm M).eval q := by
  funext s
  apply propext
  cases e with
  | exchange => exact (real.1 rfl).elim
  | swap => exact (real.2.1 rfl).elim
  | drop => exact (real.2.2 rfl).elim
  | wmixL | wmixR => simp only [eval_wk,eval_mix]
  | @m2mixL y p q a =>
    have b := (h.mark.1.2.2 y).resolve_left a
    simp only [eval_mark,eval_mix]
    constructor
    · rintro ⟨⟨u,v,e,f,rfl⟩,k⟩; exact ⟨u,v,⟨e,fun m => k (.inl m)⟩,f,rfl⟩
    · rintro ⟨u,v,⟨e,k⟩,f,rfl⟩
      exact ⟨⟨u,v,e,f,rfl⟩,fun m => m.elim k (absent h.mark.mix.2.1 b f)⟩
  | @m2mixR y p q a =>
    have b := (h.mark.1.2.2 y).resolve_right a
    simp only [eval_mark,eval_mix]
    constructor
    · rintro ⟨⟨u,v,e,f,rfl⟩,k⟩; exact ⟨u,v,e,⟨f,fun m => k (.inr m)⟩,rfl⟩
    · rintro ⟨u,v,e,⟨f,k⟩,rfl⟩
      exact ⟨⟨u,v,e,f,rfl⟩,fun m => m.elim (absent h.mark.mix.1.1 b e) k⟩
  | absorb =>
    simp only [eval_mix,eval_wk,eval_dax L]
    constructor
    · rintro ⟨u,v,rfl,e,rfl⟩; simpa using e
    · exact fun e => ⟨∅,s,rfl,e,by simp⟩
  | o4 => rw [eval_K L h,eval_wk,eval_mix]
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
      (show (sm M).eval (.wk (0::x) A p) u from eval_wk.mpr a) k⟩
  | @o3d x A B p =>
    rw [sem_o3 h (fun {u} a => ?_) (L.o3d o A),eval_wk,eval_wk]
    rw [eval_wk] at a
    exact ⟨fun k => child_absent h (d:=0) (by simp [URule.digits])
      (show (sm M).eval (.wk (1::x) B p) u from eval_wk.mpr a) k,absent h.un.wk.1 h.un.1.2 a⟩
  | @m2un_or0 x B p =>
    have one {u} (e : (sm M).eval p u) : 1::x ∉ u := child_absent h.mark (by simp [URule.digits]) e
    refine sem_m2un _ (fun u => ?_) (fun u e c => ?_) (L.m2un_or0 o B False).2
    · rw [eval_mark]
      exact ⟨fun k => ⟨k.1,k.2,one k.1⟩,fun k => ⟨k.1,k.2.1⟩⟩
    · have n : i₁ (.or₀ B)::x ∉ u := one e
      simp only [n] at c
      exact ⟨(L.m2un_or0 o B _).1 c,n⟩
  | @m2un_or1 x B p =>
    have one {u} (e : (sm M).eval p u) : 0::x ∉ u := child_absent h.mark (by simp [URule.digits]) e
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

theorem invariant (L : M.Laws out) (G : Formula → Prop) : Invariant (sm M).eval G out where
  ctx C _ e _ := Sem.ctx _ C e
  rule k o e h g _ _ _ := rule L o e h g k
  rot e h _ _ _ := rot L e h

/-- A choice whose states tell two equal proofs apart. -/
theorem needed (L : M.Laws out) {n : ℕ} {a b : Weak.WPT}
    (e : PWS.LKStar.Syn.Need.Check.same n a b = true)
    (ne : (sm M).eval (embed a) ≠ (sm M).eval (embed b)) (𝓝 : List Schema) (sub : 𝓝 ⊆ linear)
    (no : ∀ n, out n → sch n ∉ 𝓝) : ¬ Presents 𝓝 := by
  obtain ⟨ha,hb,i⟩ := PWS.LKStar.Syn.Need.Check.same_spec e
  exact needed_of (invariant L fun _ => True) ⟨fun _ => ⟨trivial,trivial⟩,fun _ => ⟨trivial,trivial⟩⟩
    ha hb (fun _ _ _ => trivial) i ne 𝓝 sub no

theorem c3_single {k : Nm} (L : M.Laws (· = k)) {n : ℕ} {a b : Weak.WPT}
    (e : PWS.LKStar.Syn.Need.Check.same n a b = true)
    (ne : (sm M).eval (embed a) ≠ (sm M).eval (embed b)) : Qc3 (sch k) := by
  obtain ⟨ha,hb,i⟩ := PWS.LKStar.Syn.Need.Check.same_spec e
  exact c3_of (invariant L fun _ => True) ⟨fun _ => ⟨trivial,trivial⟩,fun _ => ⟨trivial,trivial⟩⟩
    ha hb (fun _ _ _ => trivial) i ne

/-- Without Mix the states are the old ones. -/
lemma old (h : mMixes p = 0) : (sm M).eval p = M.sem.eval p := by
  funext s
  induction p generalizing s with
  | mix => simp [mMixes] at h
  | ax | star => rfl
  | wk _ _ _ i | un _ _ _ i | mark _ _ i =>
    refine propext (exists_congr fun u => ?_)
    rw [show Sem.eval (sm M) _ u = _ from i h u]; rfl
  | and _ _ _ i j =>
    have k := Nat.add_eq_zero_iff.mp h
    refine propext (exists_congr fun u => exists_congr fun v => ?_)
    rw [show Sem.eval (sm M) _ u = _ from i k.1 u,show Sem.eval (sm M) _ v = _ from j k.2 v]; rfl

end PWS.LKStar.G12.Need.Act
