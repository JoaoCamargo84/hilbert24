import ProofsWithoutSyntax.LKStarG11Act

/-! # Which choices the schemes and the rotations preserve -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.Act

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole liftCopy liftCopy_eq)

variable {M : Act} {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}
  {G : Formula → Prop} {out : Nm → Prop} {u v s : Set Addr} {n : ℕ}

lemma child_absent (h : MGood (.un r x p)) {d : ℕ} (m : d::x ∉ Inputs r x)
    (e : M.sem.eval p u) : d::x ∉ u := fun k => by
  rcases un_roots h (M.roots h.un.1 e _ k) with i | i
  · exact m i
  · exact i.2.2.1 (List.suffix_cons _ _)

lemma self_absent (h : MGood (.un r x p)) (e : M.sem.eval p u) : x ∉ u := absent h.un.1 h.1.2.2 e

lemma unS_id (h : MGood (.un r x p)) (e : M.sem.eval p u) (a : i₀ r::x ∉ u) (b : i₁ r::x ∉ u) :
    unS r x u False = u := by
  ext z
  by_cases f : z = x
  · subst f; simp [unS,self_absent h e]
  rw [mem_unS f]
  exact ⟨fun m => m.1,fun m => ⟨m,fun e => a (e ▸ m),fun e => b (e ▸ m)⟩⟩

lemma sem_o3 (h : MGood (.un r x p)) (a : ∀ {u}, M.sem.eval p u → i₀ r::x ∉ u ∧ i₁ r::x ∉ u)
    (L : ∀ o, M.on r False False o ↔ ¬ o) : M.sem.eval (.un r x p) s ↔ M.sem.eval p s := by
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
    M.sem.eval (.un .ctr x (.wk (d::x) A p)) s ↔ M.sem.eval (p.readdress (dropCopy x c)) s := by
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

lemma eval_marks2 {a b : Addr} : M.sem.eval (.mark a (.mark b p)) u ↔
    M.sem.eval p u ∧ a ∉ u ∧ b ∉ u := by
  rw [eval_mark,eval_mark]; tauto

/-- A mark on the principal root of a unary rule. -/
lemma sem_m2un (t : MPT) (k : ∀ u, M.sem.eval t u ↔ M.sem.eval p u ∧ i₀ r::x ∉ u ∧ i₁ r::x ∉ u)
    (L : ∀ u, M.sem.eval p u → M.on r (i₀ r::x ∈ u) (i₁ r::x ∈ u) False →
      i₀ r::x ∉ u ∧ i₁ r::x ∉ u) (L' : ∀ o, M.on r False False o → ¬ o) :
    M.sem.eval (.mark x (.un r x p)) s ↔ M.sem.eval (.un r x t) s := by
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
    M.sem.eval (.mark y (.un r x p)) s ↔ M.sem.eval (.un r x (.mark y p)) s := by
  have c (d : ℕ) : y ≠ d::x := fun e => h.1.2 (e ▸ h.mark.child_none h.mark.un_seq d)
  rw [eval_mark,eval_un,eval_un]
  constructor
  · rintro ⟨⟨u,e,o,k,rfl⟩,m⟩
    rw [mem_unS n] at m
    exact ⟨u,eval_mark.mpr ⟨e,fun i => m ⟨i,c _,c _⟩⟩,o,k,rfl⟩
  · rintro ⟨u,e,o,k,rfl⟩
    rw [eval_mark] at e
    exact ⟨⟨u,e.1,o,k,rfl⟩,fun m => e.2 ((mem_unS n).mp m).1⟩

/-! ## Rotations -/

lemma unS_comm (i : Indep x y) {o o' : Prop} :
    unS r x (unS r' y u o) o' = unS r' y (unS r x u o') o := by
  have a := i.ne
  have b := fun d => i.cons_ne d
  have b' := fun d => i.ne_cons d
  have c := fun d e => i.cons_ne_cons d e
  ext z
  by_cases f : z = x
  · subst f; rw [mem_unS_self,mem_unS a,mem_unS_self]; simp [b']
  by_cases g : z = y
  · subst g; rw [mem_unS f,mem_unS_self,mem_unS_self]; simp [(b _).symm]
  rw [mem_unS f,mem_unS g,mem_unS g,mem_unS f]; tauto

lemma mem_unS_child (i : Indep x y) {d : ℕ} {o : Prop} : d::x ∈ unS r y u o ↔ d::x ∈ u := by
  rw [mem_unS (i.cons_ne d)]
  exact ⟨fun m => m.1,fun m => ⟨m,i.cons_ne_cons _ _,i.cons_ne_cons _ _⟩⟩

lemma mem_andS_child (i : Indep x y) {d : ℕ} {o : Prop} :
    d::x ∈ andS y u v o ↔ d::x ∈ u ∨ d::x ∈ v := by
  rw [mem_andS (i.cons_ne d)]
  exact ⟨fun m => m.1,fun m => ⟨m,i.cons_ne_cons _ _,i.cons_ne_cons _ _⟩⟩

lemma rot_uu (i : Indep x y) :
    M.sem.eval (.un r x (.un r' y p)) s ↔ M.sem.eval (.un r' y (.un r x p)) s := by
  suffices ∀ {r r' : URule} {x y : Addr}, Indep x y → M.sem.eval (.un r x (.un r' y p)) s →
      M.sem.eval (.un r' y (.un r x p)) s from ⟨this i,this i.symm⟩
  intro r r' x y i
  rintro ⟨_,⟨u,e,o,k,rfl⟩,o',k',rfl⟩
  refine ⟨_,⟨u,e,o',?_,rfl⟩,o,?_,unS_comm i⟩
  · simpa only [mem_unS_child i] using k'
  · simpa only [mem_unS_child i.symm] using k

lemma andS_unL (i : Indep x y) (a : y ∉ v) (b : ∀ d, d::y ∉ v) {o o' : Prop} :
    andS x (unS r y u o) v o' = unS r y (andS x u v o') o := by
  have c := i.ne
  have d := fun k => i.cons_ne k
  have d' := fun k => i.ne_cons k
  ext z
  by_cases f : z = x
  · subst f; rw [mem_andS_self,mem_unS c,mem_andS_self]; simp [d']
  by_cases g : z = y
  · subst g; rw [mem_andS f,mem_unS_self,mem_unS_self]; simp [a,(d _).symm]
  rw [mem_andS f,mem_unS g,mem_unS g,mem_andS f]
  have : z ∈ v → z ≠ i₀ r::y ∧ z ≠ i₁ r::y := fun m => ⟨fun e => b _ (e ▸ m),fun e => b _ (e ▸ m)⟩
  tauto

lemma andS_symm {o : Prop} : ({z | z ∈ andS x u v o} : Set Addr) =
    {z | if z = x then o else (z ∈ v ∨ z ∈ u) ∧ z ≠ 0::x ∧ z ≠ 1::x} := by
  ext z; simp only [andS,Set.mem_setOf_eq,or_comm]

lemma andS_unR (i : Indep x y) (a : y ∉ u) (b : ∀ d, d::y ∉ u) {o o' : Prop} :
    andS x u (unS r y v o) o' = unS r y (andS x u v o') o := by
  have c (u v : Set Addr) (o : Prop) : andS x u v o = andS x v u o := by
    ext z; simp only [andS,Set.mem_setOf_eq,or_comm]
  rw [c,andS_unL i a b,c]

lemma rot_andL (i : Indep x y) (h : MGood (.and x (.un r y p) q)) :
    M.sem.eval (.and x (.un r y p) q) s ↔ M.sem.eval (.un r y (.and x p q)) s := by
  have ab {v} (hv : M.sem.eval q v) : y ∉ v ∧ ∀ d, d::y ∉ v := by
    have m := h.and.1.un_seq
    have k := (h.1.2.2.2.2.2.2 y).resolve_left m
    refine ⟨absent h.and.2.1 k hv,fun d j => ?_⟩
    have g := M.roots h.and.2.1 hv _ j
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
    M.sem.eval (.and x q (.un r y p)) s ↔ M.sem.eval (.un r y (.and x q p)) s := by
  have ab {v} (hv : M.sem.eval q v) : y ∉ v ∧ ∀ d, d::y ∉ v := by
    have m := h.and.2.un_seq
    have k := (h.1.2.2.2.2.2.2 y).resolve_right m
    refine ⟨absent h.and.1.1 k hv,fun d j => ?_⟩
    have g := M.roots h.and.1.1 hv _ j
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

/-! ## Two conjunctions -/

variable {P Q R : MPT} {w : Set Addr}

lemma rot_aa00 (i : Indep x y) (k : P.concl (0::x) ≠ none) (h : MGood (.and x (.and y P Q) R)) :
    M.sem.eval (.and x (.and y P Q) R) s ↔ M.sem.eval (.and y (.and x P R) Q) s := by
  obtain ⟨a,b,c⟩ := aaL_facts i h
  have q0 : Q.concl (0::x) = none := (h.and.1.1.2.2.2.2.2.2 _).resolve_left k
  have wP := h.and.1.and.1.1
  have wQ := h.and.1.and.2.1
  have wR := h.and.2.1
  have key {u v w : Set Addr} (hu : M.sem.eval P u) (hv : M.sem.eval Q v) (hw : M.sem.eval R w)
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

lemma rot_aa01 (i : Indep x y) (k : Q.concl (0::x) ≠ none) (h : MGood (.and x (.and y P Q) R)) :
    M.sem.eval (.and x (.and y P Q) R) s ↔ M.sem.eval (.and y P (.and x Q R)) s := by
  obtain ⟨a,b,c⟩ := aaL_facts i h
  have p0 : P.concl (0::x) = none := (h.and.1.1.2.2.2.2.2.2 _).resolve_right k
  have wP := h.and.1.and.1.1
  have wQ := h.and.1.and.2.1
  have wR := h.and.2.1
  have key {u v w : Set Addr} (hu : M.sem.eval P u) (hv : M.sem.eval Q v) (hw : M.sem.eval R w)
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

lemma rot_aa10 (i : Indep x y) (k : P.concl (1::x) ≠ none) (h : MGood (.and x R (.and y P Q))) :
    M.sem.eval (.and x R (.and y P Q)) s ↔ M.sem.eval (.and y (.and x R P) Q) s := by
  obtain ⟨a,b,c⟩ := aaR_facts i h
  have q0 : Q.concl (1::x) = none := (h.and.2.1.2.2.2.2.2.2 _).resolve_left k
  have wP := h.and.2.and.1.1
  have wQ := h.and.2.and.2.1
  have wR := h.and.1.1
  have key {u v w : Set Addr} (hu : M.sem.eval P u) (hv : M.sem.eval Q v) (hw : M.sem.eval R w)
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

lemma rot_aa11 (i : Indep x y) (k : Q.concl (1::x) ≠ none) (h : MGood (.and x R (.and y P Q))) :
    M.sem.eval (.and x R (.and y P Q)) s ↔ M.sem.eval (.and y P (.and x R Q)) s := by
  obtain ⟨a,b,c⟩ := aaR_facts i h
  have p0 : P.concl (1::x) = none := (h.and.2.1.2.2.2.2.2.2 _).resolve_right k
  have wP := h.and.2.and.1.1
  have wQ := h.and.2.and.2.1
  have wR := h.and.1.1
  have key {u v w : Set Addr} (hu : M.sem.eval P u) (hv : M.sem.eval Q v) (hw : M.sem.eval R w)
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

end PWS.LKStar.Syn.Need.Act
