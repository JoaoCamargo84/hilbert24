import ProofsWithoutSyntax.LKStarG11Colour

/-! # Coloured tokens under the rotations and the schemes -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self)

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}

lemma indep_cons (i : Indep y x) (d : ℕ) : Indep y (d::x) := by
  refine ⟨fun s => ?_,fun s => i.2 ((List.suffix_cons d x).trans s)⟩
  rcases List.suffix_cons_iff.mp s with e | s
  · exact i.2 (e ▸ List.suffix_cons d x)
  · exact i.1 s

/-! ## Bases -/

lemma base_suffix (x : Addr) : base x <:+ x := by
  induction x with
  | nil => exact List.suffix_refl _
  | cons d x i =>
    unfold base
    split
    · exact (by simp_all : base _ <:+ _).trans (List.suffix_cons _ _)
    · exact (by simp_all : base _ <:+ _).trans (List.suffix_cons _ _)
    · exact List.suffix_refl _

lemma base_two : base (2::x) = base x := by rw [base]
lemma base_three : base (3::x) = base x := by rw [base]

lemma base_append (l x : Addr) : base (l++x) = if base l = [] then base x else base l ++ x := by
  induction l with
  | nil => simp [base]
  | cons d l i =>
    by_cases a : d = 2
    · subst a; rw [List.cons_append,base_two,base_two,i]
    by_cases b : d = 3
    · subst b; rw [List.cons_append,base_three,base_three,i]
    have e : ∀ y, base (d::y) = d::y := by
      intro y; unfold base; split <;> simp_all
    rw [List.cons_append,e,e]; simp

lemma base_eq {l m c c' : Addr} (h : c <:+ c' → c = c') (h' : c' <:+ c → c = c') :
    base (l++c) = base (m++c') ↔ (base l = [] ∧ base m = [] ∧ base c = base c') ∨
      (base l ≠ [] ∧ base l = base m ∧ c = c') := by
  rw [base_append,base_append]
  have mixed {b c c' : Addr} (h : c' <:+ c → c = c') (n : b ≠ []) : base c ≠ b++c' := by
    intro e
    have s : c' <:+ c := (e ▸ List.suffix_append b c' : c' <:+ base c).trans (base_suffix c)
    obtain rfl := h s
    have := (base_suffix c).length_le
    rw [e,List.length_append] at this
    exact n (List.length_eq_zero_iff.mp (by omega))
  by_cases a : base l = [] <;> by_cases b : base m = []
  · simp [a,b]
  · simp only [a,b,if_true,if_false,ne_eq,not_true,false_and,and_false,or_false]
    exact iff_of_false (mixed h' b) (by simp)
  · simp only [a,b,if_true,if_false,ne_eq,false_and,not_false_eq_true,true_and,false_or]
    exact iff_of_false (fun e => mixed (fun s => (h s).symm) a e.symm) (by simp)
  · simp only [a,b,if_false,ne_eq,false_and,not_false_eq_true,true_and,false_or]
    constructor
    · intro e
      have k : c = c' := by
        rcases List.suffix_or_suffix_of_suffix (List.suffix_append (base l) c)
          (e ▸ List.suffix_append (base m) c') with s | s
        · exact h s
        · exact h' s
      subst k
      exact ⟨List.append_cancel_right e,rfl⟩
    · rintro ⟨e,rfl⟩; rw [e]

/-- Occurrences move with their roots. -/
lemma respects_occurs {τ : Addr ≃ Addr} (h : p.WF) (d : Weak.Marked.Respects τ p)
    (o : p.Occurs z) : ∃ c l, p.concl c ≠ none ∧ z = l++c ∧ τ z = l++τ c := by
  induction p generalizing z with
  | ax a b n =>
    refine ⟨z,[],?_,rfl,rfl⟩
    rcases o with rfl | rfl <;> simp only [MPT.concl,axOp] <;> split_ifs <;> simp
  | star => exact o.elim
  | mark x p i => exact i h.1 (fun y a => d y a) o
  | wk x A p i =>
    rcases o with rfl | o
    · exact ⟨z,[],by simp [MPT.concl,addRoot],rfl,rfl⟩
    obtain ⟨c,l,m,e,f⟩ := i h.1 (fun y a => d y a) o
    refine ⟨c,l,?_,e,f⟩
    simp only [MPT.concl,addRoot]; split_ifs
    · simp
    · exact m
  | un r x p i =>
    rcases o with rfl | o
    · exact ⟨z,[],by simpa only [MPT.concl,unOp_self] using h.2.1,rfl,rfl⟩
    obtain ⟨c,l,m,e,f⟩ := i h.1 (fun y a => d y (.inr a)) o
    by_cases k : c ∈ Inputs r x
    · obtain ⟨j,-,rfl⟩ := List.mem_map.mp k
      refine ⟨x,l++[j],by simpa only [MPT.concl,unOp_self] using h.2.1,by simp [e],?_⟩
      rw [f,d x (.inl rfl)]; simp
    · have n : c ≠ x := by rintro rfl; exact m h.2.2
      refine ⟨c,l,?_,e,f⟩
      simp only [MPT.concl]; rwa [unOp_of_ne _ _ n k]
  | mix p q i j =>
    rcases o with o | o
    · obtain ⟨c,l,m,e,f⟩ := i h.1 (fun y a => d y (.inl a)) o
      exact ⟨c,l,mix_ne_none_left m,e,f⟩
    · obtain ⟨c,l,m,e,f⟩ := j h.2.1 (fun y a => d y (.inr a)) o
      exact ⟨c,l,mix_ne_none_right m,e,f⟩
  | and x p q i j =>
    have self : (MPT.and x p q).concl x ≠ none := by
      simpa only [MPT.concl,andOp_self] using andSeq_live h.2.2.1 h.2.2.2.1
    have dx := d x (.inl rfl)
    have fin {c l} (m : p.concl c ≠ none ∨ q.concl c ≠ none) (e : z = l++c) (f : τ z = l++τ c) :
        ∃ c l, (MPT.and x p q).concl c ≠ none ∧ z = l++c ∧ τ z = l++τ c := by
      by_cases a : c = 0::x
      · subst a; exact ⟨x,l++[0],self,by simp [e],by rw [f,dx]; simp⟩
      by_cases b : c = 1::x
      · subst b; exact ⟨x,l++[1],self,by simp [e],by rw [f,dx]; simp⟩
      by_cases n : c = x
      · subst n; exact ⟨c,l,self,e,f⟩
      refine ⟨c,l,?_,e,f⟩
      rw [Weak.Marked.and_concl_of_ne n a b]
      rcases m with m | m
      · exact or_ne_none_left m
      · cases p.concl c <;> simp_all
    rcases o with rfl | o | o
    · exact ⟨z,[],self,rfl,rfl⟩
    · obtain ⟨c,l,m,e,f⟩ := i h.1 (fun y a => d y (.inr (.inl a))) o
      exact fin (.inl m) e f
    · obtain ⟨c,l,m,e,f⟩ := j h.2.1 (fun y a => d y (.inr (.inr a))) o
      exact fin (.inr m) e f

/-- A move that fixes the base of each root keeps bases apart. -/
lemma keep_of {τ : Addr ≃ Addr} (h : MGood p) (d : Weak.Marked.Respects τ p)
    (g : ∀ a b, p.concl a ≠ none → p.concl b ≠ none → τ a <:+ τ b → a = b)
    (k : ∀ a, p.concl a ≠ none → base (τ a) = base a) : Keep τ p := by
  intro a b ha hb
  obtain ⟨c,l,m,rfl,e⟩ := respects_occurs h.1 d ha
  obtain ⟨c',l',m',rfl,e'⟩ := respects_occurs h.1 d hb
  rw [e,e',base_eq (fun s => congrArg τ (g _ _ m m' s)) (fun s => congrArg τ (g _ _ m' m s).symm),
    base_eq (h.2 _ _ m m') (fun s => (h.2 _ _ m' m s).symm),k c m,k c' m',τ.apply_eq_iff_eq]

lemma suffix_moved {τ : Addr ≃ Addr} (d : Weak.Marked.Respects τ p) (h : MGood (p.readdress τ))
    (a b : Addr) (m : p.concl a ≠ none) (m' : p.concl b ≠ none) (s : τ a <:+ τ b) : a = b := by
  refine τ.injective (h.2 _ _ ?_ ?_ s)
  · rw [concl_readdress _ _ d,Equiv.symm_apply_apply]; exact m
  · rw [concl_readdress _ _ d,Equiv.symm_apply_apply]; exact m'

/-! ## Two conjunctions -/

section
variable {u v w : Set Addr} {o o' : Prop}

lemma andS_aa00 (i : Indep x y) (h₁ : x ∉ v) (h₂ : 1::x ∉ v) (h₃ : 0::x ∉ v)
    (h₄ : y ∉ w) (h₅ : 0::y ∉ w) (h₆ : 1::y ∉ w) :
    andS x (andS y u v o) w o' = andS y (andS x u w o') v o := by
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

lemma andS_aa01 (i : Indep x y) (h₁ : x ∉ u) (h₂ : 1::x ∉ u) (h₃ : 0::x ∉ u)
    (h₄ : y ∉ w) (h₅ : 0::y ∉ w) (h₆ : 1::y ∉ w) :
    andS x (andS y u v o) w o' = andS y u (andS x v w o') o := by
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

lemma andS_aa10 (i : Indep x y) (h₁ : x ∉ v) (h₂ : 0::x ∉ v) (h₃ : 1::x ∉ v)
    (h₄ : y ∉ w) (h₅ : 0::y ∉ w) (h₆ : 1::y ∉ w) :
    andS x w (andS y u v o) o' = andS y (andS x w u o') v o := by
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

lemma andS_aa11 (i : Indep x y) (h₁ : x ∉ u) (h₂ : 0::x ∉ u) (h₃ : 1::x ∉ u)
    (h₄ : y ∉ w) (h₅ : 0::y ∉ w) (h₆ : 1::y ∉ w) :
    andS x w (andS y u v o) o' = andS y u (andS x w v o') o := by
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

end

namespace Col
variable {ι κ : Type} {M : Col ι κ} {u v w s : St ι κ} {o o' : Set κ} {n : ℕ}
  {G : Formula → Prop} {out : Nm → Prop}

lemma moved {τ : Addr ≃ Addr} (L : M.Laws G out) (h : MGood p) (h' : MGood (p.readdress τ))
    (d : Weak.Marked.Respects τ p) (k : ∀ a, p.concl a ≠ none → base (τ a) = base a) :
    M.eval (p.readdress τ) (s.move τ) ↔ M.eval p s :=
  readdress L h.1 d (keep_of h d (suffix_moved d h') k)

/-- The premise state of a contraction whose inputs move. -/
lemma at_eq_none (h : p.WF) (e : M.eval p u) (m : p.concl z = none) : u.at' z = ∅ := absent h m e

lemma mem_none {c : κ} (h : u.at' z = ∅) : z ∉ u.S c := fun m => (h ▸ m : c ∈ (∅ : Set κ))

lemma rot_uu (i : Indep x y) :
    M.eval (.un r x (.un r' y p)) s ↔ M.eval (.un r' y (.un r x p)) s := by
  suffices ∀ {r r' : URule} {x y : Addr}, Indep x y → M.eval (.un r x (.un r' y p)) s →
      M.eval (.un r' y (.un r x p)) s from ⟨this i,this i.symm⟩
  intro r r' x y i
  rintro ⟨_,⟨u,e,a,rfl⟩,b,rfl⟩
  rw [St.at_un_child i,St.at_un_child i] at b
  refine ⟨_,⟨u,e,b,rfl⟩,?_,St.un_comm i⟩
  rw [St.at_un_child i.symm,St.at_un_child i.symm]; exact a

/-- The context of a conjunction does not reach the roots of a unary rule in the other premise. -/
lemma sideL (i : Indep x y) (h : MGood (.and x (.un r y p) q)) (e : M.eval q v) :
    v.at' y = ∅ ∧ ∀ d, v.at' (d::y) = ∅ := by
  have m := h.and.1.un_seq
  refine ⟨absent h.and.2.1 ((h.1.2.2.2.2.2.2 y).resolve_left m) e,fun d => ?_⟩
  have l : (MPT.and x (.un r y p) q).concl y ≠ none := by
    rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1)]
    exact or_ne_none_left m
  have l' := h.child_none l d
  rw [Weak.Marked.and_concl_of_ne (i.symm.cons_ne d) (i.symm.cons_ne_cons d 0)
    (i.symm.cons_ne_cons d 1)] at l'
  exact absent h.and.2.1 (Option.or_eq_none_iff.mp l').2 e

lemma sideR (i : Indep x y) (h : MGood (.and x q (.un r y p))) (e : M.eval q v) :
    v.at' y = ∅ ∧ ∀ d, v.at' (d::y) = ∅ := by
  have m := h.and.2.un_seq
  have k := (h.1.2.2.2.2.2.2 y).resolve_right m
  refine ⟨absent h.and.1.1 k e,fun d => ?_⟩
  have l : (MPT.and x q (.un r y p)).concl y ≠ none := by
    rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1),k]
    simpa using m
  have l' := h.child_none l d
  rw [Weak.Marked.and_concl_of_ne (i.symm.cons_ne d) (i.symm.cons_ne_cons d 0)
    (i.symm.cons_ne_cons d 1)] at l'
  exact absent h.and.1.1 (Option.or_eq_none_iff.mp l').1 e

lemma rot_andL (L : M.Laws G out) (i : Indep x y) (h : MGood (.and x (.un r y p) q))
    (g : In G p.concl) :
    M.eval (.and x (.un r y p) q) s ↔ M.eval (.un r y (.and x p q)) s := by
  have J {u v o} (e : M.eval p u) (f : M.eval q v)
      (a : M.on r (u.at' (i₀ r::y)) (u.at' (i₁ r::y))) :
      M.Join x (u.un r y) v o ↔ M.Join x u v o := by
    simp only [Join,St.at_un_child i,L.half_un h.and.1 g e a (indep_cons i.symm 0)]
  constructor
  · rintro ⟨_,v,o,⟨u,e,a,rfl⟩,f,b,c,rfl⟩
    obtain ⟨k,k'⟩ := sideL i h f
    refine ⟨_,⟨u,v,o,e,f,b,(J e f a).mp c,rfl⟩,?_,St.and_unL i k k'⟩
    simp only [St.at_and_child i.symm,k',Set.union_empty]; exact a
  · rintro ⟨_,⟨u,v,o,e,f,b,c,rfl⟩,a,rfl⟩
    obtain ⟨k,k'⟩ := sideL i h f
    simp only [St.at_and_child i.symm,k',Set.union_empty] at a
    exact ⟨_,v,o,⟨u,e,a,rfl⟩,f,b,(J e f a).mpr c,(St.and_unL i k k').symm⟩

lemma rot_andR (L : M.Laws G out) (i : Indep x y) (h : MGood (.and x q (.un r y p)))
    (g : In G p.concl) :
    M.eval (.and x q (.un r y p)) s ↔ M.eval (.un r y (.and x q p)) s := by
  have J {u v o} (e : M.eval p u) (f : M.eval q v)
      (a : M.on r (u.at' (i₀ r::y)) (u.at' (i₁ r::y))) :
      M.Join x v (u.un r y) o ↔ M.Join x v u o := by
    simp only [Join,St.at_un_child i,L.half_un h.and.2 g e a (indep_cons i.symm 1)]
  constructor
  · rintro ⟨v,_,o,f,⟨u,e,a,rfl⟩,b,c,rfl⟩
    obtain ⟨k,k'⟩ := sideR i h f
    refine ⟨_,⟨v,u,o,f,e,b,(J e f a).mp c,rfl⟩,?_,St.and_unR i k k'⟩
    simp only [St.at_and_child i.symm,k',Set.empty_union]; exact a
  · rintro ⟨_,⟨v,u,o,f,e,b,c,rfl⟩,a,rfl⟩
    obtain ⟨k,k'⟩ := sideR i h f
    simp only [St.at_and_child i.symm,k',Set.empty_union] at a
    exact ⟨v,_,o,f,⟨u,e,a,rfl⟩,b,(J e f a).mpr c,(St.and_unR i k k').symm⟩

lemma rot_aa00 (L : M.Laws G out) (c : Closed G) {P Q R : MPT} (i : Indep x y)
    (k : P.concl (0::x) ≠ none) (h : MGood (.and x (.and y P Q) R))
    (g : In G (MPT.and x (.and y P Q) R).concl) :
    M.eval (.and x (.and y P Q) R) s ↔ M.eval (.and y (.and x P R) Q) s := by
  have rt := Rotation.aa00 i k h
  have h' := rt.good
  have g' : In G (MPT.and y (.and x P R) Q).concl := rt.sound.2.2.concl.symm ▸ g
  obtain ⟨a,b,e⟩ := aaL_facts i h
  have gy := h.and.1
  have gx := h'.and.1
  have iy := g.andL c h
  have ix := g'.andL c h'
  have q0 : Q.concl (0::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_left k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.2.1
  have ky : P.concl (0::y) ≠ none := gy.1.2.2.1
  have X {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hv : M.eval Q v)
      (dy : Disjoint u.U v.U) (jy : M.Join y u v o) : M.Join x (u.and y v o) w o' ↔ M.Join x u w o' := by
    have z := absent wQ q0 hv
    simp only [Join,St.at_and_child i,z,Set.union_empty,Set.empty_union,
      L.half_andL gy iy hu hv dy jy (indep_cons i.symm _) k]
  have Y {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hw : M.eval R w)
      (dx : Disjoint u.U w.U) (jx : M.Join x u w o') : M.Join y (u.and x w o') v o ↔ M.Join y u v o := by
    have z := absent wR e.2.2.2.1 hw
    simp only [Join,St.at_and_child i.symm,z,Set.union_empty,Set.empty_union,
      L.half_andL gx ix hu hw dx jx (indep_cons i _) ky]
  have D {u v w : St ι κ} {o o' : Set κ} : (Disjoint u.U v.U ∧ Disjoint (u.and y v o).U w.U) ↔
      (Disjoint u.U w.U ∧ Disjoint (u.and x w o').U v.U) := by
    simp only [St.and,Set.disjoint_union_left,Set.disjoint_union_right,
      disjoint_comm (a := w.U),disjoint_comm (a := v.U) (b := u.U)]
    tauto
  have key {u v w : St ι κ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w)
      (o o' : Set κ) : (u.and y v o).and x w o' = (u.and x w o').and y v o := by
    ext j z
    · refine Set.ext_iff.mp (andS_aa00 i (mem_none (absent wQ b.1 hv)) (mem_none (absent wQ b.2.2.1 hv))
        (mem_none (absent wQ q0 hv)) (mem_none (absent wR e.2.1 hw)) (mem_none (absent wR e.2.2.2.1 hw))
        (mem_none (absent wR e.2.2.2.2 hw))) z
    · simp only [St.and,Set.mem_union]; tauto
  constructor
  · rintro ⟨_,w,o',⟨u,v,o,hu,hv,dy,jy,rfl⟩,hw,dx,jx,rfl⟩
    obtain ⟨dx',dy'⟩ := D.mp ⟨dy,dx⟩
    have jx' := (X hu hv dy jy).mp jx
    have jy' := (Y hu hw dx' jx').mpr jy
    exact ⟨_,v,o,⟨u,w,o',hu,hw,dx',jx',rfl⟩,hv,dy',jy',key hu hv hw o o'⟩
  · rintro ⟨_,v,o,⟨u,w,o',hu,hw,dx',jx',rfl⟩,hv,dy',jy',rfl⟩
    obtain ⟨dy,dx⟩ := D.mpr ⟨dx',dy'⟩
    have jy := (Y hu hw dx' jx').mp jy'
    have jx := (X hu hv dy jy).mpr jx'
    exact ⟨_,w,o',⟨u,v,o,hu,hv,dy,jy,rfl⟩,hw,dx,jx,(key hu hv hw o o').symm⟩

lemma rot_aa01 (L : M.Laws G out) (c : Closed G) {P Q R : MPT} (i : Indep x y)
    (k : Q.concl (0::x) ≠ none) (h : MGood (.and x (.and y P Q) R))
    (g : In G (MPT.and x (.and y P Q) R).concl) :
    M.eval (.and x (.and y P Q) R) s ↔ M.eval (.and y P (.and x Q R)) s := by
  have rt := Rotation.aa01 i k h
  have h' := rt.good
  have g' : In G (MPT.and y P (.and x Q R)).concl := rt.sound.2.2.concl.symm ▸ g
  obtain ⟨a,b,e⟩ := aaL_facts i h
  have gy := h.and.1
  have gx := h'.and.2
  have iy := g.andL c h
  have ix := g'.andR c h'
  have q0 : P.concl (0::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_right k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.2.1
  have ky : Q.concl (1::y) ≠ none := gy.1.2.2.2.1
  have X {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hv : M.eval Q v)
      (dy : Disjoint u.U v.U) (jy : M.Join y u v o) : M.Join x (u.and y v o) w o' ↔ M.Join x v w o' := by
    have z := absent wP q0 hu
    simp only [Join,St.at_and_child i,z,Set.union_empty,Set.empty_union,
      L.half_andR gy iy hu hv dy jy (indep_cons i.symm _) k]
  have Y {u v w : St ι κ} {o o' : Set κ} (hv : M.eval Q v) (hw : M.eval R w)
      (dx : Disjoint v.U w.U) (jx : M.Join x v w o') : M.Join y u (v.and x w o') o ↔ M.Join y u v o := by
    have z := absent wR e.2.2.2.2 hw
    simp only [Join,St.at_and_child i.symm,z,Set.union_empty,Set.empty_union,
      L.half_andL gx ix hv hw dx jx (indep_cons i _) ky]
  have D {u v w : St ι κ} {o o' : Set κ} : (Disjoint u.U v.U ∧ Disjoint (u.and y v o).U w.U) ↔
      (Disjoint v.U w.U ∧ Disjoint u.U (v.and x w o').U) := by
    simp only [St.and,Set.disjoint_union_left,Set.disjoint_union_right,
      disjoint_comm (a := w.U),disjoint_comm (a := v.U) (b := u.U)]
    tauto
  have key {u v w : St ι κ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w)
      (o o' : Set κ) : (u.and y v o).and x w o' = u.and y (v.and x w o') o := by
    ext j z
    · refine Set.ext_iff.mp (andS_aa01 i (mem_none (absent wP a.1 hu)) (mem_none (absent wP a.2.2.1 hu))
        (mem_none (absent wP q0 hu)) (mem_none (absent wR e.2.1 hw)) (mem_none (absent wR e.2.2.2.1 hw))
        (mem_none (absent wR e.2.2.2.2 hw))) z
    · simp only [St.and,Set.mem_union]; tauto
  constructor
  · rintro ⟨_,w,o',⟨u,v,o,hu,hv,dy,jy,rfl⟩,hw,dx,jx,rfl⟩
    obtain ⟨dx',dy'⟩ := D.mp ⟨dy,dx⟩
    have jx' := (X hu hv dy jy).mp jx
    have jy' := (Y hv hw dx' jx').mpr jy
    exact ⟨u,_,o,hu,⟨v,w,o',hv,hw,dx',jx',rfl⟩,dy',jy',key hu hv hw o o'⟩
  · rintro ⟨u,_,o,hu,⟨v,w,o',hv,hw,dx',jx',rfl⟩,dy',jy',rfl⟩
    obtain ⟨dy,dx⟩ := D.mpr ⟨dx',dy'⟩
    have jy := (Y hv hw dx' jx').mp jy'
    have jx := (X hu hv dy jy).mpr jx'
    exact ⟨_,w,o',⟨u,v,o,hu,hv,dy,jy,rfl⟩,hw,dx,jx,(key hu hv hw o o').symm⟩

lemma rot_aa10 (L : M.Laws G out) (c : Closed G) {P Q R : MPT} (i : Indep x y)
    (k : P.concl (1::x) ≠ none) (h : MGood (.and x R (.and y P Q)))
    (g : In G (MPT.and x R (.and y P Q)).concl) :
    M.eval (.and x R (.and y P Q)) s ↔ M.eval (.and y (.and x R P) Q) s := by
  have rt := Rotation.aa10 i k h
  have h' := rt.good
  have g' : In G (MPT.and y (.and x R P) Q).concl := rt.sound.2.2.concl.symm ▸ g
  obtain ⟨a,b,e⟩ := aaR_facts i h
  have gy := h.and.2
  have gx := h'.and.1
  have iy := g.andR c h
  have ix := g'.andL c h'
  have q0 : Q.concl (1::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_left k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.1.1
  have ky : P.concl (0::y) ≠ none := gy.1.2.2.1
  have X {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hv : M.eval Q v)
      (dy : Disjoint u.U v.U) (jy : M.Join y u v o) : M.Join x w (u.and y v o) o' ↔ M.Join x w u o' := by
    have z := absent wQ q0 hv
    simp only [Join,St.at_and_child i,z,Set.union_empty,Set.empty_union,
      L.half_andL gy iy hu hv dy jy (indep_cons i.symm _) k]
  have Y {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hw : M.eval R w)
      (dx : Disjoint w.U u.U) (jx : M.Join x w u o') : M.Join y (w.and x u o') v o ↔ M.Join y u v o := by
    have z := absent wR e.2.2.2.1 hw
    simp only [Join,St.at_and_child i.symm,z,Set.union_empty,Set.empty_union,
      L.half_andR gx ix hw hu dx jx (indep_cons i _) ky]
  have D {u v w : St ι κ} {o o' : Set κ} : (Disjoint u.U v.U ∧ Disjoint w.U (u.and y v o).U) ↔
      (Disjoint w.U u.U ∧ Disjoint (w.and x u o').U v.U) := by
    simp only [St.and,Set.disjoint_union_left,Set.disjoint_union_right,
      disjoint_comm (a := w.U),disjoint_comm (a := v.U) (b := u.U)]
    tauto
  have key {u v w : St ι κ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w)
      (o o' : Set κ) : w.and x (u.and y v o) o' = (w.and x u o').and y v o := by
    ext j z
    · refine Set.ext_iff.mp (andS_aa10 i (mem_none (absent wQ b.1 hv)) (mem_none (absent wQ b.2.2.1 hv))
        (mem_none (absent wQ q0 hv)) (mem_none (absent wR e.2.1 hw)) (mem_none (absent wR e.2.2.2.1 hw))
        (mem_none (absent wR e.2.2.2.2 hw))) z
    · simp only [St.and,Set.mem_union]; tauto
  constructor
  · rintro ⟨w,_,o',hw,⟨u,v,o,hu,hv,dy,jy,rfl⟩,dx,jx,rfl⟩
    obtain ⟨dx',dy'⟩ := D.mp ⟨dy,dx⟩
    have jx' := (X hu hv dy jy).mp jx
    have jy' := (Y hu hw dx' jx').mpr jy
    exact ⟨_,v,o,⟨w,u,o',hw,hu,dx',jx',rfl⟩,hv,dy',jy',key hu hv hw o o'⟩
  · rintro ⟨_,v,o,⟨w,u,o',hw,hu,dx',jx',rfl⟩,hv,dy',jy',rfl⟩
    obtain ⟨dy,dx⟩ := D.mpr ⟨dx',dy'⟩
    have jy := (Y hu hw dx' jx').mp jy'
    have jx := (X hu hv dy jy).mpr jx'
    exact ⟨w,_,o',hw,⟨u,v,o,hu,hv,dy,jy,rfl⟩,dx,jx,(key hu hv hw o o').symm⟩

lemma rot_aa11 (L : M.Laws G out) (c : Closed G) {P Q R : MPT} (i : Indep x y)
    (k : Q.concl (1::x) ≠ none) (h : MGood (.and x R (.and y P Q)))
    (g : In G (MPT.and x R (.and y P Q)).concl) :
    M.eval (.and x R (.and y P Q)) s ↔ M.eval (.and y P (.and x R Q)) s := by
  have rt := Rotation.aa11 i k h
  have h' := rt.good
  have g' : In G (MPT.and y P (.and x R Q)).concl := rt.sound.2.2.concl.symm ▸ g
  obtain ⟨a,b,e⟩ := aaR_facts i h
  have gy := h.and.2
  have gx := h'.and.2
  have iy := g.andR c h
  have ix := g'.andR c h'
  have q0 : P.concl (1::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_right k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.1.1
  have ky : Q.concl (1::y) ≠ none := gy.1.2.2.2.1
  have X {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hv : M.eval Q v)
      (dy : Disjoint u.U v.U) (jy : M.Join y u v o) : M.Join x w (u.and y v o) o' ↔ M.Join x w v o' := by
    have z := absent wP q0 hu
    simp only [Join,St.at_and_child i,z,Set.union_empty,Set.empty_union,
      L.half_andR gy iy hu hv dy jy (indep_cons i.symm _) k]
  have Y {u v w : St ι κ} {o o' : Set κ} (hv : M.eval Q v) (hw : M.eval R w)
      (dx : Disjoint w.U v.U) (jx : M.Join x w v o') : M.Join y u (w.and x v o') o ↔ M.Join y u v o := by
    have z := absent wR e.2.2.2.2 hw
    simp only [Join,St.at_and_child i.symm,z,Set.union_empty,Set.empty_union,
      L.half_andR gx ix hw hv dx jx (indep_cons i _) ky]
  have D {u v w : St ι κ} {o o' : Set κ} : (Disjoint u.U v.U ∧ Disjoint w.U (u.and y v o).U) ↔
      (Disjoint w.U v.U ∧ Disjoint u.U (w.and x v o').U) := by
    simp only [St.and,Set.disjoint_union_left,Set.disjoint_union_right,
      disjoint_comm (a := w.U),disjoint_comm (a := v.U) (b := u.U)]
    tauto
  have key {u v w : St ι κ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w)
      (o o' : Set κ) : w.and x (u.and y v o) o' = u.and y (w.and x v o') o := by
    ext j z
    · refine Set.ext_iff.mp (andS_aa11 i (mem_none (absent wP a.1 hu)) (mem_none (absent wP a.2.2.1 hu))
        (mem_none (absent wP q0 hu)) (mem_none (absent wR e.2.1 hw)) (mem_none (absent wR e.2.2.2.1 hw))
        (mem_none (absent wR e.2.2.2.2 hw))) z
    · simp only [St.and,Set.mem_union]; tauto
  constructor
  · rintro ⟨w,_,o',hw,⟨u,v,o,hu,hv,dy,jy,rfl⟩,dx,jx,rfl⟩
    obtain ⟨dx',dy'⟩ := D.mp ⟨dy,dx⟩
    have jx' := (X hu hv dy jy).mp jx
    have jy' := (Y hv hw dx' jx').mpr jy
    exact ⟨u,_,o,hu,⟨w,v,o',hw,hv,dx',jx',rfl⟩,dy',jy',key hu hv hw o o'⟩
  · rintro ⟨u,_,o,hu,⟨w,v,o',hw,hv,dx',jx',rfl⟩,dy',jy',rfl⟩
    obtain ⟨dy,dx⟩ := D.mpr ⟨dx',dy'⟩
    have jy := (Y hv hw dx' jx').mp jy'
    have jx := (X hu hv dy jy).mpr jx'
    exact ⟨w,_,o',hw,⟨u,v,o,hu,hv,dy,jy,rfl⟩,dx,jx,(key hu hv hw o o').symm⟩

end Col
end PWS.LKStar.Syn.Need
