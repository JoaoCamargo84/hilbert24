import ProofsWithoutSyntax.LKStarG11Sem

/-! # Sets of active roots

A state is the set of roots that hold a link. Weakening adds an inactive root, a mark allows only
states in which its root is inactive, and the premises of a conjunction agree on whether the
conjunction is active. `Act` leaves three choices open: the states of an axiom, how a unary rule
treats its inputs, and how a conjunction does. `Act.invariant` says which choice each scheme
depends on. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole liftCopy liftCopy_eq)

variable {p q t u : MPT} {x y z : Addr} {A B : Formula} {r : URule} {Γ : ASeq}

/-! ## Roots below the two contraction rotations -/

/-- A root of the premise is an input or a root of the conclusion that is independent of `x`. -/
lemma un_roots (h : MGood (.un r x p)) (m : p.concl z ≠ none) :
    z ∈ Inputs r x ∨ (z ∉ Inputs r x ∧ (MPT.un r x p).concl z ≠ none ∧ Indep x z) := by
  by_cases i : z ∈ Inputs r x
  · exact .inl i
  have n : z ≠ x := by rintro rfl; exact m h.1.2.2
  have k : (MPT.un r x p).concl z ≠ none := by
    simp only [MPT.concl]; rwa [unOp_of_ne _ _ n i]
  exact .inr ⟨i,k,roots_indep h.2 h.un_seq k n.symm⟩

lemma ctr_roots (h : MGood (.un .ctr x p)) (m : p.concl z ≠ none) :
    z = 2::x ∨ z = 3::x ∨ Indep x z := by
  rcases un_roots h m with i | i
  · rcases List.mem_cons.mp i with i | i
    · exact .inl i
    · exact .inr (.inl (List.mem_singleton.mp i))
  · exact .inr (.inr i.2.2)

lemma comm_spec (h : MGood (.un .ctr x p)) : Respects (commMap x) p ∧
    commMap x (2::x) = 3::x ∧ commMap x (3::x) = 2::x ∧ ∀ z, Indep x z → commMap x z = z := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy d
    have hy' := h.not_principal_above (d := 2) (by simp [URule.digits]) hy
    refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
      (fun h => hy' (h ▸ List.suffix_cons d y))
    intro h0
    rw [List.reverse_eq_nil_iff] at h0
    subst h0
    exact hy' (by simp [hw])
  · rw [← commMap_symm_three x,Equiv.apply_symm_apply]
  · rw [← commMap_symm_two x,Equiv.apply_symm_apply]
  · intro z i
    rw [Equiv.apply_eq_iff_eq_symm_apply,commMap_symm_of_not i.1]

lemma assoc_spec (h : MGood (.un .ctr x (.un .ctr (2::x) p))) : Respects (assocMap x) p ∧
    assocMap x (2::2::x) = 2::x ∧ assocMap x (3::2::x) = 2::3::x ∧ assocMap x (3::x) = 3::3::x ∧
      ∀ z, Indep x z → assocMap x z = z := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y hy d
    have hy' := h.un.not_principal_above (d := 2) (by simp [URule.digits]) hy
    refine stemMap_cons x assocR y d (fun w hw => assocR_append _ d ?_ ?_)
      (fun h => hy' ((h ▸ List.suffix_cons d y).trans (List.suffix_cons 2 x)))
    · intro h0
      rw [List.reverse_eq_nil_iff] at h0
      subst h0
      exact hy' (by simp [hw])
    · intro h0
      have : w = [2] := by simpa using congrArg List.reverse h0
      subst this
      exact hy' (by simp [hw])
  · rw [← assocMap_symm_2 x,Equiv.apply_symm_apply]
  · rw [← assocMap_symm_23 x,Equiv.apply_symm_apply]
  · exact (Equiv.apply_eq_iff_eq_symm_apply _).mpr (assocMap_symm_33 x).symm
  · intro z i
    rw [Equiv.apply_eq_iff_eq_symm_apply,assocMap_symm_of_not i.1]

/-! ## Two conjunctions -/

/-- Where the inputs and the principal roots of two conjunctions can occur. -/
lemma aaL_facts (i : Indep x y) {P Q R : MPT} (h : MGood (.and x (.and y P Q) R)) :
    (P.concl x = none ∧ P.concl y = none ∧ P.concl (1::x) = none ∧ P.concl (1::y) = none) ∧
    (Q.concl x = none ∧ Q.concl y = none ∧ Q.concl (1::x) = none ∧ Q.concl (0::y) = none) ∧
    (R.concl x = none ∧ R.concl y = none ∧ R.concl (0::x) = none ∧ R.concl (0::y) = none ∧
      R.concl (1::y) = none) := by
  obtain ⟨hA0,hR1,hAx,hRx,hdAR,-,-⟩ := h.and_facts
  obtain ⟨hP0y,hQ1y,hPy,hQy,hdPQ,hP1y,hQ0y⟩ := h.and.1.and_facts
  have hAy := h.and.1.and_self
  have up {z : Addr} (a : z ≠ y) (b : z ≠ 0::y) (d : z ≠ 1::y)
      (e : (MPT.and y P Q).concl z = none) : P.concl z = none ∧ Q.concl z = none := by
    rw [Weak.Marked.and_concl_of_ne a b d] at e
    exact Option.or_eq_none_iff.mp e
  have x' := up i.ne (i.ne_cons 0) (i.ne_cons 1) hAx
  have x1 := up (i.cons_ne 1) (i.cons_ne_cons 1 0) (i.cons_ne_cons 1 1)
    ((hdAR (1::x)).resolve_right hR1)
  have hty : (MPT.and x (.and y P Q) R).concl y ≠ none := by
    rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1)]
    exact or_ne_none_left hAy
  have r (d : ℕ) : R.concl (d::y) = none := by
    have := h.child_none hty d
    rw [Weak.Marked.and_concl_of_ne (i.symm.cons_ne d) (i.symm.cons_ne_cons d 0)
      (i.symm.cons_ne_cons d 1)] at this
    exact (Option.or_eq_none_iff.mp this).2
  exact ⟨⟨x'.1,hPy,x1.1,hP1y⟩,⟨x'.2,hQy,x1.2,hQ0y⟩,
    ⟨hRx,(hdAR y).resolve_left hAy,(hdAR _).resolve_left hA0,r 0,r 1⟩⟩

lemma aaR_facts (i : Indep x y) {P Q R : MPT} (h : MGood (.and x R (.and y P Q))) :
    (P.concl x = none ∧ P.concl y = none ∧ P.concl (0::x) = none ∧ P.concl (1::y) = none) ∧
    (Q.concl x = none ∧ Q.concl y = none ∧ Q.concl (0::x) = none ∧ Q.concl (0::y) = none) ∧
    (R.concl x = none ∧ R.concl y = none ∧ R.concl (1::x) = none ∧ R.concl (0::y) = none ∧
      R.concl (1::y) = none) := by
  obtain ⟨hR0,hA1,hRx,hAx,hdRA,-,-⟩ := h.and_facts
  obtain ⟨hP0y,hQ1y,hPy,hQy,hdPQ,hP1y,hQ0y⟩ := h.and.2.and_facts
  have hAy := h.and.2.and_self
  have up {z : Addr} (a : z ≠ y) (b : z ≠ 0::y) (d : z ≠ 1::y)
      (e : (MPT.and y P Q).concl z = none) : P.concl z = none ∧ Q.concl z = none := by
    rw [Weak.Marked.and_concl_of_ne a b d] at e
    exact Option.or_eq_none_iff.mp e
  have x' := up i.ne (i.ne_cons 0) (i.ne_cons 1) hAx
  have x1 := up (i.cons_ne 0) (i.cons_ne_cons 0 0) (i.cons_ne_cons 0 1)
    ((hdRA (0::x)).resolve_left hR0)
  have ry := (hdRA y).resolve_right hAy
  have hty : (MPT.and x R (.and y P Q)).concl y ≠ none := by
    rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1),ry]
    simpa using hAy
  have r (d : ℕ) : R.concl (d::y) = none := by
    have := h.child_none hty d
    rw [Weak.Marked.and_concl_of_ne (i.symm.cons_ne d) (i.symm.cons_ne_cons d 0)
      (i.symm.cons_ne_cons d 1)] at this
    exact (Option.or_eq_none_iff.mp this).1
  exact ⟨⟨x'.1,hPy,x1.1,hP1y⟩,⟨x'.2,hQy,x1.2,hQ0y⟩,
    ⟨hRx,ry,(hdRA _).resolve_right hA1,r 0,r 1⟩⟩

/-! ## The semantics -/

/-- The two possible inputs of a unary rule. A rule with one input has no root at the other. -/
def i₀ : URule → ℕ | .ctr => 2 | _ => 0
def i₁ : URule → ℕ | .ctr => 3 | _ => 1

structure Act where
  leaf : Addr → Addr → Set Addr → Prop
  on : URule → Prop → Prop → Prop → Prop
  con : Prop → Prop → Prop → Prop
  sub : ∀ {x y s}, leaf x y s → s ⊆ {x,y}
  move : ∀ {x y s} (τ : Addr ≃ Addr), leaf x y s → leaf (τ x) (τ y) {z | τ.symm z ∈ s}

namespace Act

def unS (r : URule) (x : Addr) (u : Set Addr) (o : Prop) : Set Addr :=
  {z | if z = x then o else z ∈ u ∧ z ≠ i₀ r::x ∧ z ≠ i₁ r::x}

def andS (x : Addr) (u v : Set Addr) (o : Prop) : Set Addr :=
  {z | if z = x then o else (z ∈ u ∨ z ∈ v) ∧ z ≠ 0::x ∧ z ≠ 1::x}

variable (M : Act)

def sem : Sem (Set Addr) where
  ax x y _ s := M.leaf x y s
  un r x u s := ∃ o : Prop, M.on r (i₀ r::x ∈ u) (i₁ r::x ∈ u) o ∧ s = unS r x u o
  and x u v s := ∃ o : Prop, M.con (0::x ∈ u) (1::x ∈ v) o ∧ s = andS x u v o
  wk _ _ u s := s = u
  mark x u s := s = u ∧ x ∉ u

lemma mem_unS_self {u : Set Addr} {o : Prop} : x ∈ unS r x u o ↔ o := by simp [unS]
lemma mem_andS_self {u v : Set Addr} {o : Prop} : x ∈ andS x u v o ↔ o := by simp [andS]

lemma mem_unS {u : Set Addr} {o : Prop} (n : z ≠ x) :
    z ∈ unS r x u o ↔ z ∈ u ∧ z ≠ i₀ r::x ∧ z ≠ i₁ r::x := by simp [unS,n]
lemma mem_andS {u v : Set Addr} {o : Prop} (n : z ≠ x) :
    z ∈ andS x u v o ↔ (z ∈ u ∨ z ∈ v) ∧ z ≠ 0::x ∧ z ≠ 1::x := by simp [andS,n]

lemma input_cases (n : z ∉ Inputs r x) (h : MGood (.un r x p)) (m : p.concl z ≠ none) :
    z ≠ i₀ r::x ∧ z ≠ i₁ r::x := by
  have k : (MPT.un r x p).concl z ≠ none := by
    have e : z ≠ x := by rintro rfl; exact m h.1.2.2
    simp only [MPT.concl]; rwa [unOp_of_ne _ _ e n]
  exact ⟨fun e => k (e ▸ h.child_none h.un_seq _),fun e => k (e ▸ h.child_none h.un_seq _)⟩

/-- Active roots are roots. -/
lemma roots (h : p.WF) {s : Set Addr} (e : M.sem.eval p s) : ∀ z ∈ s, p.concl z ≠ none := by
  induction p generalizing s with
  | ax a b n =>
    intro z m
    rcases M.sub e m with rfl | rfl <;> simp [MPT.concl,axOp]
    split_ifs <;> simp
  | star | mix => exact e.elim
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

def equi : M.sem.Equivariant where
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

/-- What each scheme needs. The remaining schemes hold for every choice. -/
structure Laws (out : Nm → Prop) : Prop where
  kk : ∀ o, M.con False False o ↔ ¬ o
  dead : ∀ x y s, M.leaf x y s ∧ x ∉ s ↔ s = ∅
  flip : ¬ out .flip → ∀ x y s, M.leaf x y s ∧ y ∉ s ↔ s = ∅
  comm : ∀ a b o, M.on .ctr a b o → M.on .ctr b a o
  assoc : ∀ a b c m o, M.on .ctr a b m → M.on .ctr m c o → ∃ k, M.on .ctr b c k ∧ M.on .ctr a k o
  o2a : ¬ out .o2a → ∀ b o, M.on .ctr False b o ↔ (o ↔ b)
  o2b : ¬ out .o2b → ∀ b o, M.on .ctr b False o ↔ (o ↔ b)
  o3a : ¬ out .o3a → ∀ B b o, M.on .or₂ False b o ↔ M.on (.or₁ B) False b o
  o3b : ¬ out .o3b → ∀ B b o, M.on .or₂ b False o ↔ M.on (.or₀ B) b False o
  o3c : ¬ out .o3c → ∀ B o, M.on (.or₀ B) False False o ↔ ¬ o
  o3d : ¬ out .o3d → ∀ B o, M.on (.or₁ B) False False o ↔ ¬ o
  m2un_or0 : ¬ out .m2un_or0 → ∀ B a, (M.on (.or₀ B) a False False → ¬ a) ∧
    ∀ o, M.on (.or₀ B) False False o → ¬ o
  m2un_or1 : ¬ out .m2un_or1 → ∀ B b, (M.on (.or₁ B) False b False → ¬ b) ∧
    ∀ o, M.on (.or₁ B) False False o → ¬ o
  m2un_or2 : ¬ out .m2un_or2 → ∀ a b, (M.on .or₂ a b False → ¬ a ∧ ¬ b) ∧
    ∀ o, M.on .or₂ False False o → ¬ o
  m2un_ctr : ¬ out .m2un_ctr → ∀ a b, (M.on .ctr a b False → ¬ a ∧ ¬ b) ∧
    ∀ o, M.on .ctr False False o → ¬ o
  m2and : ¬ out .m2and → ∀ a b, M.con a b False → ¬ a ∧ ¬ b
  right : ¬ out .m1R ∨ ¬ out .m6R → ∀ b o, M.con False b o → ¬ b
  left : ¬ out .m1L ∨ ¬ out .m6L → ∀ a o, M.con a False o → ¬ a

/-! ## The laws -/

variable {M} {G : Formula → Prop} {out : Nm → Prop}

lemma eval_un {s : Set Addr} : M.sem.eval (.un r x p) s ↔ ∃ u, M.sem.eval p u ∧
    ∃ o : Prop, M.on r (i₀ r::x ∈ u) (i₁ r::x ∈ u) o ∧ s = unS r x u o := Iff.rfl
lemma eval_and {s : Set Addr} : M.sem.eval (.and x p q) s ↔ ∃ u v, M.sem.eval p u ∧
    M.sem.eval q v ∧ ∃ o : Prop, M.con (0::x ∈ u) (1::x ∈ v) o ∧ s = andS x u v o := Iff.rfl
lemma eval_wk {s : Set Addr} : M.sem.eval (.wk x A p) s ↔ M.sem.eval p s := by
  constructor
  · rintro ⟨u,h,rfl⟩; exact h
  · exact fun h => ⟨s,h,rfl⟩
lemma eval_mark {s : Set Addr} : M.sem.eval (.mark x p) s ↔ M.sem.eval p s ∧ x ∉ s := by
  constructor
  · rintro ⟨u,h,rfl,k⟩; exact ⟨h,k⟩
  · exact fun h => ⟨s,h.1,rfl,h.2⟩
lemma eval_ax {n : ℕ} {s : Set Addr} : M.sem.eval (.ax x y n) s ↔ M.leaf x y s := Iff.rfl

lemma absent (h : p.WF) (e : p.concl x = none) {s : Set Addr} (k : M.sem.eval p s) : x ∉ s :=
  fun m => M.roots h k x m e

lemma eval_dax (L : M.Laws out) {n : ℕ} {s : Set Addr} : M.sem.eval (dax x y n) s ↔ s = ∅ := by
  rw [dax,eval_mark,eval_ax,L.dead]

/-- The states of a proof whose unused copy is dropped. -/
lemma eval_drop {c : ℕ} (h : MGood p) (k : Sole p.concl x c) (hx : p.concl x = none)
    {s : Set Addr} : M.sem.eval (p.readdress (dropCopy x c)) s ↔ ∃ u, M.sem.eval p u ∧
      ∀ z, z ∈ s ↔ (z = x ∧ c::x ∈ u) ∨ (z ≠ x ∧ z ≠ c::x ∧ z ∈ u) := by
  obtain ⟨τ,a,e,m,o⟩ := drop_equiv h k
  have key {u : Set Addr} (hu : M.sem.eval p u) (z : Addr) :
      τ.symm z ∈ u ↔ (z = x ∧ c::x ∈ u) ∨ (z ≠ x ∧ z ≠ c::x ∧ z ∈ u) := by
    by_cases f : z = x
    · subst f
      rw [show τ.symm z = c::z from by rw [Equiv.symm_apply_eq,m]]
      simp
    constructor
    · intro w
      have n : τ.symm z ≠ c::x := fun e => f (by rw [← m,← e,Equiv.apply_symm_apply])
      have g := o _ (M.roots h.1 hu _ w) n
      rw [Equiv.apply_symm_apply] at g
      exact .inr ⟨f,fun e => n (g ▸ e),g ▸ w⟩
    · rintro (⟨e,-⟩ | ⟨-,n,w⟩)
      · exact (f e).elim
      rwa [show τ.symm z = z from by rw [Equiv.symm_apply_eq,o z (M.roots h.1 hu z w) n]]
  rw [e]
  constructor
  · intro w
    have b : M.equi.act τ (M.equi.act τ.symm s) = s := M.equi.symm τ s
    rw [← b,M.equi.eval a] at w
    refine ⟨_,w,fun z => ?_⟩
    rw [← key w z]
    change z ∈ s ↔ τ.symm.symm (τ.symm z) ∈ s
    simp
  · rintro ⟨u,w,l⟩
    have : s = M.equi.act τ u := by
      ext z; rw [l z,← key w z]; rfl
    rw [this]; exact (M.equi.eval a).mpr w

lemma eval_K {s : Set Addr} (L : M.Laws out) (h : MGood (K x A B p q)) :
    M.sem.eval (K x A B p q) s ↔ ∃ u v, M.sem.eval p u ∧ M.sem.eval q v ∧ s = u ∪ v := by
  have a := h.ofK
  have fresh {t : MPT} {w : Set Addr} (g : t.WF) (e : M.sem.eval t w)
      (d : ∀ z, t.concl z ≠ none → (MPT.mix p q).concl z ≠ none) :
      x ∉ w ∧ 0::x ∉ w ∧ 1::x ∉ w := by
    have i := a.apart
    exact ⟨fun m => (i x (d _ (M.roots g e _ m))).ne rfl,
      fun m => (i _ (d _ (M.roots g e _ m))).1 (List.suffix_cons _ _),
      fun m => (i _ (d _ (M.roots g e _ m))).1 (List.suffix_cons _ _)⟩
  have key {u v : Set Addr} (hu : M.sem.eval p u) (hv : M.sem.eval q v) :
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

end Act

end PWS.LKStar.Syn.Need
