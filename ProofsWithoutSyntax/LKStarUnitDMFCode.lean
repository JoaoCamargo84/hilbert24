import ProofsWithoutSyntax.LKStarUnitDF

/-! # Marked local paths without Mix

The two equations below are single edges. Their marked derivation
may pass through Mix. That interpretation is used only for soundness.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

@[simp] lemma mMixes_addr (σ : Addr → Addr) (p : MPT) :
    mMixes (p.readdress σ) = mMixes p := by
  induction p <;> simp [MPT.readdress, mMixes, *]

@[simp] lemma mAnds_addr (σ : Addr → Addr) (p : MPT) :
    mAnds (p.readdress σ) = mAnds p := by
  induction p <;> simp [MPT.readdress, mAnds, *]

@[simp] lemma mMixes_marks (l : List Addr) (p : MPT) : mMixes (marks l p) = mMixes p := by
  induction l <;> simp [marks, mMixes, *]

@[simp] lemma mAnds_marks (l : List Addr) (p : MPT) : mAnds (marks l p) = mAnds p := by
  induction l <;> simp [marks, mAnds, *]

lemma Rotation.counts (a : Rotation p q) : mMixes p = mMixes q ∧ mAnds p = mAnds q := by
  cases a <;> constructor <;> simp only [mMixes, mAnds, mMixes_addr, mAnds_addr] <;> omega

lemma Context.counts (C : Context) :
    mMixes (C.plug p) = mMixes (C.plug .star) + mMixes p ∧
    mAnds (C.plug p) = mAnds (C.plug .star) + mAnds p := by
  induction C <;> simp only [Context.plug, mMixes, mAnds] <;> omega

theorem Step.ands {b : Bool} (e : Step b p q) (a : mMixes p = 0) (d : mMixes q = 0) :
    mAnds p = mAnds q := by
  induction e with
  | localRule m _ =>
    cases m <;> simp only [mMixes, mAnds, mAnds_marks, mAnds_addr, axPad] at * <;> omega
  | perm m => exact m.counts.2
  | @ctx _ p q C _ ih =>
    obtain ⟨l,r⟩ := C.counts (p := p)
    obtain ⟨k,s⟩ := C.counts (p := q)
    rw [r,s,ih (by omega) (by omega)]

def OldPath (Γ : ASeq) : MPT → MPT → Prop :=
  PathIn (fun a => MProves a Γ ∧ mMixes a = 0) (Step true)

theorem oldPath_ands (e : OldPath Γ p q) : mAnds p = mAnds q := by
  let V := fun a => MProves a Γ ∧ mMixes a = 0
  suffices ∀ a b : Subtype V, Relation.EqvGen (fun a b : Subtype V => Step true a.val b.val)
      a b → mAnds a.val = mAnds b.val by
    obtain ⟨_,_,h⟩ := e
    exact this _ _ h
  intro a b h
  induction h with
  | rel a b m => exact Step.ands m a.property.2 b.property.2
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- A conjunction with both principal inputs weakened. -/
def K (x : Addr) (A B : Formula) (p q : MPT) : MPT :=
  .and x (.wk (0::x) A p) (.wk (1::x) B q)

inductive MFStep : MPT → MPT → Prop where
  | old {p q : MPT} : Step true p q → MFStep p q
  | left {x : Addr} {A B : Formula} {p : MPT} : MGood (K x A B .star p) →
      MFStep (K x A B .star p) (.wk x (.conj A B) p)
  | right {x : Addr} {A B : Formula} {p : MPT} : MGood (K x A B p .star) →
      MFStep (K x A B p .star) (.wk x (.conj A B) p)
  | ctx {p q : MPT} (C : Context) : MFStep p q → MFStep (C.plug p) (C.plug q)

def MFPath (Γ : ASeq) : MPT → MPT → Prop :=
  PathIn (fun a => MProves a Γ ∧ mMixes a = 0) MFStep

theorem MFStep.sound (e : MFStep p q) : MarkedEq p q := by
  induction e with
  | old a => exact Steps.one a
  | left h => exact ((Travel.single .o4).trans (Travel.single .m5L).wk h).promote
  | right h => exact ((Travel.single .o4).trans (Travel.single .m5R).wk h).promote
  | ctx C _ i => exact i.ctx C

theorem MFPath.sound (e : MFPath Γ p q) : MarkedEq p q := by
  have a := PathIn.forget e
  clear e
  induction a with
  | rel _ _ h => exact h.sound
  | refl => exact Steps.refl _
  | symm _ _ _ i => exact Steps.symm i
  | trans _ _ _ _ _ i j => exact Steps.trans i j

/-- An auxiliary closure for composing local calculations under contexts.
Each edge has equal Mix counts. A single good starting vertex supplies
the fixed sequent and Mix count at every vertex of the calculation. -/
def Walk : MPT → MPT → Prop :=
  Relation.EqvGen (fun a b => MFStep a b ∧ mMixes a = mMixes b)

namespace Walk

lemma one (e : MFStep p q) (c : mMixes p = mMixes q) : Walk p q := .rel _ _ ⟨e,c⟩
lemma refl (p : MPT) : Walk p p := Relation.EqvGen.refl _
lemma symm (e : Walk p q) : Walk q p := Relation.EqvGen.symm _ _ e
lemma trans (e : Walk p q) (a : Walk q t) : Walk p t := Relation.EqvGen.trans _ _ _ e a

lemma sound (e : Walk p q) : MarkedEq p q := by
  induction e with
  | rel _ _ h => exact h.1.sound
  | refl => exact Steps.refl _
  | symm _ _ _ i => exact Steps.symm i
  | trans _ _ _ _ _ i j => exact Steps.trans i j

lemma good (e : Walk p q) (h : MGood p) : MGood q := e.sound.good h
lemma concl (e : Walk p q) : p.concl = q.concl := e.sound.structural.2

lemma path (e : Walk p q) (h : MProves p Γ) (m : mMixes p = 0) : MFPath Γ p q := by
  have a := PathIn.of_eqvGen (ok := fun u => MProves u Γ ∧ mMixes u = 0) e (by
    rintro a b ⟨s,c⟩
    obtain ⟨w,l⟩ := s.sound.structural
    simp only [MProves, w, l, c]) ⟨h,m⟩
  exact a.map id (fun _ x => x) (fun k => k.1)

lemma ctx (C : Context) (e : Walk p q) : Walk (C.plug p) (C.plug q) := by
  induction e with
  | rel a b m =>
    exact one (.ctx C m.1) (by rw [(C.counts (p:=a)).1,(C.counts (p:=b)).1,m.2])
  | refl => exact refl _
  | symm _ _ _ i => exact symm i
  | trans _ _ _ _ _ i j => exact trans i j

lemma wk (e : Walk p q) : Walk (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : Walk p q) : Walk (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : Walk p q) : Walk (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : Walk p q) : Walk (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : Walk p q) : Walk (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma kL (e : Walk p q) : Walk (K x A B p t) (K x A B q t) := e.wk.andL
lemma kR (e : Walk p q) : Walk (K x A B t p) (K x A B t q) := e.wk.andR
lemma perm (a : Rotation p q) : Walk p q := one (.old (.perm a)) a.counts.1
lemma rule (a : Rule p q) (h : MGood p) (c : mMixes p = mMixes q := by rfl) :
    Walk p q := one (.old (.localRule a h)) c

end Walk

/-- Calculations requiring just well-formedness of the displayed source. -/
def Route (p q : MPT) := MGood p → Walk p q

lemma Route.trans (e : Route p q) (a : Route q t) : Route p t :=
  fun h => (e h).trans (a ((e h).good h))
lemma Route.ctx (C : Context) (e : Route p q) : Route (C.plug p) (C.plug q) :=
  fun h => (e (Context.good h)).ctx C
lemma Route.wk (e : Route p q) : Route (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma Route.un (e : Route p q) : Route (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma Route.andL (e : Route p q) : Route (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma Route.andR (e : Route p q) : Route (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma Route.kL (e : Route p q) : Route (K x A B p t) (K x A B q t) := e.wk.andL
lemma Route.kR (e : Route p q) : Route (K x A B t p) (K x A B t q) := e.wk.andR
lemma Route.rule (a : Rule p q) (c : mMixes p = mMixes q := by rfl) :
    Route p q := fun h => Walk.rule a h c
lemma Route.perm (e : MGood p → Rotation p q) : Route p q := fun h => Walk.perm (e h)
lemma Route.left : Route (K x A B .star p) (.wk x (.conj A B) p) :=
  fun h => Walk.one (.left h) (by simp [K, mMixes])
lemma Route.right : Route (K x A B p .star) (.wk x (.conj A B) p) :=
  fun h => Walk.one (.right h) (by simp [K, mMixes])

end PWS.LKStar.Units.Structural.Weak.Marked
end

/-! # Calculations at independent addresses

The structural lemmas allow weakening to enter a specified branch,
including marked branches. No rule is added for that direction.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}


def Apart (x : Addr) (Γ : ASeq) : Prop := ∀ y, Γ y ≠ none → Indep x y

lemma apart_none (a : Apart x Γ) : Γ x = none := by
  by_contra n
  exact (a x n).ne rfl

lemma roots_indep (h : Incomp Γ) (a : Γ x ≠ none) (b : Γ y ≠ none) (n : x ≠ y) :
    Indep x y := ⟨fun e => n (h x y a b e), fun e => n (h y x b a e).symm⟩

lemma deeper (e : Indep x y) (a : x <:+ z) : Indep z y := by
  refine ⟨fun h => e.1 (a.trans h), fun h => ?_⟩
  exact (List.suffix_or_suffix_of_suffix a h).elim e.1 e.2

lemma deeperR (e : Indep x y) (d : ℕ) : Indep x (d::y) :=
  (deeper e.symm (List.suffix_cons _ _)).symm

lemma siblings {i j : ℕ} (n : i ≠ j) (x : Addr) : Indep (i::x) (j::x) :=
  ⟨fun h => n (List.cons.inj (h.eq_of_length rfl)).1,
   fun h => n (List.cons.inj (h.eq_of_length rfl)).1.symm⟩

lemma MGood.wk_self (_h : MGood (.wk x A p)) : (MPT.wk x A p).concl x ≠ none := by
  simp [MPT.concl,addRoot]

lemma MGood.apart (h : MGood (.wk x A p)) : Apart x p.concl := by
  intro y b
  have n : y ≠ x := by rintro rfl; exact b h.1.2
  exact roots_indep h.2 h.wk_self (by simp [MPT.concl,addRoot,n,b]) n.symm

lemma MGood.add (h : MGood p) (a : Apart x p.concl) : MGood (.wk x A p) := by
  refine ⟨⟨h.1,apart_none a⟩,?_⟩
  intro y z b c l
  by_cases ny : y = x
  · subst y
    by_cases nz : z = x
    · exact nz.symm
    exact ((a z (by simpa [MPT.concl,addRoot,nz] using c)).1 l).elim
  by_cases nz : z = x
  · subst z
    exact ((a y (by simpa [MPT.concl,addRoot,ny] using b)).2 l).elim
  exact h.2 y z (by simpa [MPT.concl,addRoot,ny] using b)
    (by simpa [MPT.concl,addRoot,nz] using c) l

lemma MGood.build (h : MGood p) (w : q.WF) (e : q.concl = p.concl) : MGood q :=
  ⟨w, e.symm ▸ h.2⟩

lemma goodK (h : MGood (.wk x (.conj A B) (.mix p q))) : MGood (K x A B p q) := by
  have nx := h.1.2
  have n0 := h.child_none h.wk_self 0
  have n1 := h.child_none h.wk_self 1
  simp only [MPT.concl,addRoot,cons_ne_self,ite_false,mixOp,Option.or_eq_none_iff] at nx n0 n1
  refine h.build ?_ ?_
  · refine ⟨⟨h.wk.1.1,n0.1⟩,⟨h.wk.1.2.1,n1.2⟩,by simp [MPT.concl,addRoot],
      by simp [MPT.concl,addRoot],by simp [MPT.concl,addRoot,nx.1],
      by simp [MPT.concl,addRoot,nx.2],?_⟩
    intro z
    by_cases l : z = 0::x
    · exact .inr (by simp [MPT.concl,addRoot,l,n0.2])
    by_cases b : z = 1::x
    · exact .inl (by simp [MPT.concl,addRoot,b,n1.1])
    simpa [MPT.concl,addRoot,l,b] using h.wk.1.2.2 z
  funext z
  by_cases l : z = 0::x
  · simp [K,MPT.concl,addRoot,l,mixOp,n0]
  by_cases b : z = 1::x
  · simp [K,MPT.concl,addRoot,b,mixOp,n1]
  simp [K,MPT.concl,addRoot,andSeq,andV,andOp,mixOp,l,b]

lemma MGood.ofK (h : MGood (K x A B p q)) : MGood (.wk x (.conj A B) (.mix p q)) :=
  (Travel.single .o4 h).good h

lemma Route.expandL : Route (.wk x (.conj A B) p) (K x A B .star p) := by
  intro h
  apply Walk.symm
  apply Route.left
  exact goodK (h.build ⟨⟨trivial,h.wk.1,fun _ => .inl rfl⟩,h.1.2⟩ rfl)

lemma Route.expandR : Route (.wk x (.conj A B) p) (K x A B p .star) := by
  intro h
  apply Walk.symm
  apply Route.right
  have e : (MPT.mix p .star).concl = p.concl := by
    funext z; simp [MPT.concl,mixOp]
  exact goodK (h.build ⟨⟨h.wk.1,trivial,fun _ => .inr rfl⟩,by rw [e]; exact h.1.2⟩
    (by simp only [MPT.concl] at e ⊢; rw [e]))

lemma Route.intoL (d : Indep y x) :
    Route (.wk y A (.and x p q)) (.and x (.wk y A p) q) := by
  intro h
  obtain ⟨l,b,c,e,f,_,_⟩ := h.wk.and_facts
  have n := h.1.2
  rw [and_concl_of_ne d.ne (d.ne_cons 0) (d.ne_cons 1),Option.or_eq_none_iff] at n
  apply Walk.symm
  apply Walk.rule (.wandL (d.ne_cons 0))
  refine h.build ⟨⟨h.wk.1.1,n.1⟩,h.wk.1.2.1,?_,b,?_,e,?_⟩ ?_
  · simp [MPT.concl,addRoot,(d.ne_cons 0).symm,l]
  · simp [MPT.concl,addRoot,d.ne.symm,c]
  · intro z
    by_cases k : z = y
    · exact .inr (k ▸ n.2)
    simpa [MPT.concl,addRoot,k] using f z
  funext z
  by_cases k : z = y
  · simp [MPT.concl,addRoot,andOp,k,d.ne,d.ne_cons]
  simp [MPT.concl,addRoot,andSeq,andV,andOp,k,(d.ne_cons 0).symm]

lemma Route.intoR (d : Indep y x) :
    Route (.wk y B (.and x p q)) (.and x p (.wk y B q)) := by
  intro h
  obtain ⟨l,b,c,e,f,_,_⟩ := h.wk.and_facts
  have n := h.1.2
  rw [and_concl_of_ne d.ne (d.ne_cons 0) (d.ne_cons 1),Option.or_eq_none_iff] at n
  apply Walk.symm
  apply Walk.rule (.wandR (d.ne_cons 1))
  refine h.build ⟨h.wk.1.1,⟨h.wk.1.2.1,n.2⟩,l,?_,c,?_,?_⟩ ?_
  · simp [MPT.concl,addRoot,(d.ne_cons 1).symm,b]
  · simp [MPT.concl,addRoot,d.ne.symm,e]
  · intro z
    by_cases k : z = y
    · exact .inl (k ▸ n.1)
    simpa [MPT.concl,addRoot,k] using f z
  funext z
  by_cases k : z = y
  · simp [MPT.concl,addRoot,andOp,k,d.ne,d.ne_cons,n.1]
  simp [MPT.concl,addRoot,andSeq,andV,andOp,k,(d.ne_cons 1).symm]

lemma Route.intoUn (d : Indep y x) :
    Route (.wk y A (.un r x p)) (.un r x (.wk y A p)) := by
  intro h
  have n := h.1.2
  simp only [MPT.concl,unOp_of_ne _ _ d.ne (d.not_mem_inputs r)] at n
  have c := r.seq_congr (x:=x) (Γ:=(MPT.wk y A p).concl) (Γ':=p.concl)
    (fun i _ => by simp [MPT.concl,addRoot,(d.ne_cons i).symm])
  apply Walk.symm
  apply Walk.rule (.wun (d.not_mem_inputs r))
  refine h.build ⟨⟨h.wk.1.1,n⟩,by rw [c]; exact h.wk.1.2.1,
    by simp [MPT.concl,addRoot,d.ne.symm,h.wk.1.2.2]⟩ ?_
  funext z
  simp only [MPT.concl] at c ⊢
  rw [c]
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ d.ne (d.not_mem_inputs r)]; simp [addRoot]
  simp [addRoot,unOp,k]

lemma Route.kwL (d : Indep y x) :
    Route (K x A B (.wk y D p) q) (.wk y D (K x A B p q)) :=
  (Route.rule .ww).andL.trans (Route.rule (.wandL (d.ne_cons 0)))

lemma Route.kwR (d : Indep y x) :
    Route (K x A B p (.wk y D q)) (.wk y D (K x A B p q)) :=
  (Route.rule .ww).andR.trans (Route.rule (.wandR (d.ne_cons 1)))

lemma Route.pushKL (d : Indep y x) :
    Route (.wk y D (K x A B p q)) (K x A B (.wk y D p) q) :=
  (Route.intoL d).trans (Route.rule .ww).andL

lemma Route.pushKR (d : Indep y x) :
    Route (.wk y D (K x A B p q)) (K x A B p (.wk y D q)) :=
  (Route.intoR d).trans (Route.rule .ww).andR

lemma Route.kuL (d : Indep x y) :
    Route (K x A B (.un r y p) q) (.un r y (K x A B p q)) :=
  (Route.intoUn (deeper d (List.suffix_cons 0 _))).andL.trans (Route.perm (.andL d))

lemma Route.kuR (d : Indep x y) :
    Route (K x A B p (.un r y q)) (.un r y (K x A B p q)) :=
  (Route.intoUn (deeper d (List.suffix_cons 1 _))).andR.trans (Route.perm (.andR d))

lemma Route.ma00 (d : Indep x y) :
    Route (K x A B (.and y p q) t) (.and y (K x A B p t) q) :=
  (Route.intoL (deeper d (List.suffix_cons 0 _))).andL.trans
    (Route.perm (.aa00 d (by simp [MPT.concl,addRoot])))

lemma Route.ma01 (d : Indep x y) :
    Route (K x A B (.and y p q) t) (.and y p (K x A B q t)) :=
  (Route.intoR (deeper d (List.suffix_cons 0 _))).andL.trans
    (Route.perm (.aa01 d (by simp [MPT.concl,addRoot])))

lemma Route.ma10 (d : Indep x y) :
    Route (K x A B t (.and y p q)) (.and y (K x A B t p) q) :=
  (Route.intoL (deeper d (List.suffix_cons 1 _))).andR.trans
    (Route.perm (.aa10 d (by simp [MPT.concl,addRoot])))

lemma Route.ma11 (d : Indep x y) :
    Route (K x A B t (.and y p q)) (.and y p (K x A B t q)) :=
  (Route.intoR (deeper d (List.suffix_cons 1 _))).andR.trans
    (Route.perm (.aa11 d (by simp [MPT.concl,addRoot])))

lemma Route.kk00 (d : Indep x y) :
    Route (K x A B (K y D E p q) t) (K y D E (K x A B p t) q) :=
  (Route.ma00 d).trans (Route.kwL (deeper d.symm (List.suffix_cons 0 _))).andL

lemma Route.kk01 (d : Indep x y) :
    Route (K x A B (K y D E p q) t) (K y D E p (K x A B q t)) :=
  (Route.ma01 d).trans (Route.kwL (deeper d.symm (List.suffix_cons 1 _))).andR

/-- O4 with the Mix replaced by a conjunction of arbitrary type. -/
theorem Route.exchange (d : Indep x y) :
    Route (.wk x (.conj A B) (K y D E p q)) (.wk y (.conj D E) (K x A B p q)) :=
  (Route.pushKL d).trans (Route.expandR.kL.trans ((Route.kk01 d.symm).trans
    (Route.left.kR.trans (Route.kwR d.symm))))


lemma Apart.down (a : Apart x Γ) (d : ℕ) : Apart (d::x) Γ :=
  fun y b => deeper (a y b) (List.suffix_cons d _)

lemma Apart.wk (a : Apart x p.concl) (d : Indep x y) :
    Apart x (MPT.wk y A p).concl := by
  intro z b
  by_cases k : z = y
  · exact k ▸ d
  exact a z (by simpa [MPT.concl,addRoot,k] using b)

lemma Apart.un (a : Apart x (MPT.un r y p).concl) (h : MGood (.un r y p)) :
    Apart x p.concl := by
  intro z b
  by_cases m : z ∈ Inputs r y
  · obtain ⟨d,_,rfl⟩ := mem_inputs.mp m
    exact deeperR (a _ h.un_seq) d
  exact a z (wconcl_un_ne_none_of b m h.1.2.2)

lemma Apart.and (a : Apart x (MPT.and y p q).concl) (h : MGood (.and y p q)) :
    Apart x p.concl ∧ Apart x q.concl := by
  have aux (z) (b : p.concl z ≠ none ∨ q.concl z ≠ none) : Indep x z := by
    by_cases k : z = y
    · exact k ▸ a _ h.and_self
    by_cases l : z = 0::y
    · exact l ▸ deeperR (a _ h.and_self) 0
    by_cases r : z = 1::y
    · exact r ▸ deeperR (a _ h.and_self) 1
    apply a
    rw [and_concl_of_ne k l r,ne_eq,Option.or_eq_none_iff]
    tauto
  exact ⟨fun z b => aux z (.inl b),fun z b => aux z (.inr b)⟩

lemma Apart.parent (a : Apart x (MPT.wk y A p).concl) : Apart x p.concl := by
  intro z b
  apply a
  by_cases k : z = y <;> simp [MPT.concl,addRoot,k,b]

lemma Apart.occ (a : Apart x p.concl) (h : p.WF) (o : p.Occurs y) : Indep x y := by
  obtain ⟨z,b,c⟩ := MPT.exists_root h o
  exact (deeper (a z b).symm c).symm

lemma fixed_outside {σ : Addr → Addr} (h : MGood p) (a : Apart x p.concl)
    (d : ∀ y, Indep x y → σ y = y) : p.readdress σ = p := by
  have i : p.readdress id = p := by
    clear h a
    induction p <;> simp [MPT.readdress, *]
  refine Eq.trans ?_ i
  apply readdress_congr h.1 _ (fun _ _ _ => rfl) (fun z b => d z (a z b))
  intro y o j
  have w := a.occ h.1 (MPT.occurs_of_principals o)
  rw [d _ (deeperR w j),d _ w]

lemma dropK {c : ℕ} (h : MGood (K x A B p q)) :
    (K (c::x) A B p q).readdress (dropCopy x c) = K x A B p q := by
  have w := h.ofK
  have ep := fixed_outside w.wk.mix.1 (x:=x)
    (fun _ b => w.apart _ (mix_ne_none_left b)) (σ:=dropCopy x c) (fun _ d => drop_out d.1)
  have eq := fixed_outside w.wk.mix.2 (x:=x)
    (fun _ b => w.apart _ (mix_ne_none_right b)) (σ:=dropCopy x c) (fun _ d => drop_out d.1)
  simp only [K,MPT.readdress,ep,eq]
  rw [show dropCopy x c (c::x) = x from drop_append x c [],
      show dropCopy x c (0::c::x) = 0::x from drop_append x c [0],
      show dropCopy x c (1::c::x) = 1::x from drop_append x c [1]]

lemma double_good (h : MGood (.wk x (.conj A B) p)) :
    MGood (.un .ctr x (.wk (2::x) (.conj A B) (.wk (3::x) (.conj A B) p))) := by
  have a := h.apart
  have w := (h.wk.add (A:=.conj A B) (a.down 3)).add (A:=.conj A B)
    ((a.down 2).wk (siblings (by decide) x))
  refine h.build ⟨w.1,by simp [URule.seq,MPT.concl,addRoot,contractible],
    by simp [MPT.concl,addRoot,h.1.2]⟩ ?_
  funext z
  by_cases l : z = 2::x
  · simp [MPT.concl,addRoot,l,unOp,URule.digits,apart_none (a.down 2)]
  by_cases k : z = 3::x
  · simp [MPT.concl,addRoot,k,unOp,URule.digits,apart_none (a.down 3)]
  simp [MPT.concl,addRoot,unOp,URule.seq,URule.digits,contractible,l,k]

/-- Add an unused copy, transporting the whole original conjunction. -/
lemma splitK : Route (K x A B p q)
    (.un .ctr x (.wk (2::x) (.conj A B) (K (3::x) A B p q))) := by
  intro h
  have a := double_good h.ofK
  have b := goodK a.un.wk
  have w := ((Travel.single .o4 b).wk.un).symm.good a
  have e := Walk.rule (.o2 (c:=3) (.inl ⟨rfl,rfl⟩)) w (by simp [mMixes])
  rw [← dropK (c:=3) h]
  exact e.symm

/-- Commutativity of the simulated Mix. The contraction is temporary.
The two copies have independent principal addresses. -/
theorem swapK : Route (K x A B p q) (K x A B q p) := by
  intro h
  have g := goodK ((Steps.one (Step.perm (.mixComm h.ofK.wk))).wk.good h.ofK)
  have d : Indep (2::x) (3::x) := siblings (by decide) _
  suffices s : Route (K x A B p q) (K x A B q p) from s h
  apply splitK.trans
  apply (Route.pushKL d).un.trans
  apply Route.expandL.kL.un.trans
  apply (Route.kk00 d.symm).un.trans
  apply Route.left.kL.un.trans
  apply (Route.kwL d.symm).un.trans
  intro v
  rw [← dropK (c:=2) g]
  exact Walk.rule (.o2 (.inr ⟨rfl,rfl⟩)) v (by simp [mMixes])

end PWS.LKStar.Units.Structural.Weak.Marked
end

/-! # Assigning auxiliary occurrences to the Mix nodes

A code records the addresses in preorder. Its correctness below requires
pairwise independent addresses, all apart from the original conclusion.
The list can be permuted as the proof tree rotates.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

variable {l k j : List Addr}

def pad (A B : Formula) : List Addr → MPT → MPT
  | [], p => p
  | x::l, p => .wk x (.conj A B) (pad A B l p)

lemma pad_append : pad A B (l ++ k) p = pad A B l (pad A B k p) := by
  induction l <;> simp [pad, *]

lemma Walk.pad (e : Walk p q) (A B : Formula) (l : List Addr) :
    Walk (Marked.pad A B l p) (Marked.pad A B l q) := by
  induction l with
  | nil => exact e
  | cons _ _ ih => exact ih.wk

lemma perm_pad (a : l.Perm k) : Route (pad A B l p) (pad A B k p) := by
  induction a with
  | nil => exact fun _ => Walk.refl _
  | cons _ _ ih => exact ih.wk
  | swap => exact Route.rule .ww
  | trans _ _ i j => exact i.trans j

lemma pad_good (h : MGood (pad A B l p)) : MGood p := by
  induction l with
  | nil => exact h
  | cons _ _ i => exact i h.wk

lemma pad_live (h : p.concl x ≠ none) : (pad A B l p).concl x ≠ none := by
  induction l with
  | nil => exact h
  | cons z l i =>
    by_cases e : x = z <;> simp [pad,MPT.concl,addRoot,e,i]

lemma pad_mem (a : x ∈ l) : (pad A B l p).concl x ≠ none := by
  induction l with
  | nil => cases a
  | cons z l i =>
    by_cases e : x = z
    · simp [pad,MPT.concl,addRoot,e]
    simp [pad,MPT.concl,addRoot,e,i ((List.mem_cons.mp a).resolve_left e)]

lemma pad_not (a : x ∉ l) : (pad A B l p).concl x = p.concl x := by
  induction l with
  | nil => rfl
  | cons y l i =>
    simp only [List.mem_cons,not_or] at a
    simp [pad,MPT.concl,addRoot,a.1,i a.2]

structure Safe (Γ : ASeq) (l : List Addr) : Prop where
  pairs : l.Pairwise Indep
  apart : ∀ x ∈ l, Apart x Γ

namespace Safe

lemma nil : Safe Γ [] := ⟨.nil, by simp⟩

lemma perm (h : Safe Γ l) (d : l.Perm k) : Safe Γ k :=
  ⟨(d.pairwise_iff Indep.symm).mp h.pairs,
    fun x a => h.apart x (d.mem_iff.mpr a)⟩

lemma left (s : Safe Γ (l ++ k)) : Safe Γ l :=
  ⟨(List.pairwise_append.mp s.pairs).1,fun x a => s.apart x (List.mem_append_left k a)⟩

lemma right (s : Safe Γ (l ++ k)) : Safe Γ k :=
  ⟨(List.pairwise_append.mp s.pairs).2.1,fun x a => s.apart x (List.mem_append_right l a)⟩

lemma tail (s : Safe Γ (x::l)) : Safe Γ l :=
  ⟨(List.pairwise_cons.mp s.pairs).2,fun y a => s.apart y (List.mem_cons_of_mem x a)⟩

lemma head (s : Safe Γ (x::l)) : Apart x Γ := s.apart x (by simp)

lemma sep (s : Safe Γ (x::l)) : ∀ y ∈ l, Indep x y :=
  (List.pairwise_cons.mp s.pairs).1

lemma under {Δ : ASeq} (s : Safe Γ l) (m : ∀ x, Apart x Γ → Apart x Δ) : Safe Δ l :=
  ⟨s.pairs, fun x a => m x (s.apart x a)⟩

lemma un (s : Safe (MPT.un r y p).concl l) (h : MGood (.un r y p)) :
    Safe p.concl l := s.under (fun _ a => a.un h)
lemma wk (s : Safe (MPT.wk y D p).concl l) :
    Safe p.concl l := s.under (fun _ a => a.parent)
lemma andL (s : Safe (MPT.and y p q).concl l) (h : MGood (.and y p q)) :
    Safe p.concl l := s.under (fun _ a => (a.and h).1)
lemma andR (s : Safe (MPT.and y p q).concl l) (h : MGood (.and y p q)) :
    Safe q.concl l := s.under (fun _ a => (a.and h).2)
lemma mixL (s : Safe (MPT.mix p q).concl l) : Safe p.concl l :=
  s.under (fun _ a z m => a z (mix_ne_none_left m))
lemma mixR (s : Safe (MPT.mix p q).concl l) : Safe q.concl l :=
  s.under (fun _ a z m => a z (mix_ne_none_right m))

lemma good (s : Safe p.concl l) (h : MGood p) (A B : Formula) : MGood (pad A B l p) := by
  induction l with
  | nil => exact h
  | cons x l i =>
    apply (i s.tail).add
    intro y a
    by_cases m : y ∈ l
    · exact s.sep y m
    rw [pad_not m] at a
    exact s.head y a

end Safe

lemma safe_pad (h : MGood (pad A B l p)) : Safe p.concl l := by
  induction l with
  | nil => exact .nil
  | cons x l i =>
    have s := i h.wk
    exact ⟨List.pairwise_cons.mpr ⟨fun y a => h.apart y (pad_mem a),s.pairs⟩, by
      intro y m
      rcases List.mem_cons.mp m with rfl | a
      · exact fun z b => h.apart z (pad_live b)
      exact s.apart y a⟩

inductive Code (A B : Formula) : MPT → List Addr → MPT → Prop where
  | truth {x : Addr} : Code A B (.one x) [] (.one x)
  | ax {x y : Addr} {n : ℕ} : Code A B (.ax x y n) [] (.ax x y n)
  | star : Code A B .star [] .star
  | un {r : URule} {x : Addr} {p u : MPT} {l : List Addr} :
      Code A B p l u → Code A B (.un r x p) l (.un r x u)
  | mark {x : Addr} {p u : MPT} {l : List Addr} :
      Code A B p l u → Code A B (.mark x p) l (.mark x u)
  | wk {x : Addr} {D : Formula} {p u : MPT} {l : List Addr} :
      Code A B p l u → Code A B (.wk x D p) l (.wk x D u)
  | and {x : Addr} {p q u v : MPT} {l k : List Addr} :
      Code A B p l u → Code A B q k v → Code A B (.and x p q) (l++k) (.and x u v)
  | mix {x : Addr} {p q u v : MPT} {l k : List Addr} :
      Code A B p l u → Code A B q k v → Code A B (.mix p q) (x::(l++k)) (K x A B u v)

lemma Code.length (a : Code A B p l u) : l.length = mMixes p := by
  induction a <;> simp [mMixes, *]

lemma Code.empty (a : Code A B p l u) (m : mMixes p = 0) : l = [] ∧ u = p := by
  induction a <;> simp [mMixes] at m <;> simp_all

lemma Code.base (A B : Formula) (m : mMixes p = 0) : Code A B p [] p := by
  induction p with
  | star => exact .star
  | one => exact .truth
  | ax => exact .ax
  | wk _ _ _ i => exact .wk (i m)
  | mark _ _ i => exact .mark (i m)
  | un _ _ _ i => exact .un (i m)
  | and _ _ _ i j =>
    simp only [mMixes,Nat.add_eq_zero_iff] at m
    exact .and (i m.1) (j m.2)
  | mix => simp [mMixes] at m

lemma Code.noMix (a : Code A B p l u) : mMixes u = 0 := by
  induction a <;> simp [K,mMixes, *]

lemma Code.marks (a : Code A B p l u) (j : List Addr) :
    Code A B (Marked.marks j p) l (Marked.marks j u) := by
  induction j with
  | nil => exact a
  | cons _ _ i => exact .mark i

lemma Code.of_marks (a : Code A B (Marked.marks j p) l u) :
    ∃ v, Code A B p l v ∧ u = Marked.marks j v := by
  induction j generalizing u with
  | nil => exact ⟨_,a,rfl⟩
  | cons _ _ i =>
    cases a with
    | mark a =>
      obtain ⟨v,c,rfl⟩ := i a
      exact ⟨_,c,rfl⟩

/-- Insert all assignments into a proof. The unrestricted interpretation
is used here to establish structural facts about the resulting tree. -/
lemma enter_pads (C : Context) (h : MGood (pad A B l (C.plug p)))
    (e : ∀ {x : Addr} {t : MPT}, MGood (.wk x (.conj A B) (C.plug t)) →
      MarkedEq (.wk x (.conj A B) (C.plug t)) (C.plug (.wk x (.conj A B) t))) :
    MarkedEq (pad A B l (C.plug p)) (C.plug (pad A B l p)) := by
  induction l with
  | nil => exact Steps.refl _
  | cons x l i =>
    have a := (i h.wk).wk (x:=x) (A:=.conj A B)
    exact a.trans (e (a.good h))

lemma Route.intoMark (n : y ≠ x) :
    Route (.wk y A (.mark x p)) (.mark x (.wk y A p)) := by
  intro h
  have a : MGood (.mark x (.wk y A p)) :=
    ⟨⟨⟨h.wk.1.1,h.1.2⟩,by simp [MPT.concl,addRoot,n.symm,h.wk.1.2]⟩, h.2⟩
  exact (Walk.rule (.m2wk n.symm) a).symm

lemma enter_mixL (h : MGood (.wk x A (.mix p q))) :
    MarkedEq (.wk x A (.mix p q)) (.mix (.wk x A p) q) := by
  have k := h.1.2
  simp only [MPT.concl,mixOp,Option.or_eq_none_iff] at k
  apply Steps.symm
  apply Steps.one
  apply Step.localRule .wmixL
  refine h.build ⟨⟨h.wk.1.1,k.1⟩,h.wk.1.2.1,?_⟩ ?_
  · intro z
    by_cases m : z = x
    · exact .inr (m ▸ k.2)
    simpa [MPT.concl,addRoot,m] using h.wk.1.2.2 z
  funext z
  by_cases m : z = x <;> simp [MPT.concl,addRoot,mixOp,m]

lemma enter_mixR (h : MGood (.wk x A (.mix p q))) :
    MarkedEq (.wk x A (.mix p q)) (.mix p (.wk x A q)) := by
  have a := (Steps.one (Step.perm (.mixComm h.wk))).wk (x:=x) (A:=A)
  have b := a.trans (enter_mixL (a.good h))
  exact b.trans (Steps.one (.perm (.mixComm (b.good h))))

lemma Steps.pad {b : Bool} (e : Steps b p q) (A B : Formula) (l : List Addr) :
    Steps b (Marked.pad A B l p) (Marked.pad A B l q) := by
  induction l with
  | nil => exact e
  | cons _ _ i => exact i.wk

theorem Code.interpret (a : Code A B p l u) (h : MGood (pad A B l p)) :
    MarkedEq (pad A B l p) u := by
  induction a with
  | truth | ax | star => exact Steps.refl _
  | un m i =>
    have e := enter_pads (.un _ _ .hole) h
      (fun b => (Route.intoUn (b.apart _ b.wk.un_seq) b).sound)
    exact e.trans (i (e.good h).un).un
  | wk m i =>
    have e := enter_pads (.wk _ _ .hole) h (fun b => (Walk.rule .ww b).sound)
    exact e.trans (i (e.good h).wk).wk
  | mark m i =>
    have e := enter_pads (.mark _ .hole) h
      (fun b => (Route.intoMark (b.apart _ b.wk.1.2).ne b).sound)
    exact e.trans (i (e.good h).mark).mark
  | @and x p q u v l k _ _ i j =>
    rw [pad_append] at h ⊢
    have a := (enter_pads (.andR x p .hole) (pad_good (l:=l) h)
      (fun b => (Route.intoR (b.apart _ b.wk.and_self) b).sound)).pad A B l
    have b := a.trans (enter_pads (.andL x .hole _) (a.good h)
      (fun w => (Route.intoL (w.apart _ w.wk.and_self) w).sound))
    exact b.trans ((i (b.good h).and.1).andL.trans (j (b.good h).and.2).andR)
  | @mix x p q u v l k _ _ i j =>
    simp only [pad,pad_append] at h ⊢
    have a := (enter_pads (.mixR p .hole) (pad_good (l:=l) h.wk)
      (fun b => enter_mixR b)).pad A B l
    have b := a.trans (enter_pads (.mixL .hole _) (a.good h.wk) (fun w => enter_mixL w))
    have c := (b.trans ((i (b.good h.wk).mix.1).mixL.trans (j (b.good h.wk).mix.2).mixR)).wk
      (x:=x) (A:=.conj A B)
    exact c.trans (Steps.one (.localRule .o4 (goodK (c.good h)))).symm

lemma Code.good (a : Code A B p l u) (h : MGood p) (s : Safe p.concl l) : MGood u :=
  (a.interpret (s.good h A B)).good (s.good h A B)

lemma Code.live (a : Code A B p l u) (h : MGood p) (s : Safe p.concl l)
    (m : p.concl x ≠ none) : u.concl x ≠ none := by
  rw [← (a.interpret (s.good h A B)).structural.2]
  exact pad_live m

end PWS.LKStar.Units.Structural.Weak.Marked
end
