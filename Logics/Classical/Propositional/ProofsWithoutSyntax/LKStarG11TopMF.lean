import ProofsWithoutSyntax.LKStarG11TopCanon
import ProofsWithoutSyntax.LKStarUnitMFCanon

/-! # Mix-free paths without `∗` when `⊤` can be contracted: the moves

The coding of `LKStarFreeMF` with a fourth linear move, `absorbT`, which absorbs a dead truth
axiom in one premise of a conjunction with both principal inputs weakened. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked.FreeMF

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.Units.Structural.Weak.Marked.Free

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}
  {l k j : List Addr} {σ : Addr → Addr} {n m : ℕ}

/-- The rules without `∗` and three linear moves of a conjunction with both principal inputs
weakened. -/
inductive GStep : MPT → MPT → Prop where
  | free {p q : MPT} : FStep p q → GStep p q
  | exchange {x y : Addr} {A B D E : Formula} {p q : MPT} :
      MGood (.wk x (.conj A B) (K y D E p q)) →
      GStep (.wk x (.conj A B) (K y D E p q)) (.wk y (.conj D E) (K x A B p q))
  | swap {x : Addr} {A B : Formula} {p q : MPT} : MGood (K x A B p q) →
      GStep (K x A B p q) (K x A B q p)
  | absorb {x a b : Addr} {A B : Formula} {n : ℕ} {p : MPT} : MGood (K x A B (dax a b n) p) →
      GStep (K x A B (dax a b n) p)
        (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) p)))
  | absorbT {x a : Addr} {A B : Formula} {p : MPT} : MGood (K x A B (dt a) p) →
      GStep (K x A B (dt a) p) (.wk x (.conj A B) (.wk a .top p))
  | ctx {p q : MPT} (C : Context) : GStep p q → GStep (C.plug p) (C.plug q)

lemma law_of_eq (e : MGood p → MarkedEq p q) : Law p q := fun h =>
  ⟨((e h).good h).1,(e h).structural.2.symm,(e h).sound h⟩

theorem law_exchange : Law (.wk x (.conj A B) (K y D E p q)) (.wk y (.conj D E) (K x A B p q)) :=
  law_of_eq fun h => (Marked.Route.exchange (h.apart _ h.wk.and_self) h).sound

theorem law_swap : Law (K x A B p q) (K x A B q p) :=
  law_of_eq fun h => (Marked.swapK h).sound

theorem law_absorb {a b : Addr} : Law (K x A B (dax a b n) p)
    (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) p))) :=
  Law.trans (Rule.law .o4) (Law.wk (FRule.law .absorb))

theorem law_absorbT {a : Addr} : Law (K x A B (dt a) p)
    (.wk x (.conj A B) (.wk a .top p)) :=
  Law.trans (Rule.law .o4) (Law.wk (FRule.law .absorbT))

theorem GStep.law (s : GStep p q) : Law p q := by
  induction s with
  | free s => exact s.law
  | exchange => exact law_exchange
  | swap => exact law_swap
  | absorb => exact law_absorb
  | absorbT => exact law_absorbT
  | ctx C _ i => exact i.context C

lemma GStep.structural (s : GStep p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  have key {p q : MPT} (h : MGood p) (l : Law p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl :=
    ⟨iff_of_true h.1 (l h).1,(l h).2.1.symm⟩
  induction s with
  | free s => exact s.structural
  | exchange h => exact key h law_exchange
  | swap h => exact key h law_swap
  | absorb h => exact key h law_absorb
  | absorbT h => exact key h law_absorbT
  | ctx C _ i => exact ⟨plug_wf C i.2 i.1,plug_concl C i.2⟩

lemma GStep.starFree (s : GStep p q) : p.StarFree ↔ q.StarFree := by
  induction s with
  | free s => exact s.starFree
  | exchange | absorb | absorbT => simp [K,MPT.StarFree,dax,dt]
  | swap => simp only [K,MPT.StarFree]; exact And.comm
  | ctx C _ i => induction C <;> simp_all [Context.plug,MPT.StarFree]

/-- Local calculations with equal Mix counts. -/
def Walk : MPT → MPT → Prop :=
  Relation.EqvGen (fun a b => GStep a b ∧ mMixes a = mMixes b)

namespace Walk

lemma one (e : GStep p q) (c : mMixes p = mMixes q) : Walk p q := .rel _ _ ⟨e,c⟩
lemma refl (p : MPT) : Walk p p := Relation.EqvGen.refl _
lemma symm (e : Walk p q) : Walk q p := Relation.EqvGen.symm _ _ e
lemma trans (e : Walk p q) (a : Walk q t) : Walk p t := Relation.EqvGen.trans _ _ _ e a

lemma structural (e : Walk p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | rel _ _ h => exact h.1.structural
  | refl => exact ⟨Iff.rfl,rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm,i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩

lemma good (e : Walk p q) (h : MGood p) : MGood q :=
  ⟨e.structural.1.mp h.1,by rw [← e.structural.2]; exact h.2⟩
lemma concl (e : Walk p q) : p.concl = q.concl := e.structural.2

theorem sound (e : Walk p q) (h : MGood p) : Iso p q := by
  induction e with
  | rel _ _ s => exact (s.1.law h).2.2
  | refl => exact Iso.refl _
  | symm _ _ e i => exact (i (Walk.good (Walk.symm e) h)).symm
  | trans _ _ _ e _ i j => exact (i h).trans (j (Walk.good e h))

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
lemma perm (a : Rotation p q) : Walk p q := one (.free (.perm a)) a.counts.1
lemma rule (a : FRule p q) (h : MGood p) (c : mMixes p = mMixes q := by rfl) :
    Walk p q := one (.free (.rule a h)) c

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
lemma Route.rule (a : FRule p q) (c : mMixes p = mMixes q := by rfl) :
    Route p q := fun h => Walk.rule a h c
lemma Route.perm (e : MGood p → Rotation p q) : Route p q := fun h => Walk.perm (e h)

/-- O4 with the Mix replaced by a conjunction of arbitrary type. -/
theorem Route.exchange :
    Route (.wk x (.conj A B) (K y D E p q)) (.wk y (.conj D E) (K x A B p q)) :=
  fun h => Walk.one (.exchange h) rfl

/-- Commutativity of the simulated Mix. -/
theorem swapK : Route (K x A B p q) (K x A B q p) :=
  fun h => Walk.one (.swap h) (Nat.add_comm _ _)

theorem Route.absorb {a b : Addr} : Route (K x A B (dax a b n) p)
    (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) p))) :=
  fun h => Walk.one (.absorb h) (by simp [K,dax,mMixes])

theorem Route.absorbT {a : Addr} : Route (K x A B (dt a) p)
    (.wk x (.conj A B) (.wk a .top p)) :=
  fun h => Walk.one (.absorbT h) (by simp [K,dt,mMixes])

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

lemma Route.intoMark (n : y ≠ x) :
    Route (.wk y A (.mark x p)) (.mark x (.wk y A p)) := by
  intro h
  have a : MGood (.mark x (.wk y A p)) :=
    ⟨⟨⟨h.wk.1.1,h.1.2⟩,by simp [MPT.concl,addRoot,n.symm,h.wk.1.2]⟩, h.2⟩
  exact (Walk.rule (.m2wk n.symm) a).symm

end PWS.LKStar.Units.Structural.Weak.Marked.FreeMF
