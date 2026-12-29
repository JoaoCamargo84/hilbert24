import ProofsWithoutSyntax.LKStarMF

/-! # Calculations at independent addresses

The structural lemmas allow weakening to enter a specified branch,
including marked branches. No rule is added for that direction.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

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

end PWS.LKStar.Weak.Marked
