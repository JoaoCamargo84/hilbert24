import ProofsWithoutSyntax.LKStarG13UnitWalk
import ProofsWithoutSyntax.LKStarG13UnitBack

/-! # G13 A1, L3 and L4: repeated marks on a truth axiom

`idem₃`: with Mix, a path of `trimT` joins one mark and two marks on a truth axiom. The axiom
is contracted with a copy that `s_absorbT` introduces. The two copies are exchanged and the
first one is absorbed again.

`many₄`: without Mix this holds under a conjunction with both principal inputs weakened, which is
the place where it is needed. The premises of such a conjunction can be exchanged when one of
them is a truth axiom with marks (`swap_dots`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Fam

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural
  PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.Units.Structural.Weak (addRoot)
open PWS.LKStar.Units.Structural.Weak.Marked hiding Frame Route Walk
open PWS.LKStar.Units.Structural.Weak.Marked.Free (dax dt)
open PWS.LKStar.Units.Structural.Syn hiding Frame
open PWS.LKStar.Units.Structural.Syn.Top
open PWS.LKStar.Units.Structural.G13.Away (dots dots_concl dots_wf dots_readdress)

variable {p q t u : MPT} {x y z w a b c : Addr} {A B D E F : Formula} {r : URule} {n k l : ℕ}
  {𝓜 𝓝 : List Schema} {S : Schema}

lemma dots_good : MGood (dots a k) := by
  refine ⟨dots_wf a k,?_⟩
  rw [dots_concl]
  intro y z hy hz _
  have ey : y = a := by by_contra n; exact hy (by simp [oneOp,n])
  have ez : z = a := by by_contra n; exact hz (by simp [oneOp,n])
  exact ey.trans ez.symm

lemma dots_live : (dots a k).concl a ≠ none := by rw [dots_concl]; simp [oneOp]

/-! ## With Mix -/

/-- Two contracted truth axioms. -/
def pair (a : Addr) (k l : ℕ) : MPT := .un .ctr a (.mix (dots (3::a) k) (dots (2::a) l))

lemma pair_concl (wid : pol.wide = true) : (pair a k l).concl = oneOp a .top := by
  funext z
  by_cases e : z = a
  · subst z; simp [pair,MPT.concl,dots_concl,unOp,URule.seq,mixOp,oneOp,contractible,wid]
  by_cases e₂ : z = 2::a
  · simp [pair,MPT.concl,unOp,URule.digits,oneOp,e₂]
  by_cases e₃ : z = 3::a
  · simp [pair,MPT.concl,unOp,URule.digits,oneOp,e₃]
  simp [pair,MPT.concl,dots_concl,unOp,URule.digits,mixOp,oneOp,e,e₂,e₃]

lemma pair_good (wid : pol.wide = true) : MGood (pair a k l) := by
  refine (dots_good (a := a) (k := 0)).build ⟨⟨dots_wf _ _,dots_wf _ _,fun z => ?_⟩,?_,?_⟩
    ((pair_concl wid).trans (dots_concl a 0).symm)
  · by_cases e : z = 3::a
    · exact .inr (by simp [dots_concl,oneOp,e])
    · exact .inl (by simp [dots_concl,oneOp,e])
  · simp [MPT.concl,dots_concl,URule.seq,mixOp,oneOp,contractible,wid]
  · simp [MPT.concl,dots_concl,mixOp,oneOp]

lemma split_o2b (h₁ : s_o2b ∈ 𝓜) (h : MGood (.un .ctr a (.wk (3::a) .top (dots (2::a) l)))) :
    W 𝓜 (.un .ctr a (.wk (3::a) .top (dots (2::a) l))) (dots a l) := by
  have e := W.rule h₁ .o2b h
  rwa [dots_readdress,show dropCopy a 2 (2::a) = a from drop_append a 2 []] at e

lemma pair_one (wid : pol.wide = true) (s : 𝓜 ⊆ mixless) (h₁ : s_o2b ∈ 𝓜) (h₄ : s_absorbT ∈ 𝓜) :
    W 𝓜 (pair a 1 l) (dots a l) := by
  have g : MGood (pair a 1 l) := pair_good wid
  have e : W 𝓜 (pair a 1 l) (.un .ctr a (.wk (3::a) .top (dots (2::a) l))) :=
    ((Rt.rule h₄ .absorbT).un (r := .ctr) (x := a)) g
  exact e.trans (split_o2b h₁ (e.good s g))

lemma pair_mark (wid : pol.wide = true) (s : 𝓜 ⊆ mixless) (h₂ : s_m2un_ctr ∈ 𝓜)
    (h₃ : s_m2mixL ∈ 𝓜) : W 𝓜 (.mark a (pair a k l)) (pair a (k+1) (l+1)) := by
  have g : MGood (.mark a (pair a k l)) :=
    ⟨⟨(pair_good wid).1,by rw [pair_concl wid]; simp [oneOp]⟩,(pair_good wid).2⟩
  exact ((Rt.rule h₂ .m2un_ctr).trans s <| ((Rt.rule h₃ (.m2mixL dots_live)).mark.un).trans s <|
    ((Rt.perm fun h => .mixComm h).mark.un).trans s <|
    ((Rt.rule h₃ (.m2mixL dots_live)).un).trans s <| (Rt.perm fun h => .mixComm h).un) g

lemma comm_two (a : Addr) : commMap a (2::a) = 3::a := by
  rw [← commMap_symm_three a,Equiv.apply_symm_apply]
lemma comm_three (a : Addr) : commMap a (3::a) = 2::a := by
  rw [← commMap_symm_two a,Equiv.apply_symm_apply]

lemma pair_symm (wid : pol.wide = true) (s : 𝓜 ⊆ mixless) :
    W 𝓜 (pair a k l) (pair a l k) := by
  have g : MGood (pair a k l) := pair_good wid
  have e : W 𝓜 _ _ := W.perm (.ctrComm g)
  have g' := e.good s g
  simp only [MPT.readdress,dots_readdress,comm_two,comm_three] at e g'
  exact e.trans (((Rt.perm fun h => .mixComm h).un) g')

/-- **One mark and two marks on a truth axiom, with Mix.** -/
theorem idem₃ (wid : pol.wide = true) (s : 𝓜 ⊆ mixless) (h₁ : s_o2b ∈ 𝓜) (h₂ : s_m2un_ctr ∈ 𝓜)
    (h₃ : s_m2mixL ∈ 𝓜) (h₄ : s_absorbT ∈ 𝓜) : W 𝓜 (dots a 1) (dots a 2) :=
  ((pair_one wid s h₁ h₄).symm.mark (x := a)).trans <| (pair_mark wid s h₂ h₃).trans <|
    (pair_symm wid s).trans (pair_one wid s h₁ h₄)

theorem many₃ (wid : pol.wide = true) (s : 𝓜 ⊆ mixless) (h₁ : s_o2b ∈ 𝓜) (h₂ : s_m2un_ctr ∈ 𝓜)
    (h₃ : s_m2mixL ∈ 𝓜) (h₄ : s_absorbT ∈ 𝓜) (k : ℕ) : W 𝓜 (dots a (k+1)) (dots a 1) := by
  induction k with
  | zero => exact .refl _
  | succ k i => exact (i.mark (x := a)).trans (idem₃ wid s h₁ h₂ h₃ h₄).symm

/-- What `s_absorb` becomes at the extra literal. -/
theorem absorb_many (wid : pol.wide = true) : Rt trimT (.mix (dots a (k+1)) p) (.wk a .top p) := by
  intro h
  have e : W trimT (.mix (dots a (k+1)) p) (.mix (dots a 1) p) :=
    (many₃ wid trimT_mixless (by simp [trimT]) (by simp [trimT]) (by simp [trimT])
      (by simp [trimT]) k).mixL
  exact e.trans (W.rule (by simp [trimT]) .absorbT (e.good trimT_mixless h))

/-! ## Without Mix: moves of a weakening -/

namespace Rt

lemma intoL (d : Indep y x) :
    Rt tinyT (.wk y A (.and x p q)) (.and x (.wk y A p) q) :=
  .back (by simp [tinyT]) (.wandL (d.ne_cons 0)) fun h => (Weak.Marked.Route.intoL d h).good h

lemma intoR (d : Indep y x) :
    Rt tinyT (.wk y A (.and x p q)) (.and x p (.wk y A q)) :=
  .back (by simp [tinyT]) (.wandR (d.ne_cons 1)) fun h => (Weak.Marked.Route.intoR d h).good h

lemma intoCtr (d : Indep y x) :
    Rt tinyT (.wk y A (.un .ctr x p)) (.un .ctr x (.wk y A p)) :=
  .back (by simp [tinyT]) (.wun_ctr (d.not_mem_inputs .ctr))
    fun h => (Weak.Marked.Route.intoUn d h).good h

lemma ww : Rt tinyT (.wk y B (.wk x A p)) (.wk x A (.wk y B p)) := .rule (by simp [tinyT]) .ww

lemma then_ (e : Rt tinyT p q) (d : Rt tinyT q t) : Rt tinyT p t := e.trans tinyT_mixless d

lemma kwL (d : Indep y x) : Rt tinyT (K x A B (.wk y D p) q) (.wk y D (K x A B p q)) :=
  ww.andL.then_ (.rule (by simp [tinyT]) (.wandL (d.ne_cons 0)))

lemma pushKL (d : Indep y x) : Rt tinyT (.wk y D (K x A B p q)) (K x A B (.wk y D p) q) :=
  (intoL d).then_ ww.andL

lemma pushKR (d : Indep y x) : Rt tinyT (.wk y D (K x A B p q)) (K x A B p (.wk y D q)) :=
  (intoR d).then_ ww.andR

lemma kuL (d : Indep x y) :
    Rt tinyT (K x A B (.un .ctr y p) q) (.un .ctr y (K x A B p q)) :=
  (intoCtr (deeper d (List.suffix_cons 0 _))).andL.then_ (.perm (.andL d))

lemma kuR (d : Indep x y) :
    Rt tinyT (K x A B p (.un .ctr y q)) (.un .ctr y (K x A B p q)) :=
  (intoCtr (deeper d (List.suffix_cons 1 _))).andR.then_ (.perm (.andR d))

lemma ma00 (d : Indep x y) :
    Rt tinyT (K x A B (.and y p q) t) (.and y (K x A B p t) q) :=
  (intoL (deeper d (List.suffix_cons 0 _))).andL.then_
    (.perm (.aa00 d (by simp [MPT.concl,addRoot])))

lemma kk00 (d : Indep x y) :
    Rt tinyT (K x A B (K y D E p q) t) (K y D E (K x A B p t) q) :=
  (ma00 d).then_ (kwL (deeper d.symm (List.suffix_cons 0 _))).andL

end Rt

/-! ## The premises of a conjunction with weakened inputs -/

lemma concl_K (h : MGood (K x A B p q)) :
    (K x A B p q).concl = (MPT.wk x (.conj A B) (.mix p q)).concl :=
  ((Rule.law .o4) h).2.1.symm

lemma indepL (h : MGood (K x A B p q)) (m : p.concl y ≠ none) : Indep x y :=
  h.ofK.apart y (mix_ne_none_left m)

lemma dropT_good (h : MGood (.wk x (.conj A B) (.wk a .top p))) : MGood (K x A B (dt a) p) := by
  apply goodK
  have pa : p.concl a = none := h.wk.1.2
  refine (plug_good (.wk x (.conj A B) .hole) ?_ ?_).mp h
  · funext z
    by_cases ea : z = a
    · subst z; simp [MPT.concl,addRoot,mixOp,oneOp,dt]
    simp [MPT.concl,addRoot,mixOp,oneOp,dt,ea]
  · refine iff_of_true h.wk.1 ⟨⟨trivial,by simp [MPT.concl,oneOp]⟩,h.wk.wk.1,fun z => ?_⟩
    by_cases ea : z = a
    · exact .inr (ea ▸ pa)
    exact .inl (by simp [MPT.concl,oneOp,dt,ea])

lemma undropT : Rt tinyT (.wk x (.conj A B) (.wk a .top p)) (K x A B (dt a) p) :=
  .back (by simp [tinyT]) .dropT dropT_good

/-- The turn when the first premise has a weakened `⊤`. -/
theorem turnT : Rt tinyT (.wk w (.conj E F) (K x A B (.wk a .top p) q))
    (.wk x (.conj A B) (K w E F q (.wk a .top p))) := by
  intro h
  have s := tinyT_mixless
  have wx : Indep w x := h.apart x h.wk.and_self
  have e₁ : Rt tinyT (.wk w (.conj E F) (K x A B (.wk a .top p) q))
      (K x A B (K w E F (dt a) p) q) := (Rt.pushKL wx).then_ undropT.kL
  have h₁ := (e₁ h).good s h
  have e₂ : Rt tinyT (K x A B (K w E F (dt a) p) q) (K w E F (K x A B (dt a) q) p) :=
    Rt.kk00 wx.symm
  have h₂ := (e₂ h₁).good s h₁
  have e₃ : Rt tinyT (K w E F (K x A B (dt a) q) p)
      (K w E F (.wk x (.conj A B) (.wk a .top q)) p) := (Rt.rule (by simp [tinyT]) .dropT).kL
  have h₃ := (e₃ h₂).good s h₂
  have da : Indep w a := indepL h₃ (by
    have n : a ≠ x := fun e => absurd h₃.and.1.wk.1.2 (by rw [← e]; simp [MPT.concl,addRoot])
    simp [MPT.concl,addRoot,n])
  have e₄ : Rt tinyT (K w E F (.wk x (.conj A B) (.wk a .top q)) p)
      (.wk x (.conj A B) (.wk a .top (K w E F q p))) :=
    (Rt.kwL wx.symm).then_ (Rt.kwL da.symm).wk
  have e₅ : Rt tinyT (.wk x (.conj A B) (.wk a .top (K w E F q p)))
      (.wk x (.conj A B) (K w E F q (.wk a .top p))) := (Rt.pushKR da.symm).wk
  exact (e₁ h).trans ((e₂ h₁).trans ((e₃ h₂).trans ((e₄ h₃).trans (e₅ ((e₄ h₃).good s h₃)))))

/-- Contraction with an unused copy of the conjunction. -/
lemma doubled_good (h : MGood (K x A B p q)) :
    MGood (.un .ctr x (.wk (3::x) (.conj A B) (K (2::x) A B p q))) := by
  have g := double_good h.ofK
  have g' := ((Rt.ww (x := 3::x) (y := 2::x)).un (r := .ctr) (x := x) g).good tinyT_mixless g
  have k := goodK g'.un.wk
  exact (plug_good (.un .ctr x (.wk (3::x) (.conj A B) .hole)) (concl_K k).symm
    (iff_of_true g'.un.wk.1 k.1)).mp g'

lemma undouble (h : MGood (K x A B p q)) :
    W tinyT (.un .ctr x (.wk (3::x) (.conj A B) (K (2::x) A B p q))) (K x A B p q) := by
  have e := W.rule (𝓜 := tinyT) (by simp [tinyT]) .o2b (doubled_good h)
  rwa [dropK h] at e

lemma comm_K (h : MGood (K x A B p q)) :
    (K (3::x) A B p q).readdress (commMap x) = K (2::x) A B p q := by
  have w := h.ofK
  have f {y : Addr} (d : Indep x y) : commMap x y = y := stemMap_of_not _ d.1
  have ep := fixed_outside w.wk.mix.1 (x:=x)
    (fun _ b => w.apart _ (mix_ne_none_left b)) (σ:=commMap x) (fun _ d => f d)
  have eq := fixed_outside w.wk.mix.2 (x:=x)
    (fun _ b => w.apart _ (mix_ne_none_right b)) (σ:=commMap x) (fun _ d => f d)
  simp only [K,MPT.readdress,ep,eq,comm_three]
  rw [show commMap x (0::3::x) = 0::2::x from stemMap_append x [0,3] commR,
    show commMap x (1::3::x) = 1::2::x from stemMap_append x [1,3] commR]

/-- **The premises can be exchanged when the first one has a weakened `⊤`.** -/
theorem swapT : Rt tinyT (K x A B (.wk a .top p) q) (K x A B q (.wk a .top p)) := by
  intro h
  have s := tinyT_mixless
  have e₁ := (undouble h).symm
  have h₁ := doubled_good h
  have e₂ : W tinyT _ _ :=
    (turnT (w := 3::x) (x := 2::x) (E := A) (F := B)).un (r := .ctr) (x := x) h₁
  have h₂ := e₂.good s h₁
  have e₃ : W tinyT _ _ := W.perm (.ctrComm h₂)
  have hs : MGood (K x A B q (.wk a .top p)) := (Weak.Marked.swapK h).good h
  simp only [MPT.readdress,comm_two,comm_K hs] at e₃
  exact e₁.trans (e₂.trans (e₃.trans (undouble hs)))

lemma grow_dots (wid : pol.wide = true) :
    MGood (.un .ctr a (.wk (3::a) .top (dots (2::a) k))) := by
  have g : MGood (pair a 1 k) := pair_good wid
  exact (W.good (𝓜 := trimT) trimT_mixless
    (((Rt.rule (by simp [trimT]) .absorbT).un (r := .ctr) (x := a)) g) g)

lemma ungrow (wid : pol.wide = true) :
    W tinyT (.un .ctr a (.wk (3::a) .top (dots (2::a) k))) (dots a k) :=
  split_o2b (by simp [tinyT]) (grow_dots wid)

/-- **The premises can be exchanged when the first one is a truth axiom with marks.** -/
theorem swap_dots (wid : pol.wide = true) :
    Rt tinyT (K x A B (dots c k) q) (K x A B q (dots c k)) := by
  intro h
  have s := tinyT_mixless
  have d : Indep x c := indepL h dots_live
  have hs : MGood (K x A B q (dots c k)) := (Weak.Marked.swapK h).good h
  have e₁ : W tinyT (K x A B (.un .ctr c (.wk (3::c) .top (dots (2::c) k))) q) _ := (ungrow wid).kL
  have e₂ : W tinyT (K x A B q (.un .ctr c (.wk (3::c) .top (dots (2::c) k)))) _ := (ungrow wid).kR
  have h₁ := e₁.symm.good s h
  have h₂ := e₂.symm.good s hs
  have f₁ := Rt.kuL d h₁
  exact e₁.symm.trans (f₁.trans ((swapT.un (r := .ctr) (x := c) (f₁.good s h₁)).trans
    ((Rt.kuR d h₂).symm.trans e₂)))

/-! ## Repeated marks without Mix -/

/-- The truth axiom contracted with a copy in the other premise. -/
def twin (x : Addr) (A B : Formula) (a : Addr) (k l : ℕ) : MPT :=
  .un .ctr a (K x A B (dots (3::a) k) (dots (2::a) l))

lemma apart_one (d : Indep x a) : Apart x (oneOp a .top) := by
  intro y m
  have : y = a := by by_contra n; exact m (by simp [oneOp,n])
  exact this ▸ d

lemma twin_good (wid : pol.wide = true) (d : Indep x a) : MGood (twin x A B a k l) := by
  have g : MGood (.wk x (.conj A B) (pair a k l)) :=
    (pair_good wid).add (by rw [pair_concl wid]; exact apart_one d)
  have g' : MGood (.un .ctr a (.wk x (.conj A B) (.mix (dots (3::a) k) (dots (2::a) l)))) :=
    (Weak.Marked.Route.intoUn d g).good g
  have k := goodK g'.un
  exact (plug_good (.un .ctr a .hole) (concl_K k).symm (iff_of_true g'.un.1 k.1)).mp g'

lemma twin_one (wid : pol.wide = true) (d : Indep x a) :
    W tinyT (twin x A B a 1 l) (.wk x (.conj A B) (dots a l)) := by
  have g := twin_good (A := A) (B := B) (k := 1) (l := l) wid d
  have e₁ : Rt tinyT (twin x A B a 1 l)
      (.un .ctr a (.wk x (.conj A B) (.wk (3::a) .top (dots (2::a) l)))) :=
    (Rt.rule (by simp [tinyT]) .dropT).un
  have e₂ : Rt tinyT (.un .ctr a (.wk x (.conj A B) (.wk (3::a) .top (dots (2::a) l)))) _ :=
    .rule (by simp [tinyT]) (.wun_ctr (d.not_mem_inputs .ctr))
  exact (e₁.then_ e₂ g).trans (ungrow wid).wk

lemma Rt.kmarkL (d : Indep x y) (m : p.concl y ≠ none) :
    Rt tinyT (.mark y (K x A B p q)) (K x A B (.mark y p) q) :=
  (Rt.rule (by simp [tinyT]) (.m2andL (by simp [MPT.concl,addRoot,(d.cons_ne 0).symm,m])
    (d.cons_ne 0).symm)).then_ (Rt.rule (by simp [tinyT]) (.m2wk (d.cons_ne 0).symm)).andL

lemma Rt.kmarkR (d : Indep x y) (m : q.concl y ≠ none) :
    Rt tinyT (.mark y (K x A B p q)) (K x A B p (.mark y q)) :=
  (Rt.rule (by simp [tinyT]) (.m2andR (by simp [MPT.concl,addRoot,(d.cons_ne 1).symm,m])
    (d.cons_ne 1).symm)).then_ (Rt.rule (by simp [tinyT]) (.m2wk (d.cons_ne 1).symm)).andR

lemma twin_mark (wid : pol.wide = true) (d : Indep x a) :
    W tinyT (.mark a (twin x A B a k l)) (twin x A B a (k+1) (l+1)) := by
  have g := twin_good (A := A) (B := B) (k := k) (l := l) wid d
  exact ((Rt.rule (by simp [tinyT]) .m2un_ctr).then_ <|
    ((Rt.kmarkL (deeperR d 3) dots_live).mark.un).then_ (Rt.kmarkR (deeperR d 2) dots_live).un)
      ⟨⟨g.1,g.un_seq⟩,g.2⟩

lemma twin_symm (wid : pol.wide = true) (d : Indep x a) :
    W tinyT (twin x A B a k l) (twin x A B a l k) := by
  have g := twin_good (A := A) (B := B) (k := k) (l := l) wid d
  have e : W tinyT _ _ := W.perm (.ctrComm g)
  have g' := e.good tinyT_mixless g
  have f (i : ℕ) : commMap a (i::x) = i::x :=
    stemMap_of_not _ (deeper d (List.suffix_cons i x)).2
  have f₀ : commMap a x = x := stemMap_of_not _ d.2
  simp only [K,MPT.readdress,dots_readdress,comm_two,comm_three,f,f₀] at e g'
  exact e.trans ((swap_dots wid).un g')

/-- **One mark and two marks on a truth axiom below a weakening, without Mix.** -/
theorem idem₄ (wid : pol.wide = true) (d : Indep x a) :
    W tinyT (.wk x (.conj A B) (dots a 1)) (.wk x (.conj A B) (dots a 2)) := by
  have g : MGood (.wk x (.conj A B) (dots a 0)) :=
    dots_good.add (by rw [dots_concl]; exact apart_one d)
  have e : W tinyT (.mark a (.wk x (.conj A B) (dots a 0))) (.wk x (.conj A B) (dots a 1)) :=
    W.rule (by simp [tinyT]) (.m2wk d.ne.symm)
      ⟨⟨g.1,by simp [MPT.concl,addRoot,d.ne.symm,dots_concl,oneOp]⟩,g.2⟩
  exact e.symm.trans <| ((twin_one wid d).symm.mark).trans <| (twin_mark wid d).trans <|
    (twin_symm wid d).trans (twin_one wid d)

theorem many₄ (wid : pol.wide = true) (d : Indep x a) (k : ℕ) :
    W tinyT (.wk x (.conj A B) (dots a (k+1))) (.wk x (.conj A B) (dots a 1)) := by
  induction k with
  | zero => exact .refl _
  | succ k i =>
    have m (k : ℕ) :
        W tinyT (.mark a (.wk x (.conj A B) (dots a k))) (.wk x (.conj A B) (dots a (k+1))) := by
      have g : MGood (.wk x (.conj A B) (dots a k)) :=
        dots_good.add (by rw [dots_concl]; exact apart_one d)
      exact W.rule (by simp [tinyT]) (.m2wk d.ne.symm)
        ⟨⟨g.1,by simp [MPT.concl,addRoot,d.ne.symm,dots_concl,oneOp]⟩,g.2⟩
    exact (m (k+1)).symm.trans <| (i.mark (x := a)).trans <| (m 1).trans (idem₄ wid d).symm

/-- What `s_drop` becomes at the extra literal. -/
theorem drop_many (wid : pol.wide = true) :
    Rt tinyT (K x A B (dots a (k+1)) p) (.wk x (.conj A B) (.wk a .top p)) := by
  intro h
  have s := tinyT_mixless
  have d : Indep x a := indepL h dots_live
  have key {i j : ℕ} (h : MGood (K x A B (dots a i) p))
      (e : W tinyT (.wk (3::x) (.conj A B) (dots a i)) (.wk (3::x) (.conj A B) (dots a j))) :
      W tinyT (K x A B (dots a i) p)
        (.un .ctr x (K (2::x) A B (.wk (3::x) (.conj A B) (dots a j)) p)) :=
    (undouble h).symm.trans <| ((Rt.pushKL (siblings (by decide) x)).un (doubled_good h)).trans
      (e.kL.un)
  have h₁ : MGood (K x A B (dots a 1) p) := by
    refine (plug_good (.andL x (.wk (0::x) A .hole) (.wk (1::x) B p)) ?_
      (iff_of_true (dots_wf a (k+1)) (dots_wf a 1))).mp h
    rw [dots_concl,dots_concl]
  have d₃ : Indep (3::x) a := deeper d (List.suffix_cons 3 x)
  exact (key h (many₄ wid d₃ k)).trans <| (key h₁ (.refl _)).symm.trans <|
    W.rule (by simp [tinyT]) .dropT h₁

end PWS.LKStar.Units.Structural.G13.Fam
