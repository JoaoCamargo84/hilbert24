import ProofsWithoutSyntax.LKStarG11Small

/-! # Exchange and swap from the absorption of a dead axiom

A conjunction with both principal inputs weakened simulates Mix. `turn` moves such a conjunction
to another weakened conjunction and exchanges its premises. It is proved by induction on a premise:
at an axiom both literals are contracted with weakened copies, and these make a dead axiom beside
the second conjunction. Three turns give `swap`, and `swap` gives `exchange` and `exch`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Small

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free

variable {Γ : ASeq} {p q t u v : MPT} {x y z w a b : Addr} {A B C D E F : Formula} {r : URule}
  {n m : ℕ}

/-! ## Goodness -/

lemma concl_K (h : MGood (K x A B p q)) :
    (K x A B p q).concl = (MPT.wk x (.conj A B) (.mix p q)).concl :=
  ((Rule.law .o4) h).2.1.symm

lemma indepL (h : MGood (K x A B p q)) (m : p.concl y ≠ none) : Indep x y :=
  h.ofK.apart y (mix_ne_none_left m)
lemma indepR (h : MGood (K x A B p q)) (m : q.concl y ≠ none) : Indep x y :=
  h.ofK.apart y (mix_ne_none_right m)

lemma live_wkK (h : MGood (.wk w C (K x A B p q))) (m : (MPT.mix p q).concl y ≠ none) :
    Indep w y := by
  refine h.apart y ?_
  rw [concl_K h.wk]
  have n := (h.wk.ofK.apart y m).ne.symm
  simpa [MPT.concl,addRoot,n] using m

lemma turn_good (h : MGood (.wk w (.conj E F) (K x A B p q))) :
    MGood (.wk x (.conj A B) (K w E F q p)) := by
  have a := (Marked.Route.exchange (h.apart _ h.wk.and_self) h).good h
  exact (Marked.Walk.wk (Marked.swapK a.wk)).good a

lemma drop_good (h : MGood (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) p)))) :
    MGood (K x A B (dax a b n) p) := by
  apply goodK
  have ab : a ≠ b := by
    rintro rfl; exact absurd h.wk.1.2 (by simp [MPT.concl,addRoot])
  have pa : p.concl a = none := by simpa [MPT.concl,addRoot,ab] using h.wk.1.2
  have pb : p.concl b = none := h.wk.wk.1.2
  refine (plug_good (.wk x (.conj A B) .hole) ?_ ?_).mp h
  · funext z
    by_cases ea : z = a
    · subst z; simp [MPT.concl,addRoot,mixOp,axOp,dax]
    by_cases eb : z = b
    · subst z; simp [MPT.concl,addRoot,mixOp,axOp,dax,ab.symm]
    simp [MPT.concl,addRoot,mixOp,axOp,dax,ea,eb]
  · refine iff_of_true h.wk.1 ⟨⟨ab,by simp [MPT.concl,axOp]⟩,h.wk.wk.wk.1,fun z => ?_⟩
    by_cases ea : z = a
    · exact .inr (ea ▸ pa)
    by_cases eb : z = b
    · exact .inr (eb ▸ pb)
    exact .inl (by simp [MPT.concl,axOp,dax,ea,eb])

lemma Route.undrop : Route
    (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) p))) (K x A B (dax a b n) p) :=
  Route.back .drop drop_good

lemma mark_good (h : MGood (K x A B (.mark y p) q)) : MGood (.mark y (K x A B p q)) := by
  have g : MGood (K x A B p q) :=
    (plug_good (.andL x (.wk (0::x) A .hole) (.wk (1::x) B q)) (p := .mark y p) (q := p) rfl
      (iff_of_true h.and.1.wk.1 h.and.1.wk.1.1)).mp h
  refine ⟨⟨g.1,?_⟩,g.2⟩
  rw [concl_K g]
  have m : p.concl y ≠ none := h.and.1.wk.1.2
  have n := (indepL g m).ne.symm
  simpa [MPT.concl,addRoot,n] using mix_ne_none_left (t₂ := q) m

lemma mark_good' (h : MGood (K x A B q (.mark y p))) : MGood (.mark y (K x A B q p)) := by
  have g : MGood (K x A B q p) :=
    (plug_good (.andR x (.wk (0::x) A q) (.wk (1::x) B .hole)) (p := .mark y p) (q := p) rfl
      (iff_of_true h.and.2.wk.1 h.and.2.wk.1.1)).mp h
  refine ⟨⟨g.1,?_⟩,g.2⟩
  rw [concl_K g]
  have m : p.concl y ≠ none := h.and.2.wk.1.2
  have n := (indepR g m).ne.symm
  simpa [MPT.concl,addRoot,n] using mix_ne_none_right (t₁ := q) m

lemma Route.kmarkL (d : Indep x y) (m : p.concl y ≠ none) :
    Route (.mark y (K x A B p q)) (K x A B (.mark y p) q) :=
  (Route.rule (.m2andL (by simp [MPT.concl,addRoot,(d.cons_ne 0).symm,m])
    (d.cons_ne 0).symm)).trans (Route.rule (.m2wk (d.cons_ne 0).symm)).andL

lemma Route.kmarkR (d : Indep x y) (m : q.concl y ≠ none) :
    Route (.mark y (K x A B p q)) (K x A B p (.mark y q)) :=
  (Route.rule (.m2andR (by simp [MPT.concl,addRoot,(d.cons_ne 1).symm,m])
    (d.cons_ne 1).symm)).trans (Route.rule (.m2wk (d.cons_ne 1).symm)).andR

/-! ## The turn -/

/-- The turn when the first premise has a weakened pair of dual literals. -/
lemma turn_pair : Route
    (.wk w (.conj E F) (K x A B (.wk a (.lit n false) (.wk b (.lit n true) p)) q))
    (.wk x (.conj A B) (K w E F q (.wk a (.lit n false) (.wk b (.lit n true) p)))) := by
  intro h
  have wx : Indep w x := h.apart x h.wk.and_self
  -- `w` moves into the first premise and makes a dead axiom there
  have e₁ : Route (.wk w (.conj E F) (K x A B (.wk a (.lit n false) (.wk b (.lit n true) p)) q))
      (K x A B (K w E F (dax a b n) p) q) :=
    (Route.pushKL wx).trans (Route.undrop).kL
  have h₁ := (e₁ h).good h
  have e₂ : Route (K x A B (K w E F (dax a b n) p) q) (K w E F (K x A B (dax a b n) q) p) :=
    Route.kk00 wx.symm
  have h₂ := (e₂ h₁).good h₁
  have e₃ : Route (K w E F (K x A B (dax a b n) q) p)
      (K w E F (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) q))) p) :=
    (Route.rule .drop).kL
  have h₃ := (e₃ h₂).good h₂
  have da : Indep w a := indepL h₃ (by
    have n : a ≠ x := fun e => absurd h₃.and.1.wk.1.2 (by rw [← e]; simp [MPT.concl,addRoot])
    simp [MPT.concl,addRoot,n])
  have db : Indep w b := indepL h₃ (by
    have n : b ≠ x := fun e => absurd h₃.and.1.wk.1.2 (by
      rw [← e]; simp only [MPT.concl,addRoot]; split_ifs <;> simp)
    have m : b ≠ a := fun e => absurd h₃.and.1.wk.wk.1.2 (by rw [← e]; simp [MPT.concl,addRoot])
    simp [MPT.concl,addRoot,n,m])
  have e₄ : Route (K w E F (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) q))) p)
      (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) (K w E F q p)))) :=
    (Route.kwL wx.symm).trans ((Route.kwL da.symm).trans (Route.kwL db.symm).wk).wk
  have e₅ : Route (.wk x (.conj A B) (.wk a (.lit n false) (.wk b (.lit n true) (K w E F q p))))
      (.wk x (.conj A B) (K w E F q (.wk a (.lit n false) (.wk b (.lit n true) p)))) :=
    ((Route.pushKR db.symm).wk.trans (Route.pushKR da.symm)).wk
  exact (e₁ h).trans ((e₂ h₁).trans ((e₃ h₂).trans ((e₄ h₃).trans (e₅ ((e₄ h₃).good h₃)))))

/-- An axiom whose legs are contracted with weakened copies. -/
def grow (a b : Addr) (n : ℕ) : MPT :=
  .un .ctr a (.un .ctr b (.wk (2::a) (.lit n false) (.wk (2::b) (.lit n true)
    (.ax (3::a) (3::b) n))))

lemma grow_good (h : MGood (.ax a b n)) : MGood (grow a b n) := by
  have ab : a ≠ b := h.1
  have ia : Indep a b := roots_indep h.2 (by simp [MPT.concl,axOp]) (by simp [MPT.concl,axOp,ab.symm]) ab
  have i₁ := fun d => (ia.cons_ne d)
  have i₂ := fun d => (ia.ne_cons d)
  have i₃ := fun d e => (ia.cons_ne_cons d e)
  refine h.build ?_ ?_
  · refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      simp [MPT.WF,MPT.concl,axOp,addRoot,unOp,URule.seq,URule.digits,contractible,i₁,i₂,i₃,
        ab,ab.symm,(i₁ _).symm,(i₂ _).symm,(i₃ _ _).symm]
  · funext z
    by_cases ea : z = a
    · subst z
      simp [grow,MPT.concl,axOp,addRoot,unOp,URule.seq,URule.digits,contractible,i₁,i₂,i₃,
        ab,ab.symm,(i₁ _).symm,(i₂ _).symm,(i₃ _ _).symm]
    by_cases eb : z = b
    · subst z
      simp [grow,MPT.concl,axOp,addRoot,unOp,URule.seq,URule.digits,contractible,i₁,i₂,i₃,
        ab,ab.symm,(i₁ _).symm,(i₂ _).symm,(i₃ _ _).symm]
    by_cases c₂ : z = 2::a
    · subst z; simp [grow,MPT.concl,axOp,unOp,URule.digits,i₁,ab]
    by_cases c₃ : z = 3::a
    · subst z; simp [grow,MPT.concl,axOp,unOp,URule.digits,i₁,ab]
    by_cases d₂ : z = 2::b
    · subst z
      simp [grow,MPT.concl,axOp,unOp,URule.digits,i₁,i₂,i₃,ab,(i₂ _).symm,(i₃ _ _).symm]
    by_cases d₃ : z = 3::b
    · subst z
      simp [grow,MPT.concl,axOp,unOp,URule.digits,i₁,i₂,i₃,ab,(i₂ _).symm,(i₃ _ _).symm]
    simp [grow,MPT.concl,axOp,addRoot,unOp,URule.digits,ea,eb,c₂,c₃,d₂,d₃]

lemma walk_grow (h : MGood (.ax a b n)) : Walk (grow a b n) (.ax a b n) := by
  have g := grow_good h
  have ab : a ≠ b := h.1
  have ia : Indep a b := roots_indep h.2 (by simp [MPT.concl,axOp]) (by simp [MPT.concl,axOp,ab.symm]) ab
  have e₁ := (Walk.rule .ww g.un.un).un (r := .ctr) (x := b)
  have g₁ := e₁.good g.un
  have e₂ := Route.o2 (.inl ⟨rfl,rfl⟩) g₁
  have r₂ : (MPT.wk (2::a) (.lit n false) (.ax (3::a) (3::b) n)).readdress (dropCopy b 3) =
      .wk (2::a) (.lit n false) (.ax (3::a) b n) := by
    simp [MPT.readdress,show dropCopy b 3 (3::b) = b from drop_append b 3 [],
      drop_out (deeperR ia.symm 2).1,drop_out (deeperR ia.symm 3).1]
  rw [r₂] at e₂
  have e₃ := (e₁.trans e₂).un (r := .ctr) (x := a)
  have g₃ := e₃.good g
  have e₄ := Route.o2 (.inl ⟨rfl,rfl⟩) g₃
  have r₄ : (MPT.ax (3::a) b n).readdress (dropCopy a 3) = .ax a b n := by
    simp [MPT.readdress,show dropCopy a 3 (3::a) = a from drop_append a 3 [],drop_out ia.1]
  rw [r₄] at e₄
  exact e₃.trans e₄

/-- A derivation without Mix and without the empty proof. -/
def Plain (p : MPT) : Prop := p.StarFree ∧ mMixes p = 0

/-- **The turn.** -/
theorem turn (k : Plain p) : Route (.wk w (.conj E F) (K x A B p q))
    (.wk x (.conj A B) (K w E F q p)) := by
  induction p with
  | star => exact k.1.elim
  | mix => exact absurd k.2 (by simp [mMixes])
  | ax a b n =>
    intro h
    have g : MGood (.ax a b n) := h.wk.and.1.wk
    have gr := walk_grow g
    have e := (gr.symm.kL (x:=x) (A:=A) (B:=B) (t:=q)).wk (x:=w) (A:=.conj E F)
    have h₁ := e.good h
    have h' := turn_good h
    have f := (gr.symm.kR (x:=w) (A:=E) (B:=F) (t:=q)).wk (x:=x) (A:=.conj A B)
    have f₁ := f.good h'
    -- both contractions move out on both sides
    have out : ∀ {s : MPT}, Route (.wk w (.conj E F) (K x A B (.un .ctr a s) q))
        (.un .ctr a (.wk w (.conj E F) (K x A B s q))) := by
      intro s h
      have m : (MPT.un .ctr a s).concl a ≠ none := h.wk.and.1.wk.un_seq
      exact ((Route.kuL (indepL h.wk m)).wk.trans
        (Route.intoUn (live_wkK h (mix_ne_none_left m)))) h
    have out₂ : ∀ {s : MPT}, Route (.wk w (.conj E F) (K x A B (.un .ctr b s) q))
        (.un .ctr b (.wk w (.conj E F) (K x A B s q))) := by
      intro s h
      have m : (MPT.un .ctr b s).concl b ≠ none := h.wk.and.1.wk.un_seq
      exact ((Route.kuL (indepL h.wk m)).wk.trans
        (Route.intoUn (live_wkK h (mix_ne_none_left m)))) h
    have in₁ : ∀ {s : MPT}, Route (.wk x (.conj A B) (K w E F q (.un .ctr a s)))
        (.un .ctr a (.wk x (.conj A B) (K w E F q s))) := by
      intro s h
      have m : (MPT.un .ctr a s).concl a ≠ none := h.wk.and.2.wk.un_seq
      exact ((Route.kuR (indepR h.wk m)).wk.trans
        (Route.intoUn (live_wkK h (mix_ne_none_right m)))) h
    have in₂ : ∀ {s : MPT}, Route (.wk x (.conj A B) (K w E F q (.un .ctr b s)))
        (.un .ctr b (.wk x (.conj A B) (K w E F q s))) := by
      intro s h
      have m : (MPT.un .ctr b s).concl b ≠ none := h.wk.and.2.wk.un_seq
      exact ((Route.kuR (indepR h.wk m)).wk.trans
        (Route.intoUn (live_wkK h (mix_ne_none_right m)))) h
    have a₁ := out h₁
    have a₂ := (out₂ (a₁.good h₁).un).un (r := .ctr) (x := a)
    have a₃ := (a₁.trans a₂).good h₁
    have a₄ := (turn_pair a₃.un.un).un (r := .ctr) (x := b) |>.un (r := .ctr) (x := a)
    have b₁ := in₁ f₁
    have b₂ := (in₂ (b₁.good f₁).un).un (r := .ctr) (x := a)
    exact e.trans ((a₁.trans (a₂.trans a₄)).trans ((f.trans (b₁.trans b₂)).symm))
  | wk u D p i =>
    intro h
    have h' := turn_good h
    have m : (MPT.wk u D p).concl u ≠ none := by simp [MPT.concl,addRoot]
    have e : Route (.wk w (.conj E F) (K x A B (.wk u D p) q))
        (.wk u D (.wk w (.conj E F) (K x A B p q))) :=
      (Route.kwL (indepL h.wk m).symm).wk.trans (Route.rule .ww)
    have f : Route (.wk x (.conj A B) (K w E F q (.wk u D p)))
        (.wk u D (.wk x (.conj A B) (K w E F q p))) :=
      (Route.kwR (indepR h'.wk m).symm).wk.trans (Route.rule .ww)
    exact (e h).trans (((i k ((e h).good h).wk).wk).trans (f h').symm)
  | mark u p i =>
    intro h
    have h' := turn_good h
    have m : p.concl u ≠ none := h.wk.and.1.wk.1.2
    have g := mark_good h.wk
    have g' := mark_good' h'.wk
    have e := (Route.kmarkL (indepL g.mark m) m g).symm.wk (x := w) (A := .conj E F)
    have f := (Route.kmarkR (indepR g'.mark m) m g').symm.wk (x := x) (A := .conj A B)
    have h₁ := e.good h
    have f₁ := f.good h'
    have e₂ := Route.intoMark (h₁.apart u h₁.wk.1.2).ne h₁
    have f₂ := Route.intoMark (f₁.apart u f₁.wk.1.2).ne f₁
    exact (e.trans e₂).trans ((i k (e₂.good h₁).mark).mark.trans (f.trans f₂).symm)
  | un r u p i =>
    intro h
    have h' := turn_good h
    have m : (MPT.un r u p).concl u ≠ none := h.wk.and.1.wk.un_seq
    have e : Route (.wk w (.conj E F) (K x A B (.un r u p) q))
        (.un r u (.wk w (.conj E F) (K x A B p q))) :=
      (Route.kuL (indepL h.wk m)).wk.trans (Route.intoUn (live_wkK h (mix_ne_none_left m)))
    have f : Route (.wk x (.conj A B) (K w E F q (.un r u p)))
        (.un r u (.wk x (.conj A B) (K w E F q p))) :=
      (Route.kuR (indepR h'.wk m)).wk.trans (Route.intoUn (live_wkK h' (mix_ne_none_right m)))
    exact (e h).trans ((i k ((e h).good h).un).un.trans (f h').symm)
  | and u p₁ p₂ i _ =>
    intro h
    have h' := turn_good h
    have m : (MPT.and u p₁ p₂).concl u ≠ none := h.wk.and.1.wk.and_self
    have e : Route (.wk w (.conj E F) (K x A B (.and u p₁ p₂) q))
        (.and u (.wk w (.conj E F) (K x A B p₁ q)) p₂) :=
      (Route.ma00 (indepL h.wk m)).wk.trans (Route.intoL (live_wkK h (mix_ne_none_left m)))
    have f : Route (.wk x (.conj A B) (K w E F q (.and u p₁ p₂)))
        (.and u (.wk x (.conj A B) (K w E F q p₁)) p₂) :=
      (Route.ma10 (indepR h'.wk m)).wk.trans (Route.intoL (live_wkK h' (mix_ne_none_right m)))
    exact (e h).trans ((i ⟨k.1.1,(Nat.add_eq_zero_iff.mp k.2).1⟩ ((e h).good h).and.1).andL.trans
      (f h').symm)

/-! ## Swap and exchange -/

/-- Contract a conjunction with a weakened copy of itself. -/
lemma double_wk :
    Route (.un .ctr x (.wk (2::x) (.conj A B) (.wk (3::x) (.conj A B) p)))
      (.wk x (.conj A B) p) := by
  intro h
  have a := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) h).1
  have e := Route.o2 (c:=3) (.inl ⟨rfl,rfl⟩) h
  have d : Apart x p.concl := by
    intro y m
    have n : y ≠ 3::x := by rintro rfl; exact m h.un.wk.1.2
    have b : (MPT.wk (3::x) (.conj A B) p).concl y ≠ none := by simp [MPT.concl,addRoot,n,m]
    exact ⟨fun f => n (a.only _ b f),fun f => n (h.un.wk.2 _ _ b a.main
      (f.trans (List.suffix_cons _ _)))⟩
  simp only [MPT.readdress,show dropCopy x 3 (3::x) = x from drop_append x 3 [],
    fixed_outside h.un.wk.wk d (σ:=dropCopy x 3) (fun _ a => drop_out a.1)] at e
  exact e

/-- Contract a simulated Mix with a weakened copy of its conjunction. -/
lemma double_K : Route (.un .ctr x (.wk (2::x) (.conj A B) (K (3::x) A B p q))) (K x A B p q) := by
  intro h
  have e := Route.o2 (c:=3) (.inl ⟨rfl,rfl⟩) h
  have g : MGood (K x A B p q) := by
    have k := h.un.wk.ofK
    have f : MGood (.un .ctr x (.wk (2::x) (.conj A B) (.wk (3::x) (.conj A B) (.mix p q)))) :=
      (plug_good (.un .ctr x (.wk (2::x) (.conj A B) .hole)) (concl_K h.un.wk)
        (iff_of_true h.un.wk.1 k.1)).mp h
    exact goodK ((double_wk f).good f)
  rw [dropK g] at e
  exact e

lemma double_K_good (h : MGood (K x A B p q)) :
    MGood (.un .ctr x (.wk (2::x) (.conj A B) (K (3::x) A B p q))) := by
  have g := double_good h.ofK
  have k := goodK g.un.wk
  refine (plug_good (.un .ctr x (.wk (2::x) (.conj A B) .hole)) (concl_K k).symm
    (iff_of_true g.un.wk.1 k.1)).mp g

lemma swap_two (kp : Plain p) (kq : Plain q) :
    Route (.wk w (.conj E F) (.wk y (.conj C D) (K x A B p q)))
      (.wk w (.conj E F) (.wk y (.conj C D) (K x A B q p))) := by
  intro h
  -- from `x` to `y`, from `y` to `w`, and from `w` back to `x`
  have e₁ := (turn kp h.wk).wk (x := w) (A := .conj E F)
  have h₁ := e₁.good h
  have e₂ := Walk.rule .ww h₁
  have h₂ := e₂.good h₁
  have e₃ := (turn kq h₂.wk).wk (x := x) (A := .conj A B)
  have h₃ := e₃.good h₂
  have e₄ := Walk.rule .ww h₃
  have h₄ := e₄.good h₃
  have e₅ := (turn kp h₄.wk).wk (x := y) (A := .conj C D)
  exact (e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))).trans (Walk.rule .ww (e₅.good h₄))

/-- **Swap is derivable.** -/
theorem swap (kp : Plain p) (kq : Plain q) : Route (K x A B p q) (K x A B q p) := by
  intro h
  have h' := (Marked.swapK h).good h
  have key {p q : MPT} (h : MGood (K x A B p q)) :
      Walk (K x A B p q) (.un .ctr x (.un .ctr (2::x) (.wk (2::2::x) (.conj A B)
        (.wk (3::2::x) (.conj A B) (K (3::x) A B p q))))) := by
    have g := double_K_good h
    have g₂ := double_good g.un
    have e := (double_wk g₂).un (r := .ctr) (x := x)
    have c := e.concl
    have k : MGood (.un .ctr x (.un .ctr (2::x) (.wk (2::2::x) (.conj A B)
        (.wk (3::2::x) (.conj A B) (K (3::x) A B p q))))) :=
      (plug_good (.un .ctr x .hole) (double_wk g₂).concl (iff_of_true g₂.1 g.un.1)).mpr g
    exact (e.trans (double_K g)).symm
  have a := key h
  have g := a.good h
  exact a.trans (((swap_two kp kq g.un.un).un.un).trans (key h').symm)

/-- **Exchange is derivable.** -/
theorem exchange (kp : Plain p) (kq : Plain q) : Route (.wk x (.conj A B) (K y D E p q))
    (.wk y (.conj D E) (K x A B p q)) := by
  intro h
  have e := turn kp h
  exact e.trans (swap kq kp (e.good h).wk).wk

end PWS.LKStar.Weak.Marked.Small
