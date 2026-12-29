import ProofsWithoutSyntax.LKStarG13TinyTurn

/-! # G13 A1: marks beside a weakened conjunction, without M3 and M6

`Near E F p q`: the 21 schemes join `p` and `q` beside a weakened conjunction `E ∧ F`. A marked
dead axiom is a dead axiom there (`near_idem_leaf`): the axiom gets a copy in the other premise of
the conjunction, both copies are closed, and `drop` removes one of them. In the same way every
axiom below a mark can be closed (`leaf_kill`). Weakenings on marked roots would stop a mark, so they
stand beside the other copy. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Tiny

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Two Plain mMixes_marks grow grow_good growD growD_good indepL indepR
  turn_good drop_good concl_K Nrm kill kill_dax kill_kill kill_congr kill_none concl_kill
  occurs_kill plain_dax)
open PWS.LKStar.Weak.Marked.Slim (wks wks_append wks_plug wks_good concl_wk_self concl_wk_ne)

variable {Γ : ASeq} {p q t u v : MPT} {x y z w a b : Addr} {A B C D E F : Formula} {r : URule}
  {n m : ℕ} {f g : Addr → Prop} {l k : List Addr} {L : List (Addr × Formula)}

def Near (E F : Formula) (p q : MPT) : Prop :=
  p.concl = q.concl ∧ (p.WF ↔ q.WF) ∧
    ∀ w, MGood (.wk w (.conj E F) p) → Walk (.wk w (.conj E F) p) (.wk w (.conj E F) q)

namespace Near

lemma refl (p : MPT) : Near E F p p := ⟨rfl,Iff.rfl,fun _ _ => Walk.refl _⟩
lemma symm (e : Near E F p q) : Near E F q p :=
  ⟨e.1.symm,e.2.1.symm,fun w h =>
    (e.2.2 w ((plug_good (.wk w (.conj E F) .hole) e.1 e.2.1).mpr h)).symm⟩
lemma trans (e : Near E F p q) (d : Near E F q t) : Near E F p t :=
  ⟨e.1.trans d.1,e.2.1.trans d.2.1,fun w h => (e.2.2 w h).trans (d.2.2 w ((e.2.2 w h).good h))⟩

lemma good (e : Near E F p q) (h : MGood p) : MGood q :=
  (plug_good .hole e.1 e.2.1).mp h

lemma walk (e : Walk p q) : Near E F p q :=
  ⟨e.concl,e.old.structural.1,fun _ _ => e.wk⟩

lemma route (e : Route p q) (h : MGood p) : Near E F p q := walk (e h)

lemma wk (e : Near E F p q) : Near E F (.wk x A p) (.wk x A q) := by
  have s := plug_wf (.wk x A .hole) e.1 e.2.1
  have c := plug_concl (.wk x A .hole) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have a := Walk.rule .ww h
  exact a.trans ((e.2.2 w (a.good h).wk).wk.trans (Walk.rule .ww h').symm)

lemma mark (e : Near E F p q) : Near E F (.mark x p) (.mark x q) := by
  have s := plug_wf (.mark x .hole) e.1 e.2.1
  have c := plug_concl (.mark x .hole) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have n : w ≠ x := (h.apart x h.wk.1.2).ne
  have a := Route.intoMark n h
  exact a.trans ((e.2.2 w (a.good h).mark).mark.trans (Route.intoMark n h').symm)

lemma un (e : Near E F p q) : Near E F (.un r x p) (.un r x q) := by
  have s := plug_wf (.un r x .hole) e.1 e.2.1
  have c := plug_concl (.un r x .hole) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have n := h.apart x h.wk.un_seq
  have a := Route.intoUn n h
  exact a.trans ((e.2.2 w (a.good h).un).un.trans (Route.intoUn n h').symm)

lemma andL (e : Near E F p q) : Near E F (.and x p t) (.and x q t) := by
  have s := plug_wf (.andL x .hole t) e.1 e.2.1
  have c := plug_concl (.andL x .hole t) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have n := h.apart x h.wk.and_self
  have a := Route.intoL n h
  exact a.trans ((e.2.2 w (a.good h).and.1).andL.trans (Route.intoL n h').symm)

lemma andR (e : Near E F p q) : Near E F (.and x t p) (.and x t q) := by
  have s := plug_wf (.andR x t .hole) e.1 e.2.1
  have c := plug_concl (.andR x t .hole) e.1
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have n := h.apart x h.wk.and_self
  have a := Route.intoR n h
  exact a.trans ((e.2.2 w (a.good h).and.2).andR.trans (Route.intoR n h').symm)

lemma ctx (C : Context) (m : mMixes (C.plug p) = 0) (e : Near E F p q) :
    Near E F (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact e
  | wk x A C i => exact (i m).wk
  | un r x C i => exact (i m).un
  | mark x C i => exact (i m).mark
  | andL x C t i => exact (i (Nat.add_eq_zero_iff.mp m).1).andL
  | andR x t C i => exact (i (Nat.add_eq_zero_iff.mp m).2).andR
  | mixL => simp [Context.plug,mMixes] at m
  | mixR => simp [Context.plug,mMixes] at m

end Near

/-! ## Exchange of dead axioms -/

lemma plain_dax : Plain (dax x y n) := ⟨trivial,rfl⟩

theorem near_exch (h : MGood (.wk a (.lit m false) (.wk b (.lit m true) (dax x y n)))) :
    Near E F (.wk a (.lit m false) (.wk b (.lit m true) (dax x y n)))
      (.wk x (.lit n false) (.wk y (.lit n true) (dax a b m))) := by
  have l := (FRule.law .exch) h
  refine ⟨l.2.1.symm,iff_of_true h.1 l.1,fun w g => ?_⟩
  have e := Route.undrop g
  have g₁ := e.good g
  have d := swap plain_dax plain_dax g₁
  exact e.trans (d.trans (Walk.rule .drop (d.good g₁)))


/-- Two weakened conjunctions can be made from one. -/
lemma Near.dup (c : p.concl = q.concl) (s : p.WF ↔ q.WF)
    (e : ∀ w w', MGood (.wk w (.conj E F) (.wk w' (.conj E F) p)) →
      Walk (.wk w (.conj E F) (.wk w' (.conj E F) p)) (.wk w (.conj E F) (.wk w' (.conj E F) q))) :
    Near E F p q := by
  refine ⟨c,s,fun w h => ?_⟩
  have h' := (plug_good (.wk w (.conj E F) .hole) c s).mp h
  have g := Slim.double_wk_good h rfl
  have g' := Slim.double_wk_good h' rfl
  exact (double_wk g).symm.trans (((e _ _ g.un).un).trans (double_wk g'))

/-! ## A mark on a dead axiom -/

lemma ax_of_dax (h : MGood (dax a b n)) : MGood (.ax a b n) := h.mark

/-- A mark enters two contractions. -/
lemma Route.mark_two (d : Indep a b) (k : y = a ∨ y = b) :
    Route (.mark y (.un .ctr a (.un .ctr b p)))
      (.un .ctr a (.un .ctr b (.mark (2::y) (.mark (3::y) p)))) := by
  rcases k with rfl | rfl
  · exact (Route.rule (.m2un (.inr rfl))).trans
      (((Route.rule (.m2side (.inr rfl) (d.cons_ne 3))).mark.trans
        (Route.rule (.m2side (.inr rfl) (d.cons_ne 2)))).un)
  · exact (Route.rule (.m2side (.inr rfl) d.ne.symm)).trans (Route.rule (.m2un (.inr rfl))).un

/-- A mark on a leg closes the axiom. -/
lemma Route.close (k : y = a ∨ y = b) : Route (.mark y (.ax a b n)) (dax a b n) := by
  rcases k with rfl | rfl
  · exact fun _ => Walk.refl _
  · exact Route.rule .flip

/-- Contract a marked dead axiom with weakened second copies. -/
lemma collapse (k : y = a ∨ y = b) (h : MGood (.un .ctr a (.un .ctr b (.wk (3::a) (.lit n false)
      (.wk (3::b) (.lit n true) (.mark (2::y) (dax (2::a) (2::b) n))))))) (ia : Indep a b) :
    Walk (.un .ctr a (.un .ctr b (.wk (3::a) (.lit n false)
      (.wk (3::b) (.lit n true) (.mark (2::y) (dax (2::a) (2::b) n)))))) (.mark y (dax a b n)) := by
  have e₁ := (Walk.rule .ww h.un.un).un (r := .ctr) (x := b)
  have g₁ := e₁.good h.un
  have e₂ := Walk.rule .o2 g₁
  have ya : dropCopy b 2 (2::y) = if y = b then b else 2::y := by
    rcases k with rfl | rfl
    · rw [ite_eq_right ia.ne]; exact drop_out (deeperR ia.symm 2).1
    · rw [ite_eq_left rfl]; exact drop_append y 2 []
  have r₂ : (MPT.wk (3::a) (.lit n false) (.mark (2::y) (dax (2::a) (2::b) n))).readdress
      (dropCopy b 2) = .wk (3::a) (.lit n false) (.mark (if y = b then b else 2::y)
        (dax (2::a) b n)) := by
    simp only [MPT.readdress,dax,show dropCopy b 2 (2::b) = b from drop_append b 2 [],
      drop_out (deeperR ia.symm 2).1,drop_out (deeperR ia.symm 3).1,ya]
  rw [r₂] at e₂
  have e₃ := (e₁.trans e₂).un (r := .ctr) (x := a)
  have g₃ := e₃.good h
  have e₄ := Walk.rule .o2 g₃
  have r₄ : (MPT.mark (if y = b then b else 2::y) (dax (2::a) b n)).readdress (dropCopy a 2) =
      .mark y (dax a b n) := by
    have yb : dropCopy a 2 (if y = b then b else 2::y) = y := by
      rcases k with rfl | rfl
      · rw [ite_eq_right ia.ne]; exact drop_append y 2 []
      · rw [ite_eq_left rfl]; exact drop_out ia.1
    simp only [MPT.readdress,dax,show dropCopy a 2 (2::a) = a from drop_append a 2 [],
      drop_out ia.1,yb]
  rw [r₄] at e₄
  exact e₃.trans e₄

/-- **A mark on a dead axiom disappears.** -/
theorem near_idem_leaf (k : y = a ∨ y = b) (h : MGood (.mark y (dax a b n))) :
    Near E F (.mark y (dax a b n)) (dax a b n) := by
  have ha : MGood (.ax a b n) := h.mark.mark
  have ab : a ≠ b := ha.1
  have ia : Indep a b := roots_indep ha.2 (by simp [MPT.concl,axOp]) (by simp [MPT.concl,axOp,ab.symm]) ab
  have hy : MGood (.mark y (.ax a b n)) := ⟨⟨ha.1,h.1.2⟩,h.2⟩
  refine Near.symm ⟨rfl,iff_of_true h.mark.1 h.1,fun w g => ?_⟩
  -- the axiom is closed by the mark, and it is contracted with weakened copies
  have a₀ : Walk (.wk w (.conj E F) (dax a b n)) (.wk w (.conj E F) (.mark y (grow a b n))) :=
    ((Route.close k hy).symm.trans (walk_grow ha).symm.mark).wk
  have g₀ := a₀.good g
  have iw : ∀ z, z = a ∨ z = b → Indep w z := fun z m => g.apart z (by
    rcases m with rfl | rfl <;> simp [dax,MPT.concl,axOp,ab.symm])
  have a₁ := Route.intoMark (iw y k).ne g₀
  have g₁ := a₁.good g₀
  have a₂ := (Route.intoUn (iw a (.inl rfl)) g₁.mark).mark (x := y)
  have g₂ := a₂.good g₁
  have a₃ := ((Route.intoUn (iw b (.inr rfl)) g₂.mark.un).un (r := .ctr) (x := a)).mark (x := y)
  have g₃ := a₃.good g₂
  have a₄ := (((Route.undrop g₃.mark.un.un).un (r := .ctr) (x := b)).un (r := .ctr) (x := a)).mark
    (x := y)
  have g₄ := a₄.good g₃
  -- the mark enters both copies
  have a₅ := Route.mark_two ia k g₄
  have g₅ := a₅.good g₄
  have ky (d : ℕ) : d::y = d::a ∨ d::y = d::b := by rcases k with rfl | rfl <;> simp
  have m₃ : (MPT.ax (3::a) (3::b) n).concl (3::y) ≠ none := by
    rcases k with rfl | rfl <;> simp [MPT.concl,axOp,ab.symm]
  have m₂ : (dax (2::a) (2::b) n).concl (2::y) ≠ none := by
    rcases k with rfl | rfl <;> simp [dax,MPT.concl,axOp,ab.symm]
  have wy (d : ℕ) : Indep w (d::y) := deeperR (iw y k) d
  have a₆ := (((Route.kmarkR (wy 3) m₃ g₅.un.un.mark).mark (x := 2::y)).un (r := .ctr) (x := b)).un
    (r := .ctr) (x := a)
  have g₆ := a₆.good g₅
  have a₇ := ((Route.kmarkL (wy 2) m₂ g₆.un.un).un (r := .ctr) (x := b)).un (r := .ctr) (x := a)
  have g₇ := a₇.good g₆
  have a₈ := (((Route.close (ky 3)).kR g₇.un.un).un (r := .ctr) (x := b)).un (r := .ctr) (x := a)
  have g₈ := a₈.good g₇
  -- the first copy stays
  have a₉ := ((swap (p := .mark (2::y) (dax (2::a) (2::b) n)) ⟨trivial,rfl⟩ plain_dax
    g₈.un.un).un (r := .ctr) (x := b)).un (r := .ctr) (x := a)
  have g₉ := a₉.good g₈
  have b₁ := ((Walk.rule .drop g₉.un.un).un (r := .ctr) (x := b)).un (r := .ctr) (x := a)
  have h₁ := b₁.good g₉
  have b₂ := (Route.wun ((iw b (.inr rfl)).not_mem_inputs .ctr) h₁.un).un (r := .ctr) (x := a)
  have h₂ := b₂.good h₁
  have b₃ := Route.wun ((iw a (.inl rfl)).not_mem_inputs .ctr) h₂
  have h₃ := b₃.good h₂
  have b₄ := (collapse k h₃.wk ia).wk (x := w) (A := .conj E F)
  exact a₀.trans (a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans (a₆.trans (a₇.trans (a₈.trans
    (a₉.trans (b₁.trans (b₂.trans (b₃.trans b₄))))))))))))

end PWS.LKStar.Weak.Marked.Tiny
