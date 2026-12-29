import ProofsWithoutSyntax.LKStarG13TinyNear

/-! # G13 A1: a mark closes an axiom behind weakened roots

`leaf_route` moves the weakenings `L` of a marked axiom to a second copy of the axiom. Then the mark
reaches the first copy. So beside a weakened conjunction the axiom can be closed (`leaf_kill`),
although a mark on a weakened root stays where it is. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Tiny

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Two Plain mMixes_marks grow grow_good growD growD_good indepL indepR
  turn_good drop_good concl_K Nrm kill kill_dax kill_kill kill_congr kill_none concl_kill
  occurs_kill plain_dax)
open PWS.LKStar.Weak.Marked.Slim (wks wks_append wks_plug wks_good concl_wk_self concl_wk_ne wks_base
  wks_cases wks_mem wks_indep)

variable {Γ : ASeq} {p q t u v : MPT} {x y z w w' a b : Addr} {A B C D E F : Formula} {r : URule}
  {n m : ℕ} {f g : Addr → Prop} {l k : List Addr} {L : List (Addr × Formula)}

/-! ## Stacks of weakenings and of marks -/

lemma wks_walk (L) (e : Walk p q) : Walk (wks L p) (wks L q) := by
  obtain ⟨C,h⟩ := wks_plug L; rw [h,h]; exact e.ctx C

lemma marks_plug (l : List Addr) : ∃ C : Context, ∀ t, marks l t = C.plug t := by
  induction l with
  | nil => exact ⟨.hole,fun _ => rfl⟩
  | cons e l i => obtain ⟨C,h⟩ := i; exact ⟨.mark e C,fun t => by simp [marks,h,Context.plug]⟩

lemma marks_walk (l) (e : Walk p q) : Walk (marks l p) (marks l q) := by
  obtain ⟨C,h⟩ := marks_plug l; rw [h,h]; exact e.ctx C

lemma marks_good (h : MGood (marks l t)) : MGood t := by
  obtain ⟨C,e⟩ := marks_plug l; rw [e] at h; exact Context.good h

lemma marks_concl (l : List Addr) (t : MPT) : (marks l t).concl = t.concl := by
  induction l with
  | nil => rfl
  | cons _ _ i => exact i

lemma marks_live (h : MGood (marks l t)) (m : z ∈ l) : t.concl z ≠ none := by
  induction l with
  | nil => simp at m
  | cons e l i =>
    rcases List.mem_cons.mp m with rfl | m
    · have := h.1.2; rwa [marks_concl] at this
    · exact i h.mark m

lemma marks_build (h : MGood t) (m : ∀ z ∈ l, t.concl z ≠ none) : MGood (marks l t) := by
  induction l with
  | nil => exact h
  | cons e l i =>
    have g := i fun z k => m z (List.mem_cons_of_mem _ k)
    exact ⟨⟨g.1,by rw [marks_concl]; exact m e (by simp)⟩,g.2⟩

lemma wk_wks (h : MGood (.wk w C (wks L t))) : Walk (.wk w C (wks L t)) (wks L (.wk w C t)) := by
  induction L with
  | nil => exact .refl _
  | cons e L i =>
    have a := Walk.rule .ww h
    exact a.trans (i (a.good h).wk).wk

lemma wks_wk (h : MGood (wks L (.wk w C t))) : Walk (wks L (.wk w C t)) (.wk w C (wks L t)) := by
  induction L with
  | nil => exact .refl _
  | cons e L i =>
    have a := (i h.wk).wk (x := e.1) (A := e.2)
    exact a.trans (Walk.rule .ww (a.good h))

lemma wk_marks (h : MGood (.wk w C (marks l t))) :
    Walk (.wk w C (marks l t)) (marks l (.wk w C t)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := Route.intoMark (h.apart e h.wk.1.2).ne h
    exact a.trans (i (a.good h).mark).mark

lemma wks_un (h : MGood (wks L (.un r x t))) :
    Walk (wks L (.un r x t)) (.un r x (wks L t)) := by
  induction L with
  | nil => exact .refl _
  | cons e L i =>
    have a := (i h.wk).wk (x := e.1) (A := e.2)
    have k : (wks L (.un r x t)).concl x ≠ none := by
      rw [wks_base h.wk (wks_good h.wk).un_seq]; exact (wks_good h.wk).un_seq
    exact a.trans (Route.intoUn (h.apart x k) (a.good h))

lemma wks_andL (h : MGood (wks L (.and x p q))) :
    Walk (wks L (.and x p q)) (.and x (wks L p) q) := by
  induction L with
  | nil => exact .refl _
  | cons e L i =>
    have a := (i h.wk).wk (x := e.1) (A := e.2)
    have k : (wks L (.and x p q)).concl x ≠ none := by
      rw [wks_base h.wk (wks_good h.wk).and_self]; exact (wks_good h.wk).and_self
    exact a.trans (Route.intoL (h.apart x k) (a.good h))

lemma wks_kL (h : MGood (wks L (K x A B p q))) : Walk (wks L (K x A B p q)) (K x A B (wks L p) q) := by
  have a := wks_andL h
  exact a.trans (wks_wk (a.good h).and.1).andL

lemma marks_un (d : Two r) (n : x ∉ l) (h : MGood (marks l (.un r x p))) :
    Walk (marks l (.un r x p)) (.un r x (marks l p)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i (fun m => n (List.mem_cons_of_mem _ m)) h.mark).mark (x := e)
    exact a.trans (Walk.rule (.m2side d (by rintro rfl; exact n (by simp))) (a.good h))

lemma marks_kL (m : ∀ z ∈ l, p.concl z ≠ none) (h : MGood (marks l (K x A B p q))) :
    Walk (marks l (K x A B p q)) (K x A B (marks l p) q) := by
  have g := marks_good h
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i (fun z k => m z (List.mem_cons_of_mem _ k)) h.mark).mark (x := e)
    exact a.trans (Route.kmarkL (indepL g (m e (by simp)))
      (by rw [marks_concl]; exact m e (by simp)) (a.good h))

/-! ## The leaf -/

/-- An axiom, dead or not. -/
def pt (d : Bool) (a b : Addr) (n : ℕ) : MPT := cond d (dax a b n) (.ax a b n)

lemma pt_concl (d : Bool) : (pt d a b n).concl = axOp a b (.lit n false) (.lit n true) := by
  cases d <;> rfl

lemma pt_ne (d : Bool) (h : MGood (pt d a b n)) : a ≠ b := by cases d; exacts [h.1,h.1.1]

lemma pt_grow (d : Bool) (h : MGood (pt d a b n)) :
    Walk (pt d a b n) (.un .ctr a (.un .ctr b (.wk (2::a) (.lit n false) (.wk (2::b) (.lit n true)
      (pt d (3::a) (3::b) n))))) := by
  cases d
  · exact (walk_grow h).symm
  · exact (walk_growD h).symm

/-- The weakenings stand beside one copy of the axiom, and a mark reaches the other. -/
theorem leaf_route (d : Bool) (k : y = a ∨ y = b) (na : a ∉ l) (nb : b ∉ l)
    (h : MGood (.wk w (.conj E F) (.wk w' (.conj E F) (.mark y (marks l (wks L (pt d a b n))))))) :
    Walk (.wk w (.conj E F) (.wk w' (.conj E F) (.mark y (marks l (wks L (pt d a b n))))))
      (.un .ctr a (.un .ctr b (.wk w (.conj E F) (K w' E F
        (.mark (2::y) (marks l (wks L (dax (2::a) (2::b) n)))) (.mark (3::y) (pt d (3::a) (3::b) n)))))) := by
  have base : MGood (wks L (pt d a b n)) := marks_good h.wk.wk.mark
  have ha : MGood (pt d a b n) := wks_good base
  have ab := pt_ne d ha
  have ca : (pt d a b n).concl a ≠ none := by simp [pt_concl,axOp]
  have cb : (pt d a b n).concl b ≠ none := by simp [pt_concl,axOp,ab.symm]
  have ia : Indep a b := roots_indep ha.2 ca cb ab
  have cL (z) (m : (pt d a b n).concl z ≠ none) : (marks l (wks L (pt d a b n))).concl z ≠ none := by
    rw [marks_concl,wks_base base m]; exact m
  -- marked roots are weakened
  have ml : ∀ z ∈ l, ∃ C, (z,C) ∈ L := by
    intro z m
    obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp (marks_live h.wk.wk.mark m)
    rcases wks_cases hC with i | i
    · exact ⟨C,i⟩
    · exfalso
      simp only [pt_concl,axOp] at i
      split_ifs at i with e₁ e₂
      · exact na (e₁ ▸ m)
      · exact nb (e₂ ▸ m)
  -- one weakened conjunction goes to the axiom
  have a₁ := (Route.intoMark (h.wk.apart y h.wk.wk.1.2).ne h.wk)
  have h₁ := a₁.good h.wk
  have a₂ := (wk_marks h₁.mark).mark (x := y)
  have h₂ := a₂.good h₁
  have a₃ := (marks_walk l (wk_wks (marks_good h₂.mark))).mark (x := y)
  have h₃ := a₃.good h₂
  have g₃ := wks_good (marks_good h₃.mark)
  have iw : ∀ z, (pt d a b n).concl z ≠ none → Indep w' z := fun z m => g₃.apart z m
  -- the axiom is contracted with weakened copies
  have b₁ := (pt_grow d ha).wk (x := w') (A := .conj E F)
  have k₁ := b₁.good g₃
  have b₂ := Route.intoUn (iw a ca) k₁
  have k₂ := b₂.good k₁
  have b₃ := (Route.intoUn (iw b cb) k₂.un).un (r := .ctr) (x := a)
  have k₃ := b₃.good k₂
  have b₄ := ((Route.undrop k₃.un.un).un (r := .ctr) (x := b)).un (r := .ctr) (x := a)
  have a₄ := (marks_walk l (wks_walk L (b₁.trans (b₂.trans (b₃.trans b₄))))).mark (x := y)
  have h₄ := a₄.good h₃
  -- the weakenings go to the first copy
  have g₄ := marks_good h₄.mark
  have c₁ := wks_un g₄
  have k₁' := c₁.good g₄
  have c₂ := (wks_un k₁'.un).un (r := .ctr) (x := a)
  have k₂' := c₂.good k₁'
  have c₃ := ((wks_kL k₂'.un.un).un (r := .ctr) (x := b)).un (r := .ctr) (x := a)
  have a₅ := (marks_walk l (c₁.trans (c₂.trans c₃))).mark (x := y)
  have h₅ := a₅.good h₄
  -- so do the other marks
  have d₁ := marks_un (.inr rfl) na h₅.mark
  have j₁ := d₁.good h₅.mark
  have d₂ := (marks_un (.inr rfl) nb j₁.un).un (r := .ctr) (x := a)
  have j₂ := d₂.good j₁
  have live : ∀ z ∈ l, (wks L (dax (2::a) (2::b) n)).concl z ≠ none := by
    intro z m
    obtain ⟨C,hC⟩ := ml z m
    rw [wks_mem (marks_good j₂.un.un).and.1.wk hC]; simp
  have d₃ := ((marks_kL live j₂.un.un).un (r := .ctr) (x := b)).un (r := .ctr) (x := a)
  have a₆ := (d₁.trans (d₂.trans d₃)).mark (x := y)
  have h₆ := a₆.good h₅
  -- the mark enters both copies
  have a₇ := Route.mark_two ia k h₆
  have h₇ := a₇.good h₆
  have yy : (pt d a b n).concl y ≠ none := by rcases k with rfl | rfl <;> assumption
  have m₃ : (pt d (3::a) (3::b) n).concl (3::y) ≠ none := by
    rw [pt_concl]; rcases k with rfl | rfl <;> simp [axOp,ab.symm]
  have m₂ : (marks l (wks L (dax (2::a) (2::b) n))).concl (2::y) ≠ none := by
    have o : (dax (2::a) (2::b) n).concl (2::y) ≠ none := by
      rcases k with rfl | rfl <;> simp [dax,MPT.concl,axOp,ab.symm]
    rw [marks_concl,wks_base (marks_good h₇.un.un.mark.mark.and.1.wk) o]; exact o
  have e₁ := ((Route.kmarkR (deeperR (iw y yy) 3) m₃ h₇.un.un.mark).mark (x := 2::y))
  have q₁ := e₁.good h₇.un.un
  have e₂ := Route.kmarkL (deeperR (iw y yy) 2) m₂ q₁
  have a₈ := ((e₁.trans e₂).un (r := .ctr) (x := b)).un (r := .ctr) (x := a)
  -- the other weakened conjunction enters last
  have s := (a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans (a₆.trans (a₇.trans a₈))))))).wk
    (x := w) (A := .conj E F)
  have hs := s.good h
  have i₁ := Route.intoUn (hs.apart a hs.wk.un_seq) hs
  have o₁ := i₁.good hs
  have i₂ := (Route.intoUn (o₁.un.apart b o₁.un.wk.un_seq) o₁.un).un (r := .ctr) (x := a)
  exact s.trans (i₁.trans i₂)

lemma layers_same (c : p.concl = q.concl) (s : p.WF ↔ q.WF) :
    (MPT.mark y (marks l (wks L p))).concl = (MPT.mark y (marks l (wks L q))).concl ∧
      ((MPT.mark y (marks l (wks L p))).WF ↔ (MPT.mark y (marks l (wks L q))).WF) := by
  obtain ⟨C,hC⟩ := wks_plug L
  obtain ⟨D,hD⟩ := marks_plug l
  rw [hC,hC,hD,hD]
  have c₁ := plug_concl C c
  have s₁ := plug_wf C c s
  have c₂ := plug_concl D c₁
  exact ⟨c₂,plug_wf (.mark y .hole) c₂ (plug_wf D c₁ s₁)⟩

/-- **A marked axiom can be closed beside a weakened conjunction**, whatever is weakened there. -/
theorem leaf_kill (k : y = a ∨ y = b) (na : a ∉ l) (nb : b ∉ l)
    (h : MGood (.mark y (marks l (wks L (.ax a b n))))) :
    Near E F (.mark y (marks l (wks L (.ax a b n)))) (.mark y (marks l (wks L (dax a b n)))) := by
  have hab : MGood (.ax a b n) := wks_good (marks_good h.mark)
  obtain ⟨c,s⟩ := layers_same (y := y) (l := l) (L := L) (p := .ax a b n) (q := dax a b n) rfl
    (iff_of_true hab.1 ⟨hab.1,by simp [MPT.concl,axOp]⟩)
  refine Near.dup c s fun w w' g => ?_
  have g' : MGood (.wk w (.conj E F) (.wk w' (.conj E F) (.mark y (marks l (wks L (dax a b n)))))) :=
    (plug_good (.wk w (.conj E F) (.wk w' (.conj E F) .hole)) c s).mp g
  have e := leaf_route false k na nb g
  have e' := leaf_route true k na nb g'
  have ky : 3::y = 3::a ∨ 3::y = 3::b := by rcases k with rfl | rfl <;> simp
  have o := (e.good g).un.un
  have m : MGood (.mark (3::y) (.ax (3::a) (3::b) n)) := o.wk.and.2.wk
  have m' : MGood (.mark (3::y) (dax (3::a) (3::b) n)) := (e'.good g').un.un.wk.and.2.wk
  have near : Near E F (.mark (3::y) (.ax (3::a) (3::b) n)) (.mark (3::y) (dax (3::a) (3::b) n)) :=
    (Near.route (Route.close ky) m).trans (near_idem_leaf ky m').symm
  have mid := (near.wk (x := 1::w') (A := F)).andR (x := w')
    (t := .wk (0::w') E (.mark (2::y) (marks l (wks L (dax (2::a) (2::b) n))))) |>.2.2 w o
  exact e.trans ((mid.un.un).trans e'.symm)

end PWS.LKStar.Weak.Marked.Tiny
