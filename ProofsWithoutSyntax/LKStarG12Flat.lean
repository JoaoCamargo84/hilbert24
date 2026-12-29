import ProofsWithoutSyntax.LKStarG12Word

/-! # c3: every proof without `∗` is flat

The base case of the exchange of weakenings and marks, and the four schemes that follow. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Erase

variable [Fam]

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked
open PWS.LKStar.Weak.Marked.Small (Two)
open PWS.LKStar.Syn.Need (Nm R sch)
open Letter

variable {p q t u P Q : MPT} {x y z a b : Addr} {A B D : Formula} {r : URule} {n : ℕ}
  {l : Letter} {ω v w : List Letter} {k : Bool}

/-- Weakenings commute with weakenings and marks above `q`. -/
structure Loose (q : MPT) : Prop where
  ww {x y : Addr} {A B : Formula} : Route (.wk y B (.wk x A q)) (.wk x A (.wk y B q))
  mw {x y : Addr} {A : Formula} : MGood (.wk x A (.mark y q)) →
    W (.mark y (.wk x A q)) (.wk x A (.mark y q))

lemma loose_mix : Loose (.mix P Q) := by
  constructor
  · intro x y A B h
    exact (intoMixR.wk.trans intoMixL h).trans (intoMixL.wk.trans intoMixR (law .ww h)).symm
  · intro x y A h
    have g := mark_over h
    by_cases k : P.concl y ≠ none
    · have a := intoMixR.mark (x := y) g
      have c : Route (.mark y (.mix P (.wk x A Q))) _ := keep (.m2mixL k)
      exact (a.trans (c (Route.good a g))).trans ((keep (.m2mixL k)).wk.trans intoMixR h).symm
    · have m : Q.concl y ≠ none := by
        have := h.wk.1.2
        push Not at k
        simpa [MPT.concl,mixOp,k] using this
      exact (intoMixL.mark.trans (markR m) g).trans ((markR m).wk.trans intoMixL h).symm

lemma loose_app_mix : Loose (app ω (.mix P Q)) := by
  have e := Cell.push (ω := ω) (q := Q) (mix_cell (γ := P.concl)) rfl
  constructor
  · intro x y A B h
    exact (e.wk.wk h).trans ((loose_mix.ww (Route.good (e.wk.wk h) h)).trans
      (e.wk.wk (law .ww h)).symm)
  · intro x y A h
    have g := mark_over h
    exact (e.wk.mark g).trans ((loose_mix.mw (Route.good (e.mark.wk h) h)).trans
      (e.mark.wk h).symm)

lemma loose_two (t : Two r) (f : ∀ ω, Loose (app ω p)) : Loose (app ω (.un r x p)) := by
  have c := f (ω.flatMap (lift r x))
  have c1 (l) : Loose (app (l :: ω.flatMap (lift r x)) p) := f _
  have e := push_un (x := x) (p := p) (ω := ω) t
  have o {y : Addr} {A : Formula} {q : MPT} (h : MGood (.wk y A (.un r x q))) : Indep y x :=
    h.apart x (by simp [MPT.concl,unOp,h.wk.1.2.1])
  constructor
  · intro y z A B h
    have h' := law .ww h
    have a := e.wk.wk h
    have a' := e.wk.wk h'
    have g := Route.good a h
    have g' := Route.good a' h'
    have b := (intoUn t (o g.wk)).wk g
    have b' := (intoUn t (o g'.wk)).wk g'
    have i := Route.good b g
    have i' := Route.good b' g'
    have d := intoUn t (o i) i
    have d' := intoUn t (o i') i'
    exact (a.trans (b.trans d)).trans (((c.ww (Route.good d i).un).un).trans
      (a'.trans (b'.trans d')).symm)
  · intro y z A h
    have h' := mark_over h
    have a := e.wk.mark h'
    have a' := e.mark.wk h
    have g := Route.good a h'
    have g' := Route.good a' h
    have b := (intoUn t (o g.mark)).mark g
    have i := Route.good b g
    by_cases s : z = x
    · subst s
      have b' := (m2un t).wk g'
      have i' := Route.good b' g'
      have d' := intoUn t (o i') i'
      have j := (Route.good d' i').un
      have m := (c1 (.mark (i₁ r::z))).mw j
      have m' := (c.mw (mark_over j).mark).mark (x := i₀ r::z)
      exact (a.trans (b.trans (m2un t i))).trans ((m'.trans m).un.trans
        (a'.trans (b'.trans d')).symm)
    · have b' := (m2side t s).wk g'
      have i' := Route.good b' g'
      have d' := intoUn t (o i') i'
      have j := (Route.good d' i').un
      exact (a.trans (b.trans (m2side t s i))).trans ((c.mw j).un.trans
        (a'.trans (b'.trans d')).symm)

lemma app_walk (e : W p q) : ∀ v, W (app v p) (app v q)
  | [] => e
  | .wk _ _ :: v => (app_walk e v).wk
  | .mark _ :: v => (app_walk e v).mark

lemma loose_of (e : W p q) (f : Loose (app ω q)) : Loose (app ω p) := by
  have a := app_walk e ω
  constructor
  · intro x y A B h
    exact a.wk.wk.trans ((f.ww (Route.good a.wk.wk h)).trans a.wk.wk.symm)
  · intro x y A h
    exact a.wk.mark.trans ((f.mw (Route.good a.mark.wk h)).trans a.mark.wk.symm)

/-! ## The leaves -/

lemma leaf_indep (h : MGood (leaf k a b n)) : Indep a b := by
  have c := h.2
  rw [leaf_concl] at c
  have ne : a ≠ b := by cases k; exacts [h.1,h.1.1]
  exact roots_indep c (by simp [MPT.concl,axOp]) (by simp [MPT.concl,axOp,ne.symm]) ne

theorem loose_leaf (h : MGood (leaf k a b n)) : Loose (app ω (leaf k a b n)) := by
  refine loose_of (split_back (leaf_indep h) h).2.symm ?_
  exact loose_two (.inr rfl) fun ω => loose_two (.inr rfl) fun ω => loose_app_mix

/-- A mark on an end of a dead axiom beside another proof has no effect. -/
lemma mark_dead_left : Route (.mark x (.mix (dax x y n) p)) (.mix (dax x y n) p) := by
  intro h
  have a := absorb.mark h
  have b := (keep .m3) (Route.good a h)
  exact a.trans (b.trans (absorb h.mark).symm)

lemma mark_dead_right (f : ∀ ω, Loose (app ω p)) :
    Route (.mark y (.mix (dax x y n) p)) (.mix (dax x y n) p) := by
  intro h
  have a := absorb.mark h
  have g := Route.good a h
  have ne : x ≠ y := h.mark.mix.1.1.1
  have g' : MGood (.wk x (.lit n false) (.mark y (.wk y (.lit n true) p))) :=
    g.build ⟨⟨g.mark.wk.1,by simp [MPT.concl,addRoot]⟩,g.mark.1.2⟩ rfl
  have b := (f [.wk y (.lit n true)]).mw g'
  exact a.trans (b.trans (((keep .m3).wk g').trans (absorb h.mark).symm))

lemma idem_left (h : MGood (.mark a (dax a b n))) : W (.mark a (dax a b n)) (dax a b n) := by
  have d := leaf_indep (k := true) h.mark
  obtain ⟨g,e⟩ := split_back (k := true) d h.mark
  have g₁ : MGood (.mark a (.un .ctr b (.un .ctr a (two true a b n)))) := Route.good e.symm.mark h
  have t : Two .ctr := .inr rfl
  have s : Route (.mark a (.un .ctr b (.un .ctr a (two true a b n))))
      (.un .ctr b (.un .ctr a (two true a b n))) := by
    refine (m2side t d.ne).trans (Route.un ((m2un t).trans (Route.un ?_)))
    refine (mark_dead_left (x := 3::a) (y := 3::b)).mark.trans ?_
    exact comm.mark.trans (mark_dead_left.trans comm)
  exact (e.symm.mark.trans (s g₁)).trans e

lemma idem_right (h : MGood (.mark b (dax a b n))) : W (.mark b (dax a b n)) (dax a b n) := by
  have d := leaf_indep (k := true) h.mark
  obtain ⟨g,e⟩ := split_back (k := true) d h.mark
  have g₁ : MGood (.mark b (.un .ctr b (.un .ctr a (two true a b n)))) := Route.good e.symm.mark h
  have t : Two .ctr := .inr rfl
  have m := g.un.un.mix
  have s : Route (.mark b (.un .ctr b (.un .ctr a (two true a b n))))
      (.un .ctr b (.un .ctr a (two true a b n))) := by
    refine (m2un t).trans (Route.un ?_)
    have c (i : ℕ) : i::b ≠ a := (d.ne_cons i).symm
    refine (m2side t (c 3)).mark.trans ((m2side t (c 2)).trans (Route.un ?_))
    refine (mark_dead_right (x := 3::a) (y := 3::b) (fun _ => loose_leaf m.2)).mark.trans ?_
    exact comm.mark.trans ((mark_dead_right (p := dax (3::a) (3::b) n)
      (fun _ => loose_leaf (k := true) m.1)).trans comm)
  exact (e.symm.mark.trans (s g₁)).trans e

/-- Weakenings only. -/
def wks (l : List (Addr × Formula)) (p : MPT) : MPT := app (l.map fun e => .wk e.1 e.2) p

@[simp] lemma wks_cons {e : Addr × Formula} {l} : wks (e::l) p = .wk e.1 e.2 (wks l p) := rfl
@[simp] lemma wks_nil : wks [] p = p := rfl

lemma wks_walk (e : W p q) (l) : W (wks l p) (wks l q) := app_walk e _

lemma mark_leaf (l : List (Addr × Formula)) (h : MGood (.mark z (wks l (leaf k a b n)))) :
    W (.mark z (wks l (leaf k a b n)))
      (wks l (leaf (k || decide (∀ e ∈ l, e.1 ≠ z)) a b n)) := by
  induction l with
  | nil =>
    have m : z = a ∨ z = b := by
      have := h.1.2
      rw [wks_nil,leaf_concl] at this
      by_contra c; push Not at c
      exact this (by simp [MPT.concl,axOp,c.1,c.2])
    have d := leaf_indep h.mark
    simp only [wks_nil,List.not_mem_nil,false_implies,implies_true,decide_true,Bool.or_true] at h ⊢
    cases k with
    | false =>
      rcases m with rfl | rfl
      · exact .refl _
      · exact (keep .flip) h
    | true =>
      rcases m with rfl | rfl
      · exact idem_left h
      · exact idem_right h
  | cons e l i =>
    obtain ⟨x,A⟩ := e
    by_cases s : z = x
    · subst s
      have : (k || decide (∀ e ∈ (z,A)::l, e.1 ≠ z)) = k := by simp
      rw [this]
      exact (keep .m3) h
    · have : decide (∀ e ∈ (x,A)::l, e.1 ≠ z) = decide (∀ e ∈ l, e.1 ≠ z) := by
        simp [Ne.symm s]
      rw [this]
      have g : MGood (.wk x A (.mark z (wks l (leaf k a b n)))) := law (.m2wk s) h
      have hl : MGood (leaf k a b n) := by
        have : ∀ ω, MGood (app ω (leaf k a b n)) → MGood (leaf k a b n) := by
          intro ω
          induction ω with
          | nil => exact id
          | cons l _ i => cases l with
            | wk => exact fun h => i h.wk
            | mark => exact fun h => i h.mark
        exact this _ h.mark.wk
      exact ((loose_leaf hl).mw g).trans (i g.wk).wk

lemma good_core (h : MGood (app ω p)) : MGood p := by
  induction ω with
  | nil => exact h
  | cons l _ i => cases l with
    | wk => exact i h.wk
    | mark => exact i h.mark

lemma nf_leaf (h : MGood (app ω (leaf k a b n))) :
    ∃ l k', W (app ω (leaf k a b n)) (wks l (leaf k' a b n)) := by
  induction ω with
  | nil => exact ⟨[],k,.refl _⟩
  | cons l ω i =>
    cases l with
    | wk x A =>
      obtain ⟨l,k',e⟩ := i h.wk
      exact ⟨(x,A)::l,k',e.wk⟩
    | mark z =>
      obtain ⟨l,k',e⟩ := i h.mark
      exact ⟨l,_,e.mark.trans (mark_leaf l (Route.good e.mark h))⟩

theorem flat_leaf (h : MGood (leaf k a b n)) : Flat (leaf k a b n) := by
  intro ω
  have L := loose_leaf (ω := ω) h
  refine ⟨L.ww,L.mw,?_,?_⟩
  · intro x y g
    obtain ⟨l,k',e⟩ := nf_leaf g.mark.mark
    have g₁ := Route.good e.mark.mark g
    have g₂ : MGood (.mark x (.mark y (wks l (leaf k' a b n)))) := law .m2comm g₁
    have a₁ := mark_leaf l g₁.mark
    have a₂ := mark_leaf l g₂.mark
    have b₁ := mark_leaf l (Route.good a₁.mark g₁)
    have b₂ := mark_leaf l (Route.good a₂.mark g₂)
    refine (e.mark.mark.trans (a₁.mark.trans b₁)).trans ?_
    rw [Bool.or_right_comm]
    exact (e.mark.mark.trans (a₂.mark.trans b₂)).symm
  · intro x g
    obtain ⟨l,k',e⟩ := nf_leaf g.mark.mark
    have g₁ := Route.good e.mark.mark g
    have a₁ := mark_leaf l g₁.mark
    have b₁ := mark_leaf l (Route.good a₁.mark g₁)
    refine (e.mark.mark.trans (a₁.mark.trans b₁)).trans ?_
    rw [Bool.or_assoc,Bool.or_self]
    exact (e.mark.trans a₁).symm

/-- **Weakenings and marks commute above every proof without `∗`.** -/
theorem flat (h : MGood p) (f : p.StarFree) : Flat p := by
  induction p with
  | ax a b n => exact flat_leaf (k := false) h
  | star => exact f.elim
  | wk x A p i => exact (i h.wk f).put (l := .wk x A)
  | mark x p i => exact (i h.mark f).put (l := .mark x)
  | and x p q i j => exact flat_and (i h.and.1 f.1) (j h.and.2 f.2)
  | mix p q i j => exact flat_bin mix_cell rfl (i h.mix.1 f.1) (j h.mix.2 f.2)
  | un r x p i =>
    have c := i h.un f
    cases r with
    | or₂ => exact flat_two (.inl rfl) c
    | ctr => exact flat_two (.inr rfl) c
    | or₀ B => exact (flat_two (.inl rfl) (c.put (l := .wk (1::x) B))).of_walk (fillR h)
    | or₁ A => exact (flat_two (.inl rfl) (c.put (l := .wk (0::x) A))).of_walk (fillL h)

/-! ## The four schemes -/

lemma ww (h : MGood (.wk y B (.wk x A p))) (f : p.StarFree) :
    W (.wk y B (.wk x A p)) (.wk x A (.wk y B p)) := (flat h.wk.wk f []).ww h

lemma m2wk (n : y ≠ x) (h : MGood (.mark y (.wk x A p))) (f : p.StarFree) :
    W (.mark y (.wk x A p)) (.wk x A (.mark y p)) := (flat h.mark.wk f []).mw (law (.m2wk n) h)

lemma m2comm (h : MGood (.mark y (.mark x p))) (f : p.StarFree) :
    W (.mark y (.mark x p)) (.mark x (.mark y p)) := (flat h.mark.mark f []).mm h

lemma m2idem (h : MGood (.mark x (.mark x p))) (f : p.StarFree) :
    W (.mark x (.mark x p)) (.mark x p) := (flat h.mark.mark f []).one h

end PWS.LKStar.G12.Erase
