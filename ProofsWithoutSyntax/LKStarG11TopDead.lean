import ProofsWithoutSyntax.LKStarG11TopSlide

/-! # Dead subproofs under each rule, with units

The port of `LKStarG9LinearDead`. A dead subproof now needs a substitute beside two fresh
literals and one beside a fresh ⊤. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked.Free

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Marked
open PWS.LKStar.Units.Structural.Syn (starFree_readdress)

variable {ι κ : Type} {t p q u v w : MPT} {x y z : Addr} {A B : Formula} {r : URule}
  {S : Set Addr} {l : List Addr}

/-! ## Rules read backwards -/

lemma back (w : p.WF) (c : p.concl = q.concl) (h : MGood q) (m : FRule p q) : FEq q p :=
  (FEq.single m ⟨w, by rw [c]; exact h.2⟩).symm

lemma seq_pad (b : y ∉ Inputs r x) : r.seq x (MPT.wk y A p).concl = r.seq x p.concl := by
  have k (d : ℕ) (hd : d ∈ r.digits) : (MPT.wk y A p).concl (d::x) = p.concl (d::x) := by
    have : d::x ≠ y := by rintro rfl; exact b (List.mem_map.mpr ⟨d, hd, rfl⟩)
    simp [MPT.concl, addRoot, this]
  cases r <;> simp only [URule.seq] <;> simp only [URule.digits] at k <;>
    simp [k 0, k 1, k 2, k 3] <;> grind

lemma back_wun (h : MGood (.wk y A (.un r x p))) :
    FEq (.wk y A (.un r x p)) (.un r x (.wk y A p)) := by
  have nx : y ≠ x := by rintro rfl; exact h.wk.un_seq h.1.2
  have hx : (MPT.wk y A (.un r x p)).concl x ≠ none := by
    have := h.wk.un_seq
    simpa [MPT.concl, addRoot, nx.symm] using this
  have hy : (MPT.wk y A (.un r x p)).concl y ≠ none := by simp [MPT.concl, addRoot]
  have b : y ∉ Inputs r x := by
    intro m
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp m
    exact nx (h.2 x (d::x) hx hy (List.suffix_cons _ _)).symm
  have py : p.concl y = none := by
    have := h.1.2
    simpa only [MPT.concl, unOp_of_ne _ _ nx b] using this
  have px : (MPT.wk y A p).concl x = none := by
    simpa [MPT.concl, addRoot, nx.symm] using h.wk.1.2.2
  refine back ⟨⟨h.1.1.1, py⟩, by rw [seq_pad b]; exact h.1.1.2.1, px⟩ ?_ h (.wun b)
  change unOp r x (r.seq x (MPT.wk y A p).concl) (MPT.wk y A p).concl = _
  rw [seq_pad b]
  funext z
  by_cases e : z = x
  · subst e; simp [MPT.concl, addRoot, nx.symm]
  by_cases i : z ∈ Inputs r x
  · have : z ≠ y := by rintro rfl; exact b i
    rw [unOp_input _ _ i]
    simp only [MPT.concl, addRoot, ite_eq_right this]
    exact (unOp_input _ _ i).symm
  · rw [unOp_of_ne _ _ e i]
    simp only [MPT.concl, addRoot, unOp_of_ne _ _ e i]

lemma back_wmixL (h : MGood (.wk y A (.mix p q))) :
    FEq (.wk y A (.mix p q)) (.mix (.wk y A p) q) := by
  obtain ⟨⟨a, b, d⟩, n⟩ := h.1
  have np : p.concl y = none := by by_contra m; exact mix_ne_none_left m n
  have nq : q.concl y = none := by by_contra m; exact mix_ne_none_right m n
  refine back ⟨⟨a, np⟩, b, fun z => ?_⟩ ?_ h .wmixL
  · by_cases e : z = y
    · subst e; exact .inr nq
    · simpa [MPT.concl, addRoot, e] using d z
  · funext z
    by_cases e : z = y <;> simp [MPT.concl, addRoot, mixOp, e]

lemma back_wmixR (h : MGood (.wk y A (.mix p q))) :
    FEq (.wk y A (.mix p q)) (.mix p (.wk y A q)) := by
  obtain ⟨⟨a, b, d⟩, n⟩ := h.1
  have np : p.concl y = none := by by_contra m; exact mix_ne_none_left m n
  have nq : q.concl y = none := by by_contra m; exact mix_ne_none_right m n
  refine back ⟨a, ⟨b, nq⟩, fun z => ?_⟩ ?_ h .wmixR
  · by_cases e : z = y
    · subst e; exact .inl np
    · simpa [MPT.concl, addRoot, e] using d z
  · funext z
    by_cases e : z = y <;> simp [MPT.concl, addRoot, mixOp, e, np]

lemma wk_and_facts (h : MGood (.wk y A (.and x p q))) :
    y ≠ x ∧ y ≠ 0::x ∧ y ≠ 1::x ∧ p.concl y = none ∧ q.concl y = none := by
  have nx : y ≠ x := by rintro rfl; exact h.wk.and_self h.1.2
  have hx : (MPT.wk y A (.and x p q)).concl x ≠ none := by
    have := h.wk.and_self
    simpa [MPT.concl, addRoot, nx.symm] using this
  have hy : (MPT.wk y A (.and x p q)).concl y ≠ none := by simp [MPT.concl, addRoot]
  have k (d : ℕ) : y ≠ d::x := by
    rintro rfl
    exact nx (h.2 x (d::x) hx hy (List.suffix_cons _ _)).symm
  have := h.1.2
  simp only [MPT.concl, andOp_of_ne _ _ _ nx (k 0) (k 1), Option.or_eq_none_iff] at this
  exact ⟨nx, k 0, k 1, this⟩

lemma back_wandL (h : MGood (.wk y A (.and x p q))) :
    FEq (.wk y A (.and x p q)) (.and x (.wk y A p) q) := by
  obtain ⟨nx, n0, n1, np, nq⟩ := wk_and_facts h
  obtain ⟨a, b, l, r, px, qx, d⟩ := h.1.1
  refine back ⟨⟨a, np⟩, b, ?_, r, ?_, qx, fun z => ?_⟩ ?_ h (.wandL n0)
  · simpa [MPT.concl, addRoot, n0.symm] using l
  · simpa [MPT.concl, addRoot, nx.symm] using px
  · by_cases e : z = y
    · subst e; exact .inr nq
    · simpa [MPT.concl, addRoot, e] using d z
  · funext z
    by_cases e : z = y
    · subst e; simp [MPT.concl, addRoot, andOp, nx, n0, n1]
    · by_cases e' : z = x <;> simp [MPT.concl, addRoot, andOp, e, e', andSeq, andV, n0.symm, nx.symm]

lemma back_wandR (h : MGood (.wk y A (.and x p q))) :
    FEq (.wk y A (.and x p q)) (.and x p (.wk y A q)) := by
  obtain ⟨nx, n0, n1, np, nq⟩ := wk_and_facts h
  obtain ⟨a, b, l, r, px, qx, d⟩ := h.1.1
  refine back ⟨a, ⟨b, nq⟩, l, ?_, px, ?_, fun z => ?_⟩ ?_ h (.wandR n1)
  · simpa [MPT.concl, addRoot, n1.symm] using r
  · simpa [MPT.concl, addRoot, nx.symm] using qx
  · by_cases e : z = y
    · subst e; exact .inl np
    · simpa [MPT.concl, addRoot, e] using d z
  · funext z
    by_cases e : z = y
    · subst e; simp [MPT.concl, addRoot, andOp, nx, n0, n1, np]
    · by_cases e' : z = x <;> simp [MPT.concl, addRoot, andOp, e, e', andSeq, andV, n1.symm, nx.symm]

/-! ## Marks on a dead part -/

lemma zero_marks (n : Zero p) : ∀ l : List Addr, (∀ z ∈ l, p.concl z ≠ none) → FEq p (marks l p)
  | [], _ => FEq.refl _
  | y::l, h => (n.1 y (h y (by simp))).trans (zero_marks n l (fun z m => h z (by simp [m]))).mark

lemma mark_good (h : MGood p) (m : p.concl y ≠ none) : MGood (.mark y p) := ⟨⟨h.1, m⟩, h.2⟩

lemma dax_mark {n : ℕ} (h : MGood (dax x y n)) (m : (dax x y n).concl z ≠ none) :
    FEq (dax x y n) (.mark z (dax x y n)) := by
  have w : z = x ∨ z = y := by
    simp only [dax, MPT.concl, axOp] at m
    split_ifs at m <;> grind
  rcases w with rfl | rfl
  · exact (FEq.single .m2idem (mark_good h m)).symm
  · have g : MGood (.mark z (.ax x z n)) := mark_good h.mark m
    have e := FEq.single (.flip (x := x) (y := z) (n := n)) g
    exact (e.symm.trans (FEq.single .m2idem (mark_good g m)).symm).trans e.mark

lemma zero_dax {n : ℕ} (h : MGood (dax x y n)) : Zero (dax x y n) :=
  ⟨fun _ m => dax_mark h m, fun a b m g =>
    ⟨_, FEq.single (.exch (a := a) (b := b) (x := x) (y := y) (m := m) (n := n)) g,
      .wk (.wk .base)⟩, fun _ g => ⟨_, FEq.single .exchT g, .wk (.wk .base)⟩⟩

lemma zero_dt (h : MGood (dt x)) : Zero (dt x) := by
  refine ⟨fun z m => ?_, fun a b n g => ?_, fun _ g => ⟨_, FEq.single .exchTT g, .wk .base⟩⟩
  · have e : z = x := by
      simp only [dt, MPT.concl, oneOp] at m
      split_ifs at m <;> grind
    subst e
    exact (FEq.single .m2idem (mark_good h m)).symm
  · have bx : b ≠ x := by
      rintro rfl; have := g.wk.1.2; simp [dt, MPT.concl, oneOp] at this
    have ab : a ≠ b := by
      rintro rfl; have := g.1.2; simp [MPT.concl, addRoot] at this
    have ax : a ≠ x := by
      rintro rfl; have := g.1.2; simp [dt, MPT.concl, addRoot, oneOp, ab] at this
    have c : (MPT.wk x .top (dax a b n)).concl =
        (MPT.wk a (.lit n false) (.wk b (.lit n true) (dt x))).concl := by
      funext z
      by_cases za : z = a
      · subst za; simp [dax, dt, MPT.concl, addRoot, axOp, oneOp, ax]
      by_cases zb : z = b
      · subst zb; simp [dax, dt, MPT.concl, addRoot, axOp, oneOp, bx, za]
      by_cases zx : z = x
      · subst zx; simp [dax, dt, MPT.concl, addRoot, axOp, oneOp, za, zb]
      simp [dax, dt, MPT.concl, addRoot, axOp, oneOp, za, zb, zx]
    have w : (MPT.wk x .top (dax a b n)).WF :=
      ⟨⟨ab, by simp [MPT.concl, axOp]⟩, by simp [dax, MPT.concl, axOp, ax.symm, bx.symm]⟩
    exact ⟨_, back w c g .exchT, .wk .base⟩

lemma zero_wk (h : MGood (.wk x A t)) (n : Zero t) : Zero (.wk x A t) := by
  refine ⟨fun y m => ?_, fun a b k g => ?_, fun a g => ?_⟩
  · by_cases e : y = x
    · subst e; exact (FEq.single .m3 (mark_good h m)).symm
    · have m' : t.concl y ≠ none := by simpa [MPT.concl, addRoot, e] using m
      exact (n.1 y m').wk.trans (FEq.single (.m2wk e) (mark_good h m)).symm
  · have e₁ := (FEq.single .ww g.wk).wk (x := a) (A := .lit k false)
    have e₂ := FEq.single .ww (e₁.good g)
    have e := e₁.trans e₂
    exact .pre e (n.2.1 a b k (e.good g).wk).wk
  · have e := FEq.single .ww g
    exact .pre e (n.2.2 a (e.good g).wk).wk

/-! ## Supply under the rules -/

/-- A rule all of whose inputs are weakened disappears. -/
lemma strip_un (h : MGood (.un r x v)) (s : Pads u v)
    (n : ∀ z, u.concl z ≠ none → ¬ x <:+ z) (fix : u.readdress (dropCopy x 3) = u) :
    Normal (.un r x v) u := by
  have none' (d : ℕ) : u.concl (d::x) = none := by
    by_contra m; exact n _ m (List.suffix_cons _ _)
  have ex (d : ℕ) (hd : d ∈ r.digits) := s.expose h.un (none' d)
    (URule.input_ne_none h.1.2.1 (List.mem_map.mpr ⟨d, hd, rfl⟩))
  cases r with
  | or₀ B =>
    obtain ⟨w, l, e⟩ := ex 0 (by simp [URule.digits])
    have m := e.un (r := .or₀ B) (x := x)
    exact ⟨_, m.trans (FEq.single .o3c (m.good h)), .wk l⟩
  | or₁ B =>
    obtain ⟨w, l, e⟩ := ex 1 (by simp [URule.digits])
    have m := e.un (r := .or₁ B) (x := x)
    exact ⟨_, m.trans (FEq.single .o3d (m.good h)), .wk l⟩
  | or₂ =>
    obtain ⟨w, l, e⟩ := ex 0 (by simp [URule.digits])
    have m := e.un (r := .or₂) (x := x)
    have m' := m.trans (FEq.single .o3a (m.good h))
    have g := m'.good h
    obtain ⟨w', l', e'⟩ := l.expose g.un (none' 1)
      (URule.input_ne_none g.1.2.1 (by simp [URule.digits]))
    have k := m'.trans e'.un
    exact ⟨_, k.trans (FEq.single .o3d (k.good h)), .wk l'⟩
  | ctr =>
    have := pads_copy (.inl ⟨rfl, rfl⟩) h s (none' 2)
    rwa [fix] at this

lemma zero_un (h : MGood (.un r x p)) (n : Zero p) : Zero (.un r x p) := by
  refine ⟨fun y m => ?_, fun a b k g => ?_, fun a g => ?_⟩
  · by_cases e : y = x
    · subst e
      have := zero_marks n (Inputs r y) (fun z hz => URule.input_ne_none h.1.2.1 hz)
      exact this.un.trans (FEq.single .m2un (mark_good h m)).symm
    · have m' : p.concl y ≠ none := by
        have i : y ∉ Inputs r x := by
          intro i; exact m (by simpa [MPT.concl] using unOp_input _ _ i)
        simpa only [MPT.concl, unOp_of_ne _ _ e i] using m
      exact (n.1 y m').un.trans (FEq.single (.m2side e) (mark_good h m)).symm
  · have e₁ := (back_wun g.wk).wk (x := a) (A := .lit k false)
    have g₁ := e₁.good g
    have e := e₁.trans (back_wun g₁)
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := n.2.1 a b k g₂.un
    have E := e.trans f.un
    have hx : (MPT.wk a (.lit k false) (.wk b (.lit k true) (.un r x p))).concl x ≠ none := by
      rw [e.structural.2]; exact g₂.un_seq
    have c (z) (m : (dax a b k).concl z ≠ none) : ¬ x <:+ z := by
      intro sfx
      have w : z = a ∨ z = b := by
        simp only [dax, MPT.concl, axOp] at m
        split_ifs at m <;> grind
      have hz : (MPT.wk a (.lit k false) (.wk b (.lit k true) (.un r x p))).concl z ≠ none := by
        rcases w with rfl | rfl
        · simp [MPT.concl, addRoot]
        · by_cases i : z = a <;> simp [MPT.concl, addRoot, i]
      have eq := g.2 x z hx hz sfx
      subst eq
      have := h.un_seq
      rcases w with rfl | rfl
      · have := g.1.2
        simp only [MPT.concl, addRoot] at this
        split_ifs at this
        exact h.un_seq this
      · exact h.un_seq g.wk.1.2
    have ha : (dax a b k).concl a ≠ none := by simp [dax, MPT.concl, axOp]
    have hb : (dax a b k).concl b ≠ none := by
      simp only [dax, MPT.concl, axOp]; split_ifs <;> simp_all
    refine .pre E (strip_un (E.good g) s c ?_)
    simp only [dax, MPT.readdress, drop_out (c a ha), drop_out (c b hb)]
  · have e := back_wun g
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := n.2.2 a g₂.un
    have E := e.trans f.un
    have c : ¬ x <:+ a := by
      intro sfx
      have hx : (MPT.wk a .top (.un r x p)).concl x ≠ none := by
        rw [e.structural.2]; exact g₂.un_seq
      have eq := g.2 x a hx (by simp [MPT.concl, addRoot]) sfx
      subst eq
      exact h.un_seq g.1.2
    refine .pre E (strip_un (E.good g) s (fun z m => ?_) ?_)
    · have : z = a := by
        simp only [dt, MPT.concl, oneOp] at m
        split_ifs at m <;> grind
      exact this ▸ c
    · simp only [dt, MPT.readdress, drop_out c]

/-- Weakenings may be taken from a stack above a dead axiom beside a proof. -/
lemma absorb_stack {a b : Addr} {k : ℕ} (h : MGood (.mix v q)) (s : Pads (dax a b k) v) :
    Normal (.mix v q) q := by
  refine s.through (.mixL .hole q) h (fun _ _ _ _ _ => .wmixL) (fun g => ?_)
  exact ⟨_, FEq.single .absorb g, .wk (.wk .base)⟩

lemma absorb_stackT {a : Addr} (h : MGood (.mix v q)) (s : Pads (dt a) v) :
    Normal (.mix v q) q := by
  refine s.through (.mixL .hole q) h (fun _ _ _ _ _ => .wmixL) (fun g => ?_)
  exact ⟨_, FEq.single .absorbT g, .wk .base⟩

lemma zero_mix (h : MGood (.mix p q)) (n : Zero p) (m : Zero q) : Zero (.mix p q) := by
  refine ⟨fun y k => ?_, fun a b k g => ?_, fun a g => ?_⟩
  · by_cases e : p.concl y ≠ none
    · exact (n.1 y e).mixL.trans (FEq.single (.m2mixL e) (mark_good h k)).symm
    · have e' : q.concl y ≠ none := by
        simpa [MPT.concl, mixOp, not_not.mp e] using k
      exact (m.1 y e').mixR.trans (FEq.single (.m2mixR e') (mark_good h k)).symm
  · have e₁ := (back_wmixR g.wk).wk (x := a) (A := .lit k false)
    have e := e₁.trans (back_wmixR (e₁.good g))
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := m.2.1 a b k g₂.mix.2
    have E := e.trans f.mixR
    apply Normal.pre E
    refine s.through (.mixR p .hole) (E.good g) (fun _ _ _ _ _ => .wmixR) (fun g₃ => ?_)
    -- the dead axiom now supplies its own two ports to `p`
    have c := FEq.rot (.mixComm g₃)
    have d := c.trans (FEq.single .absorb (c.good g₃))
    exact .pre d (n.2.1 a b k (d.good g₃))
  · have e := back_wmixR g
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := m.2.2 a g₂.mix.2
    have E := e.trans f.mixR
    apply Normal.pre E
    refine s.through (.mixR p .hole) (E.good g) (fun _ _ _ _ _ => .wmixR) (fun g₃ => ?_)
    have c := FEq.rot (.mixComm g₃)
    have d := c.trans (FEq.single .absorbT (c.good g₃))
    exact .pre d (n.2.2 a (d.good g₃))

/-! ## The four sliders -/

lemma assoc_back (h : MGood (.mix p (.mix q t))) :
    FEq (.mix p (.mix q t)) (.mix (.mix p q) t) := by
  have a := FEq.rot (.mixComm h)
  have b := a.trans (FEq.rot (.mixAssoc (a.good h)))
  have c := b.trans (FEq.rot (.mixComm (b.good h)))
  have d := c.trans (FEq.rot (.mixAssoc (c.good h)))
  exact d.trans (FEq.rot (.mixComm (d.good h)))

lemma and_mixR_back (h : MGood (.and x p (.mix q t))) (m : q.concl (1::x) ≠ none) :
    FEq (.and x p (.mix q t)) (.mix (.and x p q) t) := by
  have H := h
  obtain ⟨⟨wp, ⟨wq, wt, dq⟩, l, r, px, qx, d⟩, i⟩ := H
  have qx' : q.concl x = none ∧ t.concl x = none := by
    simpa [MPT.concl, mixOp, Option.or_eq_none_iff] using qx
  have t1 : t.concl (1::x) = none := (dq _).resolve_left m
  have t0 : t.concl (0::x) = none := by
    by_contra k; exact l ((d _).resolve_right (mix_ne_none_right k))
  have dpq : Disj p.concl q.concl := fun z => (d z).imp_right fun e => by
    by_contra k; exact mix_ne_none_left k e
  have dpt : Disj p.concl t.concl := fun z => (d z).imp_right fun e => by
    by_contra k; exact mix_ne_none_right k e
  have w : (MPT.mix (.and x p q) t).WF := by
    refine ⟨⟨wp, wq, l, m, px, qx'.1, dpq⟩, wt, fun z => ?_⟩
    by_cases a : z = x
    · subst a; exact .inr qx'.2
    by_cases b : z = 0::x
    · subst b; exact .inr t0
    by_cases c : z = 1::x
    · subst c; exact .inr t1
    rcases hz : t.concl z with _ | T
    · exact .inr rfl
    · left
      have e₁ := (dpt z).resolve_right (by simp [hz])
      have e₂ := (dq z).resolve_right (by simp [hz])
      simp [MPT.concl, andOp, a, b, c, e₁, e₂]
  have c : (MPT.mix (.and x p q) t).concl = (MPT.and x p (.mix q t)).concl := by
    funext z
    by_cases a : z = x
    · subst a
      rcases e : q.concl (1::z) with _ | Q
      · exact (m e).elim
      · simp [MPT.concl, andOp, mixOp, andSeq, andV, e, qx'.2]
    by_cases b : z = 0::x
    · subst b; simp [MPT.concl, andOp, mixOp, t0]
    by_cases c : z = 1::x
    · subst c; simp [MPT.concl, andOp, mixOp, t1]
    simp [MPT.concl, andOp, mixOp, a, b, c, Option.or_assoc]
  exact (FEq.rot (.ma01 ⟨w, by rw [c]; exact i⟩)).symm

lemma and_mixL_back (h : MGood (.and x (.mix q t) p)) (m : q.concl (0::x) ≠ none) :
    FEq (.and x (.mix q t) p) (.mix (.and x q p) t) := by
  have H := h
  obtain ⟨⟨⟨wq, wt, dq⟩, wp, r, l, qx, px, d⟩, i⟩ := H
  have qx' : q.concl x = none ∧ t.concl x = none := by
    simpa [MPT.concl, mixOp, Option.or_eq_none_iff] using qx
  have t0 : t.concl (0::x) = none := (dq _).resolve_left m
  have t1 : t.concl (1::x) = none := by
    by_contra k; exact l ((d _).resolve_left (mix_ne_none_right k))
  have dqp : Disj q.concl p.concl := fun z => (d z).imp_left fun e => by
    by_contra k; exact mix_ne_none_left k e
  have dtp : Disj t.concl p.concl := fun z => (d z).imp_left fun e => by
    by_contra k; exact mix_ne_none_right k e
  have w : (MPT.mix (.and x q p) t).WF := by
    refine ⟨⟨wq, wp, m, l, qx'.1, px, dqp⟩, wt, fun z => ?_⟩
    by_cases a : z = x
    · subst a; exact .inr qx'.2
    by_cases b : z = 0::x
    · subst b; exact .inr t0
    by_cases c : z = 1::x
    · subst c; exact .inr t1
    rcases hz : t.concl z with _ | T
    · exact .inr rfl
    · left
      have e₁ := (dtp z).resolve_left (by simp [hz])
      have e₂ := (dq z).resolve_right (by simp [hz])
      simp [MPT.concl, andOp, a, b, c, e₁, e₂]
  have c : (MPT.mix (.and x q p) t).concl = (MPT.and x (.mix q t) p).concl := by
    funext z
    by_cases a : z = x
    · subst a
      rcases e : q.concl (0::z) with _ | Q
      · exact (m e).elim
      · simp [MPT.concl, andOp, mixOp, andSeq, andV, e, qx'.2]
    by_cases b : z = 0::x
    · subst b; simp [MPT.concl, andOp, mixOp, t0]
    by_cases c : z = 1::x
    · subst c; simp [MPT.concl, andOp, mixOp, t1]
    rcases dq z with e | e <;> rcases dtp z with e' | e' <;>
      simp [MPT.concl, andOp, mixOp, a, b, c, e, e']
  exact (FEq.rot (.ma00 ⟨w, by rw [c]; exact i⟩)).symm

/-- A dead part beside a proof under Mix. -/
lemma slider_mix (n : Zero q) : Slider (fun ρ => .mix ρ q) where
  good h := h.mix.1
  map e := e.mixL
  wk h := FEq.single .wmixL h
  un h := FEq.rot (.mixL h)
  mark h := (FEq.single (.m2mixL h.1.1.2) ⟨⟨⟨h.1.1.1, h.1.2.1, h.1.2.2⟩,
    mix_ne_none_left h.1.1.2⟩, h.2⟩).symm
  mix {t s} h := by
    have a := FEq.rot (.mixAssoc h)
    have b := a.trans (FEq.rot (.mixComm (a.good h).mix.2)).mixR
    exact b.trans (assoc_back (b.good h))
  and h := FEq.rot (.ma00 h)
  base {a b k ρ} g := by
    have e₁ := (back_wmixR g.wk).wk (x := a) (A := .lit k false)
    have e := e₁.trans (back_wmixR (e₁.good g))
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := n.2.1 a b k g₂.mix.2
    have E := e.trans f.mixR
    have E' := E.trans (FEq.rot (.mixComm (E.good g)))
    exact .pre E' (absorb_stack (E'.good g) s)
  baseT {a ρ} g := by
    have e := back_wmixR g
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := n.2.2 a g₂.mix.2
    have E := e.trans f.mixR
    have E' := E.trans (FEq.rot (.mixComm (E.good g)))
    exact .pre E' (absorb_stackT (E'.good g) s)

lemma mixR_dead (wid : pol.wide = true) (o : p.StarFree) (h : MGood (.mix p q)) (n : Zero q) : Normal (.mix p q) p :=
  leaf_slide wid (slider_mix n) o h

lemma mixL_dead (wid : pol.wide = true) (o : q.StarFree) (h : MGood (.mix p q)) (n : Zero p) : Normal (.mix p q) q := by
  have c := FEq.rot (.mixComm h)
  exact .pre c (mixR_dead wid o (c.good h) n)

lemma indep_un {F : MPT} (h : MGood F) (hx : F.concl x ≠ none) (hy : F.concl y ≠ none)
    (n : x ≠ y) : Indep x y :=
  ⟨fun e => n (h.2 x y hx hy e), fun e => n (h.2 y x hy hx e).symm⟩

/-- Side addresses of an input of a conjunction survive in its conclusion. -/
lemma and_live_right (h : MGood (.and x p q)) (m : q.concl y ≠ none) (n : y ≠ 1::x) :
    (MPT.and x p q).concl y ≠ none ∧ y ≠ x := by
  obtain ⟨_, _, _, qx, _, _, q0⟩ := h.and_facts
  have a : y ≠ x := by rintro rfl; exact m qx
  have b : y ≠ 0::x := by rintro rfl; exact m q0
  refine ⟨?_, a⟩
  simp only [MPT.concl, andOp_of_ne _ _ _ a b n]
  cases p.concl y <;> simp_all

lemma and_live_left (h : MGood (.and x p q)) (m : p.concl y ≠ none) (n : y ≠ 0::x) :
    (MPT.and x p q).concl y ≠ none ∧ y ≠ x := by
  obtain ⟨_, _, px, _, _, p1, _⟩ := h.and_facts
  have a : y ≠ x := by rintro rfl; exact m px
  have b : y ≠ 1::x := by rintro rfl; exact m p1
  refine ⟨?_, a⟩
  simp only [MPT.concl, andOp_of_ne _ _ _ a n b]
  exact or_ne_none_left m

lemma back_mark_wk (h : MGood (.wk z B (.mark y t))) :
    FEq (.wk z B (.mark y t)) (.mark y (.wk z B t)) := by
  have n : y ≠ z := by rintro rfl; exact h.1.1.2 h.1.2
  exact back (q := .wk z B (.mark y t)) ⟨⟨h.1.1.1, h.1.2⟩, by
    simpa [MPT.concl, addRoot, n] using h.1.1.2⟩ rfl h (.m2wk n)

/-- A dead first premise of a conjunction whose second conjunct is weakened. -/
lemma slider_andL (n : Zero p) : Slider (fun ρ => .and x p (.wk (1::x) B ρ)) where
  good h := h.and.2.wk
  map e := e.wk.andR
  wk h := by
    have a := (FEq.single .ww h.and.2).andR (x := x) (t := p)
    exact a.trans (FEq.single (.wandR (wk_apart h.and.2.1.2).1.symm) (a.good h))
  un {r y t} h := by
    have a := (back_wun h.and.2).andR (x := x) (t := p)
    have g := a.good h
    have m := g.and.2.un_seq
    have k := and_live_right g m (by
      rintro rfl
      exact m (by rw [← (back_wun h.and.2).structural.2] at m; exact (h.and.2.wk.un_seq h.and.2.1.2).elim))
    exact a.trans (FEq.rot (.andR (indep_un g g.and_self k.1 k.2.symm) g))
  mark {y t} h := by
    have a := (back_mark_wk h.and.2).andR (x := x) (t := p)
    have g := a.good h
    have ny : y ≠ 1::x := by rintro rfl; exact h.and.2.wk.1.2 h.and.2.1.2
    have m := g.and.2.1.2
    refine a.trans (back ⟨⟨g.1.1, g.1.2.1.1, g.1.2.2⟩, (and_live_right g m ny).1⟩ rfl g
      (.m2andR m ny))
  mix {t s} h := by
    have a := (back_wmixL h.and.2).andR (x := x) (t := p)
    exact a.trans (and_mixR_back (a.good h) (by simp [MPT.concl, addRoot]))
  and {y t s} h := by
    have a := (back_wandL h.and.2).andR (x := x) (t := p)
    have g := a.good h
    have m := g.and.2.and_self
    have ny : y ≠ 1::x := by
      rintro rfl; exact h.and.2.wk.and_self h.and.2.1.2
    have k := and_live_right g m ny
    exact a.trans (FEq.rot (.aa10 (indep_un g g.and_self k.1 k.2.symm)
      (by simp [MPT.concl, addRoot]) g))
  base {a b k ρ} g := by
    have e₁ := (back_wandL g.wk).wk (x := a) (A := .lit k false)
    have e := e₁.trans (back_wandL (e₁.good g))
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := n.2.1 a b k g₂.and.1
    have E := e.trans f.andL
    have G := E.good g
    have fresh := wk_and_facts (e₁.good g)
    have fresh' := wk_and_facts g.wk
    obtain ⟨w, s', e'⟩ := s.expose G.and.1 (x := 0::x)
      (by simp [dax, MPT.concl, axOp, fresh.2.1.symm, fresh'.2.1.symm]) G.and_facts.1
    have E₂ := E.trans e'.andL
    have E₃ := E₂.trans (FEq.single .o4 (E₂.good g))
    exact .pre E₃ (absorb_stack (E₃.good g).wk s').wk
  baseT {a ρ} g := by
    have e := back_wandL g
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := n.2.2 a g₂.and.1
    have E := e.trans f.andL
    have G := E.good g
    have fresh := wk_and_facts g
    obtain ⟨w, s', e'⟩ := s.expose G.and.1 (x := 0::x)
      (by simp [dt, MPT.concl, oneOp, fresh.2.1.symm]) G.and_facts.1
    have E₂ := E.trans e'.andL
    have E₃ := E₂.trans (FEq.single .o4 (E₂.good g))
    exact .pre E₃ (absorb_stackT (E₃.good g).wk s').wk


/-- A dead second premise of a conjunction whose first conjunct is weakened. -/
lemma slider_andR (n : Zero q) : Slider (fun ρ => .and x (.wk (0::x) A ρ) q) where
  good h := h.and.1.wk
  map e := e.wk.andL
  wk h := by
    have a := (FEq.single .ww h.and.1).andL (x := x) (t := q)
    exact a.trans (FEq.single (.wandL (wk_apart h.and.1.1.2).1.symm) (a.good h))
  un {r y t} h := by
    have a := (back_wun h.and.1).andL (x := x) (t := q)
    have g := a.good h
    have m := g.and.1.un_seq
    have k := and_live_left g m (by
      rintro rfl
      exact m (by rw [← (back_wun h.and.1).structural.2] at m; exact (h.and.1.wk.un_seq h.and.1.1.2).elim))
    exact a.trans (FEq.rot (.andL (indep_un g g.and_self k.1 k.2.symm) g))
  mark {y t} h := by
    have a := (back_mark_wk h.and.1).andL (x := x) (t := q)
    have g := a.good h
    have ny : y ≠ 0::x := by rintro rfl; exact h.and.1.wk.1.2 h.and.1.1.2
    have m := g.and.1.1.2
    refine a.trans (back ⟨⟨g.1.1.1, g.1.2⟩, (and_live_left g m ny).1⟩ rfl g
      (.m2andL m ny))
  mix {t s} h := by
    have a := (back_wmixL h.and.1).andL (x := x) (t := q)
    exact a.trans (and_mixL_back (a.good h) (by simp [MPT.concl, addRoot]))
  and {y t s} h := by
    have a := (back_wandL h.and.1).andL (x := x) (t := q)
    have g := a.good h
    have m := g.and.1.and_self
    have ny : y ≠ 0::x := by
      rintro rfl; exact h.and.1.wk.and_self h.and.1.1.2
    have k := and_live_left g m ny
    exact a.trans (FEq.rot (.aa00 (indep_un g g.and_self k.1 k.2.symm)
      (by simp [MPT.concl, addRoot]) g))
  base {a b k ρ} g := by
    have e₁ := (back_wandR g.wk).wk (x := a) (A := .lit k false)
    have e := e₁.trans (back_wandR (e₁.good g))
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := n.2.1 a b k g₂.and.2
    have E := e.trans f.andR
    have G := E.good g
    have fresh := wk_and_facts (e₁.good g)
    have fresh' := wk_and_facts g.wk
    obtain ⟨w, s', e'⟩ := s.expose G.and.2 (x := 1::x)
      (by simp [dax, MPT.concl, axOp, fresh.2.2.1.symm, fresh'.2.2.1.symm]) G.and_facts.2.1
    have E₂ := E.trans e'.andR
    have E₃ := E₂.trans (FEq.single .o4 (E₂.good g))
    have E₄ := E₃.trans (FEq.rot (.mixComm (E₃.good g).wk)).wk
    exact .pre E₄ (absorb_stack (E₄.good g).wk s').wk
  baseT {a ρ} g := by
    have e := back_wandR g
    have g₂ := e.good g
    obtain ⟨v, f, s⟩ := n.2.2 a g₂.and.2
    have E := e.trans f.andR
    have G := E.good g
    have fresh := wk_and_facts g
    obtain ⟨w, s', e'⟩ := s.expose G.and.2 (x := 1::x)
      (by simp [dt, MPT.concl, oneOp, fresh.2.2.1.symm]) G.and_facts.2.1
    have E₂ := E.trans e'.andR
    have E₃ := E₂.trans (FEq.single .o4 (E₂.good g))
    have E₄ := E₃.trans (FEq.rot (.mixComm (E₃.good g).wk)).wk
    exact .pre E₄ (absorb_stackT (E₄.good g).wk s').wk

/-- A dead first premise is replaced by weakenings, without the empty proof. -/
lemma andL_dead (wid : pol.wide = true) (o : q.StarFree) (h : MGood (.and x p (.wk (1::x) B q))) (n : Zero p) :
    Normal (.and x p (.wk (1::x) B q)) q := leaf_slide wid (slider_andL n) o h

lemma andR_dead (wid : pol.wide = true) (o : p.StarFree) (h : MGood (.and x (.wk (0::x) A p) q)) (n : Zero q) :
    Normal (.and x (.wk (0::x) A p) q) p := leaf_slide wid (slider_andR n) o h

lemma zero_and (wid : pol.wide = true) (h : MGood (.and x p q)) (n : Zero p) (m : Zero q) : Zero (.and x p q) := by
  refine ⟨fun y k => ?_, fun a b k g => ?_, fun a g => ?_⟩
  · by_cases e : y = x
    · subst e
      have e₁ := (n.1 _ h.and_facts.1).andL (x := y) (t := q)
      have e₂ := (m.1 _ h.and_facts.2.1).andR (x := y) (t := .mark (0::y) p)
      exact (e₁.trans e₂).trans (FEq.single .m2and (mark_good h k)).symm
    have n0 : y ≠ 0::x := by rintro rfl; exact k (andOp_zero _ _ _)
    have n1 : y ≠ 1::x := by rintro rfl; exact k (andOp_one _ _ _)
    by_cases i : p.concl y ≠ none
    · exact (n.1 y i).andL.trans (FEq.single (.m2andL i n0) (mark_good h k)).symm
    · have i' : q.concl y ≠ none := by
        simpa [MPT.concl, andOp, e, n0, n1, not_not.mp i] using k
      exact (m.1 y i').andR.trans (FEq.single (.m2andR i' n1) (mark_good h k)).symm
  · have e₁ := (back_wandL g.wk).wk (x := a) (A := .lit k false)
    have e := e₁.trans (back_wandL (e₁.good g))
    obtain ⟨v, f, s⟩ := n.2.1 a b k (e.good g).and.1
    have E := e.trans f.andL
    have G := E.good g
    have fresh := wk_and_facts (e₁.good g)
    have fresh' := wk_and_facts g.wk
    obtain ⟨w, s', e'⟩ := s.expose G.and.1 (x := 0::x)
      (by simp [dax, MPT.concl, axOp, fresh.2.1.symm, fresh'.2.1.symm]) G.and_facts.1
    have E₂ := E.trans e'.andL
    apply Normal.pre E₂
    have sf : w.StarFree := by
      clear * - s'
      induction s' with
      | base => trivial
      | wk _ ih => exact ih
    obtain ⟨v', f', l'⟩ := andR_dead wid sf (E₂.good g) m
    exact ⟨v', f', s'.append l'⟩
  · have e := back_wandL g
    obtain ⟨v, f, s⟩ := n.2.2 a (e.good g).and.1
    have E := e.trans f.andL
    have G := E.good g
    have fresh := wk_and_facts g
    obtain ⟨w, s', e'⟩ := s.expose G.and.1 (x := 0::x)
      (by simp [dt, MPT.concl, oneOp, fresh.2.1.symm]) G.and_facts.1
    have E₂ := E.trans e'.andL
    apply Normal.pre E₂
    have sf : w.StarFree := by
      clear * - s'
      induction s' with
      | base => trivial
      | wk _ ih => exact ih
    obtain ⟨v', f', l'⟩ := andR_dead wid sf (E₂.good g) m
    exact ⟨v', f', s'.append l'⟩

end PWS.LKStar.Units.Structural.Weak.Marked.Free
