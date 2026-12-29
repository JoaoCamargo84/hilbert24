import ProofsWithoutSyntax.LKStarG9RawAudit

/-!
# G12, row c4: substitutions near the redex move deep cliques as a whole

A substitution `f` on addresses commutes with taking children outside a finite list `J`.

* `Syn.edge`, `Syn.subst_cons`: the list for a list of clauses. It has two entries per clause.
* `Weak.Full.Far.rootClq`: if no address above `y` is in `J`, then a clique at an address
  strictly above `y` is kept and reflected by a raw copy.
* `Weak.Full.deep_of_plug`: a clique at the address `v ++ r` above the root `r` lies at
  depth at most `|v|` in the formula of `r`.
* `Weak.Full.climb`: a long chain of addresses in a raw copy leaves every bounded part of the
  original after a bounded number of digits.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar.Perm

/-- The source of a clause. -/
def Clause.src : Clause → ATm
  | .cone s _ | .point s _ => s

/-- The addresses at which a substitution may fail to commute with taking children. -/
def edge (V : Val) (l : List Clause) : List Addr :=
  l.flatMap fun c => [c.src.at V, (c.src.at V).tail]

lemma edge_length (V : Val) (l : List Clause) : (edge V l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [edge, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at *; omega

lemma subst_cons (V : Val) (l : List Clause) (d : ℕ) (y : Addr) (h : y ∉ edge V l) :
    subst V l (d :: y) = d :: subst V l y := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [edge, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at h
    have ih := ih h.2
    obtain ⟨⟨h₁, h₂⟩, -⟩ := h
    cases c with
    | cone s t =>
      change y ≠ s.at V at h₁; change y ≠ (s.at V).tail at h₂
      by_cases k : s.at V <:+ y
      · have k' : s.at V <:+ d :: y := k.trans (List.suffix_cons _ _)
        have le := k.length_le
        simp only [subst, k, k', if_true, List.length_cons]
        rw [Nat.succ_sub le, List.take_succ_cons, List.cons_append]
      · have k' : ¬ s.at V <:+ d :: y := fun q => by
          rcases List.suffix_cons_iff.mp q with e | e
          · exact h₂ (by rw [e]; rfl)
          · exact k e
        simp only [subst, k, k', if_false, ih]
    | point s t =>
      change y ≠ s.at V at h₁; change y ≠ (s.at V).tail at h₂
      have k' : ¬ d :: y = s.at V := fun e => h₂ (by rw [← e]; rfl)
      simp only [subst, h₁, k', if_false, ih]

end PWS.LKStar.Syn

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Graph

variable {ι : Type} {t p q : FPT} {x y z : Addr} {A B F : Formula} {r : URule} {c : Path}
  {f : Addr → Addr} {J : List Addr}

/-! ## Local readdressing -/

/-- `f` is injective and commutes with taking children on the cone above `y`. -/
structure Far (f : Addr → Addr) (y : Addr) : Prop where
  inj : Function.Injective f
  cons : ∀ (u : Addr) (d : ℕ), f (d :: (u ++ y)) = d :: f (u ++ y)

namespace Far

variable (U : Far f y)
include U

lemma app (u : Addr) : f (u ++ y) = u ++ f y := by
  induction u with
  | nil => rfl
  | cons d u ih => rw [List.cons_append, U.cons, ih, List.cons_append]

lemma child {u : Addr} {i d : ℕ} : d :: f x = f (u ++ i :: y) ↔ d :: x = u ++ i :: y := by
  obtain ⟨j, w, e⟩ : ∃ j w, u ++ i :: y = j :: (w ++ y) := by
    cases u with
    | nil => exact ⟨i, [], rfl⟩
    | cons j u => exact ⟨j, u ++ [i], by simp⟩
  rw [e, U.cons]
  constructor
  · intro h; obtain ⟨a, h⟩ := List.cons.inj h; rw [a, U.inj h]
  · intro h; obtain ⟨a, h⟩ := List.cons.inj h; rw [a, h]

lemma inputs {u : Addr} {i : ℕ} (r : URule) :
    f (u ++ i :: y) ∈ r.digits.map (· :: f x) ↔ u ++ i :: y ∈ r.digits.map (· :: x) := by
  simp only [List.mem_map]
  exact exists_congr fun d => and_congr_right fun _ => U.child

lemma up {u : Addr} {i d : ℕ} (e : u ++ i :: y = x) :
    d :: f x = f ((d :: u) ++ i :: y) ∧ d :: x = (d :: u) ++ i :: y := by
  subst e
  exact ⟨by rw [List.cons_append]; have := U.cons (u ++ [i]) d; simp at this; exact this.symm, rfl⟩

lemma concl (t : FPT) : ∀ u i, (t.readdress f).concl (f (u ++ i :: y)) = t.concl (u ++ i :: y) := by
  induction t with
  | ax p q a | ident p q a =>
    intro u i
    simp only [FPT.readdress, FPT.concl, axOp, U.inj.eq_iff]
  | star => intro u i; rfl
  | mark x t ih => exact ih
  | wk x A t ih =>
    intro u i
    simp only [FPT.readdress, FPT.concl, addRoot, U.inj.eq_iff, ih]
  | mix t₁ t₂ i₁ i₂ =>
    intro u i
    simp only [FPT.readdress, FPT.concl, mixOp, i₁, i₂]
  | un r x t ih =>
    intro u i
    simp only [FPT.readdress, FPT.concl, unOp, U.inj.eq_iff, U.inputs, ih]
    by_cases e : u ++ i :: y = x
    · have k (d : ℕ) : (t.readdress f).concl (d :: f x) = t.concl (d :: x) := by
        obtain ⟨a, b⟩ := U.up (d := d) e
        rw [a, b, ih]
      simp only [e, if_true]
      cases r <;> simp only [URule.fseq, k]
    · simp only [e, if_false]
  | and x t₁ t₂ i₁ i₂ =>
    intro u i
    have c (d : ℕ) : (f (u ++ i :: y) = d :: f x) ↔ (u ++ i :: y = d :: x) :=
      ⟨fun h => (U.child.mp h.symm).symm, fun h => (U.child.mpr h.symm).symm⟩
    simp only [FPT.readdress, FPT.concl, andOp, U.inj.eq_iff, c, i₁, i₂]
    by_cases e : u ++ i :: y = x
    · have k₁ : (t₁.readdress f).concl (0 :: f x) = t₁.concl (0 :: x) := by
        obtain ⟨a, b⟩ := U.up (d := 0) e
        rw [a, b, i₁]
      have k₂ : (t₂.readdress f).concl (1 :: f x) = t₂.concl (1 :: x) := by
        obtain ⟨a, b⟩ := U.up (d := 1) e
        rw [a, b, i₂]
      simp only [e, if_true, andSeq, andV, k₁, k₂]
    · simp only [e, if_false]

section Ops

variable {N N' M M' : Addr → Option (Graph ι)}
  (hN : ∀ u i, N' (f (u ++ i :: y)) = N (u ++ i :: y))
  (hM : ∀ u i, M' (f (u ++ i :: y)) = M (u ++ i :: y))
include hN

lemma op_un (r : URule) (x : Addr) (u : Addr) (i : ℕ) :
    unOp r (f x) (r.graph (f x) N') N' (f (u ++ i :: y)) =
      unOp r x (r.graph x N) N (u ++ i :: y) := by
  simp only [unOp, U.inj.eq_iff, U.inputs, hN]
  by_cases e : u ++ i :: y = x
  · have k (d : ℕ) : N' (d :: f x) = N (d :: x) := by
      obtain ⟨a, b⟩ := U.up (d := d) e
      rw [a, b]; exact hN _ _
    simp only [e, if_true]
    cases r <;> simp only [URule.graph, k]
  · simp only [e, if_false]

include hM in
lemma op_and (x : Addr) (u : Addr) (i : ℕ) :
    andOp (f x) (andV (Graph.fork true) (f x) N' M') N' M' (f (u ++ i :: y)) =
      andOp x (andV (Graph.fork true) x N M) N M (u ++ i :: y) := by
  have c (d : ℕ) : (f (u ++ i :: y) = d :: f x) ↔ (u ++ i :: y = d :: x) :=
    ⟨fun h => (U.child.mp h.symm).symm, fun h => (U.child.mpr h.symm).symm⟩
  simp only [andOp, U.inj.eq_iff, c, hN, hM]
  by_cases e : u ++ i :: y = x
  · have k₁ : N' (0 :: f x) = N (0 :: x) := by
      obtain ⟨a, b⟩ := U.up (d := 0) e
      rw [a, b]; exact hN _ _
    have k₂ : M' (1 :: f x) = M (1 :: x) := by
      obtain ⟨a, b⟩ := U.up (d := 1) e
      rw [a, b]; exact hM _ _
    simp only [e, if_true, andV, k₁, k₂]
  · simp only [e, if_false]

omit U in
include hM in
lemma op_mix (u : Addr) (i : ℕ) :
    mixOp N' M' (f (u ++ i :: y)) = mixOp N M (u ++ i :: y) := by
  simp only [mixOp, hN, hM]

lemma op_wk (x : Addr) (v : Graph ι) (u : Addr) (i : ℕ) :
    addRoot (f x) v N' (f (u ++ i :: y)) = addRoot x v N (u ++ i :: y) := by
  simp only [addRoot, U.inj.eq_iff, hN]

end Ops

lemma op_ax (a b : Addr) (v w : Graph ι) (z : Addr) :
    axOp (f a) (f b) v w (f z) = axOp a b v w z := by
  simp only [axOp, U.inj.eq_iff]

lemma draw (t : FPT) : ∀ (g : (t.readdress f).Wire → ι) (u : Addr) (i : ℕ),
    lax (t.readdress f) g (f (u ++ i :: y)) =
      lax t (g ∘ (FPT.readdressWire f t).symm) (u ++ i :: y) := by
  induction t with
  | ax p q a | ident p q a => intro g u i; exact U.op_ax _ _ _ _ _
  | star => intro g u i; rfl
  | mark x t ih => exact ih
  | wk x A t ih => intro g u i; exact U.op_wk (ih g) x _ u i
  | mix t₁ t₂ i₁ i₂ => intro g u i; exact op_mix (i₁ (g ∘ Sum.inl)) (i₂ (g ∘ Sum.inr)) u i
  | un r x t ih => intro g u i; exact U.op_un (ih g) r x u i
  | and x t₁ t₂ i₁ i₂ => intro g u i; exact U.op_and (i₁ (g ∘ Sum.inl)) (i₂ (g ∘ Sum.inr)) x u i

/-- A clique strictly above `y` is kept and reflected. -/
theorem rootClq (t : FPT) (u : Addr) (i : ℕ) :
    RootClq (t.readdress f) (f (u ++ i :: y)) F ↔ RootClq t (u ++ i :: y) F := by
  have k : HasClq (t.readdress f) _root_.id (f (u ++ i :: y)) F [] ↔
      HasClq t (FPT.readdressWire f t).symm (u ++ i :: y) F [] := by
    unfold HasClq; rw [U.draw]; rfl
  unfold RootClq
  rw [U.concl, k, hasClq_iff (FPT.readdressWire f t).symm.injective]

end Far

/-- `f` commutes with taking children outside `J`. -/
structure Mild (f : Addr → Addr) (J : List Addr) : Prop where
  inj : Function.Injective f
  cons : ∀ y ∉ J, ∀ d : ℕ, f (d :: y) = d :: f y

lemma Mild.far (T : Mild f J) (h : ∀ u : Addr, u ++ y ∉ J) : Far f y :=
  ⟨T.inj, fun u d => T.cons _ (h u) d⟩

/-! ## Depth -/

/-- A clique below the address `z`, at a depth bounded by the length of the way to `z`. -/
def Under (t : FPT) (F : Formula) (z : Addr) : Prop :=
  ∃ y A c, t.concl y = some A ∧ A.sub c = some F ∧ y <:+ z ∧ c.length + y.length ≤ z.length ∧
    HasClq t _root_.id y F c

lemma under_un (hw : (FPT.un r x t).WF) (d : Under t F z) : Under (.un r x t) F z := by
  obtain ⟨y, A, c, hz, hs, hy, hl, hc⟩ := d
  have hx : (FPT.un r x t).concl x = r.fseq x t.concl := by simp [FPT.concl, unOp]
  by_cases hi : y ∈ r.digits.map (· :: x)
  · obtain ⟨d, hd, rfl⟩ := mem_inputs.mp hi
    have hy' : x <:+ z := (List.suffix_cons _ _).trans hy
    clear hy
    rename' hy' => hy
    rw [List.length_cons] at hl
    cases r with
    | or₀ B =>
      simp only [URule.digits, List.mem_singleton] at hd; subst hd
      exact ⟨x, .disj A B, false :: c, by simp [hx, URule.fseq, hz], hs, hy,
        by simp; omega, hasClq_or₀ hc⟩
    | or₁ A₁ =>
      simp only [URule.digits, List.mem_singleton] at hd; subst hd
      exact ⟨x, .disj A₁ A, true :: c, by simp [hx, URule.fseq, hz], hs, hy,
        by simp; omega, hasClq_or₁ hc⟩
    | or₂ =>
      obtain ⟨A₀, a₀⟩ := Option.ne_none_iff_exists'.mp
        (URule.finput_ne_none hw.2.1 (mem_inputs.mpr ⟨0, by simp [URule.digits], rfl⟩))
      obtain ⟨B₀, b₁⟩ := Option.ne_none_iff_exists'.mp
        (URule.finput_ne_none hw.2.1 (mem_inputs.mpr ⟨1, by simp [URule.digits], rfl⟩))
      have e : (FPT.un .or₂ x t).concl x = some (.disj A₀ B₀) := by
        simp [hx, URule.fseq, a₀, b₁]
      simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rw [a₀] at hz; cases hz
        exact ⟨x, _, false :: c, e, hs, hy, by simp; omega, hasClq_or₂L hw hc⟩
      · rw [b₁] at hz; cases hz
        exact ⟨x, _, true :: c, e, hs, hy, by simp; omega, hasClq_or₂R hw hc⟩
    | ctr =>
      obtain ⟨A₀, a₂, a₃⟩ := fctr_seq_ne_none hw.2.1
      have e : (FPT.un .ctr x t).concl x = some A₀ := by rw [hx]; exact fctr_seq_eq a₂ a₃
      simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rw [a₂] at hz; cases hz
        exact ⟨x, _, c, e, hs, hy, by omega, hasClq_ctrL hw hc⟩
      · rw [a₃] at hz; cases hz
        exact ⟨x, _, c, e, hs, hy, by omega, hasClq_ctrR hw hc⟩
  · have zx : y ≠ x := by rintro rfl; rw [hw.2.2] at hz; cases hz
    exact ⟨y, A, c, by simp only [FPT.concl]; rw [unOp_of_ne _ _ zx hi, hz], hs, hy, hl,
      (hasClq_un_other zx hi).mpr hc⟩

lemma under_wk (hw : (FPT.wk x B t).WF) (d : Under t F z) : Under (.wk x B t) F z := by
  obtain ⟨y, A, c, hz, hs, hy, hl, hc⟩ := d
  have zx : y ≠ x := by rintro rfl; rw [hw.2] at hz; cases hz
  exact ⟨y, A, c, by simp [FPT.concl, addRoot, zx, hz], hs, hy, hl, (hasClq_wk_iff zx).mpr hc⟩

lemma under_andL (hw : (FPT.and x p q).WF) (d : Under p F z) : Under (.and x p q) F z := by
  obtain ⟨y, A, c, hz, hs, hy, hl, hc⟩ := d
  have hc' : HasClq p ((_root_.id : (FPT.and x p q).Wire → (FPT.and x p q).Wire) ∘ Sum.inl) y F c :=
    hc.rename Sum.inl
  by_cases e : y = 0 :: x
  · subst e
    obtain ⟨B₀, hB⟩ := Option.ne_none_iff_exists'.mp hw.2.2.2.1
    rw [List.length_cons] at hl
    exact ⟨x, .conj A B₀, false :: c, by simp [FPT.concl, andSeq, andV, hz, hB], hs,
      (List.suffix_cons _ _).trans hy, by simp; omega, hasClq_andL_prin hw hc'⟩
  have pz : p.concl y ≠ none := by rw [hz]; simp
  exact ⟨y, A, c, by rw [concl_andL hw pz e, hz], hs, hy, hl,
    (hasClq_andL_iff hw pz e).mpr hc'⟩

lemma under_andR (hw : (FPT.and x p q).WF) (d : Under q F z) : Under (.and x p q) F z := by
  obtain ⟨y, A, c, hz, hs, hy, hl, hc⟩ := d
  have hc' : HasClq q ((_root_.id : (FPT.and x p q).Wire → (FPT.and x p q).Wire) ∘ Sum.inr) y F c :=
    hc.rename Sum.inr
  by_cases e : y = 1 :: x
  · subst e
    obtain ⟨A₀, hA⟩ := Option.ne_none_iff_exists'.mp hw.2.2.1
    rw [List.length_cons] at hl
    exact ⟨x, .conj A₀ A, true :: c, by simp [FPT.concl, andSeq, andV, hz, hA], hs,
      (List.suffix_cons _ _).trans hy, by simp; omega, hasClq_andR_prin hw hc'⟩
  have qz : q.concl y ≠ none := by rw [hz]; simp
  exact ⟨y, A, c, by rw [concl_andR hw qz e, hz], hs, hy, hl,
    (hasClq_andR_iff hw qz e).mpr hc'⟩

lemma under_mixL (hw : (FPT.mix p q).WF) (d : Under p F z) : Under (.mix p q) F z := by
  obtain ⟨y, A, c, hz, hs, hy, hl, hc⟩ := d
  have pz : p.concl y ≠ none := by rw [hz]; simp
  exact ⟨y, A, c, by rw [concl_mixL pz, hz], hs, hy, hl,
    (hasClq_mixL_iff hw pz).mpr (hc.rename Sum.inl)⟩

lemma under_mixR (hw : (FPT.mix p q).WF) (d : Under q F z) : Under (.mix p q) F z := by
  obtain ⟨y, A, c, hz, hs, hy, hl, hc⟩ := d
  have qz : q.concl y ≠ none := by rw [hz]; simp
  exact ⟨y, A, c, by rw [concl_mixR hw qz, hz], hs, hy, hl,
    (hasClq_mixR_iff hw qz).mpr (hc.rename Sum.inr)⟩

lemma under_plug (C : Context) (h : (C.plug t).WF) (d : Under t F z) : Under (C.plug t) F z := by
  induction C with
  | hole => exact d
  | wk x A C ih => exact under_wk h (ih h.1)
  | un r x C ih => exact under_un h (ih h.1)
  | mark x C ih => exact ih h.1
  | andL x C q ih => exact under_andL h (ih h.1)
  | andR x q C ih => exact under_andR h (ih h.2.1)
  | mixL C q ih => exact under_mixL h (ih h.1)
  | mixR q C ih => exact under_mixR h (ih h.2.1)

/-- The depth of a clique inside a good tree. -/
theorem deep_of_plug {C : Context} (h : FGood (C.plug t)) (k : RootClq t z F) :
    ∃ r v, z = v ++ r ∧ (C.plug t).concl r ≠ none ∧ Deep (C.plug t) F v.length := by
  obtain ⟨y, A, c, hz, hs, ⟨v, rfl⟩, hl, hc⟩ :=
    under_plug (z := z) C h.1 ⟨z, F, [], k.1, Formula.sub_nil F, List.suffix_refl z, by simp, k.2⟩
  exact ⟨y, v, rfl, by rw [hz]; simp, y, A, c, hz, hs,
    by rw [List.length_append] at hl; omega, hc⟩

/-! ## Chains of addresses -/

lemma axOp_ne {α : Type} {p q w : Addr} {u v : α} (o : w = p ∨ w = q) : axOp p q u v w ≠ none := by
  rcases o with rfl | rfl
  · simp [axOp]
  · by_cases h : w = p <;> simp [axOp, h]

/-- The occurring addresses are closed under going down to a root. -/
lemma occurs_down (h : FGood t) {w v : Addr} (o : t.Occurs w) (s : v <:+ w)
    (k : ∃ r, t.concl r ≠ none ∧ r <:+ v) : t.Occurs v := by
  induction t generalizing w with
  | ax p q a | ident p q a =>
    obtain ⟨r, hr, rv⟩ := k
    have e := h.2 r w hr (axOp_ne o) (rv.trans s)
    subst e
    obtain rfl : r = v := rv.eq_of_length_le s.length_le
    exact o
  | star => exact o.elim
  | mark x t ih => exact ih ⟨h.1.1, h.2⟩ o s k
  | wk x A t ih =>
    obtain ⟨r, hr, rv⟩ := k
    have hx : (FPT.wk x A t).concl x ≠ none := by simp [FPT.concl, addRoot]
    have low (sx : v <:+ x) : v = x := by
      have e := h.2 r x hr hx (rv.trans sx)
      subst e
      exact (rv.eq_of_length_le sx.length_le).symm
    rcases o with rfl | o
    · exact .inl (low s)
    · obtain ⟨R, hR, Rw⟩ := FPT.exists_root h.1.1 o
      rcases List.suffix_or_suffix_of_suffix Rw s with a | a
      · exact .inr (ih h.wk o s ⟨R, hR, a⟩)
      · have hR' : (FPT.wk x A t).concl R ≠ none := by
          have : R ≠ x := by rintro rfl; exact hR h.1.2
          simp [FPT.concl, addRoot, this, hR]
        have e := h.2 r R hr hR' (rv.trans a)
        subst e
        obtain rfl := rv.eq_of_length_le a.length_le
        exact .inr (ih h.wk o s ⟨r, hR, a⟩)
  | un ρ x t ih =>
    obtain ⟨r, hr, rv⟩ := k
    have hx : (FPT.un ρ x t).concl x ≠ none := by
      have := h.1.2.1
      simpa [FPT.concl, unOp] using this
    have low (sx : v <:+ x) : v = x := by
      have e := h.2 r x hr hx (rv.trans sx)
      subst e
      exact (rv.eq_of_length_le sx.length_le).symm
    rcases o with rfl | o
    · exact .inl (low s)
    · obtain ⟨R, hR, Rw⟩ := FPT.exists_root h.1.1 o
      rcases List.suffix_or_suffix_of_suffix Rw s with a | a
      · exact .inr (ih h.un o s ⟨R, hR, a⟩)
      · by_cases hi : R ∈ ρ.digits.map (· :: x)
        · obtain ⟨d, hd, rfl⟩ := mem_inputs.mp hi
          rcases List.suffix_cons_iff.mp a with e | e
          · exact .inr (ih h.un o s ⟨_, hR, by rw [e]⟩)
          · exact .inl (low e)
        have hR' : (FPT.un ρ x t).concl R ≠ none := by
          have : R ≠ x := by rintro rfl; exact hR h.1.2.2
          simp only [FPT.concl]; rwa [unOp_of_ne _ _ this hi]
        have e := h.2 r R hr hR' (rv.trans a)
        subst e
        obtain rfl := rv.eq_of_length_le a.length_le
        exact .inr (ih h.un o s ⟨r, hR, a⟩)
  | mix p q i₁ i₂ =>
    obtain ⟨r, hr, rv⟩ := k
    rcases o with o | o
    · obtain ⟨R, hR, Rw⟩ := FPT.exists_root h.1.1 o
      rcases List.suffix_or_suffix_of_suffix Rw s with a | a
      · exact .inl (i₁ h.mix.1 o s ⟨R, hR, a⟩)
      · have e := h.2 r R hr (by rwa [concl_mixL hR]) (rv.trans a)
        subst e
        obtain rfl := rv.eq_of_length_le a.length_le
        exact .inl (i₁ h.mix.1 o s ⟨r, hR, a⟩)
    · obtain ⟨R, hR, Rw⟩ := FPT.exists_root h.1.2.1 o
      rcases List.suffix_or_suffix_of_suffix Rw s with a | a
      · exact .inr (i₂ h.mix.2 o s ⟨R, hR, a⟩)
      · have e := h.2 r R hr (by rwa [concl_mixR h.1 hR]) (rv.trans a)
        subst e
        obtain rfl := rv.eq_of_length_le a.length_le
        exact .inr (i₂ h.mix.2 o s ⟨r, hR, a⟩)
  | and x p q i₁ i₂ =>
    obtain ⟨r, hr, rv⟩ := k
    have hx : (FPT.and x p q).concl x ≠ none := by
      obtain ⟨A, a⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
      obtain ⟨B, b⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
      simp [FPT.concl, andOp, andSeq, andV, a, b]
    have low (sx : v <:+ x) : v = x := by
      have e := h.2 r x hr hx (rv.trans sx)
      subst e
      exact (rv.eq_of_length_le sx.length_le).symm
    rcases o with rfl | o | o
    · exact .inl (low s)
    · obtain ⟨R, hR, Rw⟩ := FPT.exists_root h.1.1 o
      rcases List.suffix_or_suffix_of_suffix Rw s with a | a
      · exact .inr (.inl (i₁ h.and.1 o s ⟨R, hR, a⟩))
      · by_cases hi : R = 0 :: x
        · subst hi
          rcases List.suffix_cons_iff.mp a with e | e
          · exact .inr (.inl (i₁ h.and.1 o s ⟨_, hR, by rw [e]⟩))
          · exact .inl (low e)
        have e := h.2 r R hr (by rwa [concl_andL h.1 hR hi]) (rv.trans a)
        subst e
        obtain rfl := rv.eq_of_length_le a.length_le
        exact .inr (.inl (i₁ h.and.1 o s ⟨r, hR, a⟩))
    · obtain ⟨R, hR, Rw⟩ := FPT.exists_root h.1.2.1 o
      rcases List.suffix_or_suffix_of_suffix Rw s with a | a
      · exact .inr (.inr (i₂ h.and.2 o s ⟨R, hR, a⟩))
      · by_cases hi : R = 1 :: x
        · subst hi
          rcases List.suffix_cons_iff.mp a with e | e
          · exact .inr (.inr (i₂ h.and.2 o s ⟨_, hR, by rw [e]⟩))
          · exact .inl (low e)
        have e := h.2 r R hr (by rwa [concl_andR h.1 hR hi]) (rv.trans a)
        subst e
        obtain rfl := rv.eq_of_length_le a.length_le
        exact .inr (.inr (i₂ h.and.2 o s ⟨r, hR, a⟩))

/-- Addresses more than `n` digits above a root of `t` are outside `J`. -/
def Clear (t : FPT) (J : List Addr) (n : ℕ) : Prop :=
  ∀ r v, t.concl r ≠ none → n < v.length → v ++ r ∉ J

lemma occurs_plug_root (D : Context) (h : t.concl z ≠ none) : (D.plug t).Occurs z :=
  occurs_plug D (concl_occurs h)

/-- **A long chain in a raw copy.** If `w ++ r` occurs in the copy above its root `r` and `w` is
long, then a middle part of the chain comes from addresses far above the roots of `t`. -/
theorem climb {n : ℕ} (T : Mild f J) (h : FGood t) (h' : FGood (t.readdress f)) (cl : Clear t J n)
    {r w : Addr} (hr : (t.readdress f).concl r ≠ none) (o : (t.readdress f).Occurs (w ++ r))
    (long : (J.length + 1) * (n + 1) < w.length) :
    ∃ y u i, Far f y ∧ w ++ r = f (u ++ i :: y) := by
  -- the chain
  have pre : ∀ j ≤ w.length, ∃ y, t.Occurs y ∧ f y = w.drop (w.length - j) ++ r := fun j _ =>
    occurs_readdress f (occurs_down h' o
      ((List.suffix_append_self_iff).mpr (List.drop_suffix _ _)) ⟨r, hr, List.suffix_append _ _⟩)
  choose! g hg using pre
  have step : ∀ j < w.length, g j ∉ J → ∃ d, g (j+1) = d :: g j := by
    intro j hj nj
    have e : w.drop (w.length - (j+1)) = w[w.length - (j+1)]'(by omega) :: w.drop (w.length - j) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      congr 2; omega
    refine ⟨w[w.length - (j+1)]'(by omega), T.inj ?_⟩
    rw [T.cons _ nj, (hg j hj.le).2, (hg (j+1) hj).2, e, List.cons_append]
  have run : ∀ m j, j + m ≤ w.length → (∀ k < m, g (j+k) ∉ J) →
      ∃ v : Addr, v.length = m ∧ g (j+m) = v ++ g j := by
    intro m
    induction m with
    | zero => exact fun j _ _ => ⟨[], rfl, rfl⟩
    | succ m ih =>
      intro j hj k
      obtain ⟨v, l, e⟩ := ih j (by omega) fun k' hk => k k' (by omega)
      obtain ⟨d, e'⟩ := step (j+m) (by omega) (k m (by omega))
      exact ⟨d :: v, by simp [l], by rw [← Nat.add_assoc, e', e]; rfl⟩
  have injg : ∀ a ≤ w.length, ∀ b ≤ w.length, g a = g b → a = b := by
    intro a ha b hb e
    have e := congrArg List.length ((hg a ha).2.symm.trans ((congrArg f e).trans (hg b hb).2))
    simp only [List.length_append, List.length_drop] at e
    omega
  -- a free block
  obtain ⟨b, hb, free⟩ : ∃ b ≤ J.length, ∀ k < n+1, g (b*(n+1)+k) ∉ J := by
    by_contra H
    push Not at H
    choose! k hk hJ using H
    have bound : ∀ b ≤ J.length, b*(n+1) + k b < w.length := fun b hb => by
      have := hk b hb
      have := Nat.mul_le_mul_right (n+1) (Nat.succ_le_succ hb)
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at *
      omega
    have sub : (Finset.range (J.length+1)).image (fun b => g (b*(n+1)+k b)) ⊆ J.toFinset := by
      intro z m
      obtain ⟨b, mb, rfl⟩ := Finset.mem_image.mp m
      exact List.mem_toFinset.mpr (hJ b (Nat.lt_succ_iff.mp (Finset.mem_range.mp mb)))
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn, Finset.card_range] at c
    · exact absurd (c.trans (List.toFinset_card_le J)) (by omega)
    · intro a ma b mb e
      have ha := Nat.lt_succ_iff.mp (Finset.mem_range.mp ma)
      have hb := Nat.lt_succ_iff.mp (Finset.mem_range.mp mb)
      have e := injg _ (bound a ha).le _ (bound b hb).le e
      have ka := hk a ha
      have kb := hk b hb
      have q := congrArg (· / (n+1)) e
      simp only [Nat.add_comm (_ * _), Nat.add_mul_div_right _ _ (Nat.succ_pos n),
        Nat.div_eq_of_lt ka, Nat.div_eq_of_lt kb, Nat.zero_add] at q
      exact q
  have bw : b*(n+1) + (n+1) < w.length := by
    have := Nat.mul_le_mul_right (n+1) (Nat.succ_le_succ hb)
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at *
    omega
  obtain ⟨v, lv, ev⟩ := run (n+1) (b*(n+1)) bw.le free
  obtain ⟨r₀, hr₀, ⟨v₀, e₀⟩⟩ := FPT.exists_root h.1 (hg (b*(n+1)) (by omega)).1
  set y := g (b*(n+1) + (n+1)) with hy
  have far : Far f y := T.far fun u => by
    rw [ev, ← e₀, ← List.append_assoc, ← List.append_assoc]
    exact cl _ _ hr₀ (by simp only [List.length_append]; omega)
  set j := b*(n+1) + (n+1) with hj
  have split : w ++ r = w.take (w.length - j) ++ f y := by
    rw [(hg j bw.le).2, ← List.append_assoc, List.take_append_drop]
  have ne : w.take (w.length - j) ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_take, List.length_nil] at this
    omega
  refine ⟨y, (w.take (w.length - j)).dropLast, (w.take (w.length - j)).getLast ne, far, ?_⟩
  have e : (w.take (w.length - j)).dropLast ++ (w.take (w.length - j)).getLast ne :: y =
      w.take (w.length - j) ++ y := by
    conv_rhs => rw [← List.dropLast_append_getLast ne]
    simp
  rw [e, far.app, split]

end PWS.LKStar.Weak.Full
