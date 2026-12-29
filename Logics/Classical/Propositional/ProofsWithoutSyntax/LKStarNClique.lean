import ProofsWithoutSyntax.LKStarNContext

/-! # Theorem N_DE foundations, part 4: traces, edges and cliques

`G5_OBSTRUCTION.md` §2, for derivations whose axioms are atomic (`FPT.Atomic`).
The stronger statements in `LKStarNOrigin` fix the ambient wire labels
and identify the creator on each token's computed trace.
Positions are pairs of a root address and a path in its formula, with `false`
for the left branch, exactly as in the vertex records of `lax`.

* **Lemma T** (`lemmaT_un`, `lemmaT_and`): at a rule of `∨` type or `∧` that takes
  a token's occurrence as input, the token's path grows by exactly one digit.
  At contraction it is unchanged, and at every other root nothing changes.
* **Lemma Ed** (`lemmaEd`): an edge between tokens over the leaves `c ++ false :: s`
  and `c ++ true :: s'` is created by one `∧` instance, whose conclusion formula is
  the subformula at `c`. Both tokens lie in its conclusion, on its two sides.
* **Lemma O** (`lemmaO`): a full clique over a pure conjunction `F` comes from one
  `∧` instance with conclusion formula `F`. That conclusion carries the whole
  clique, with all its edges.
* **Lemma Λ** (`lemmaΛ`): a full clique under disjunctions only, whose partners
  lie over literal roots, belongs to the hub.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {p q t : FPT} {x y z : Addr} {A B F : Formula} {r : URule}

/-- Derivations whose identities are atomic: no compound identity. -/
def FPT.Atomic : FPT → Prop
  | .ident .. => False
  | .ax .. | .star => True
  | .un _ _ t | .wk _ _ t | .mark _ t => t.Atomic
  | .and _ t₁ t₂ | .mix t₁ t₂ => t₁.Atomic ∧ t₂.Atomic

/-! ## Paths in formulas -/

/-- The subformula at a path, `false` reading left. -/
def _root_.PWS.LKStar.Formula.sub : Formula → Path → Option Formula
  | A, [] => some A
  | .lit .., _ :: _ => none
  | .conj A _, false :: s | .disj A _, false :: s => A.sub s
  | .conj _ B, true :: s | .disj _ B, true :: s => B.sub s

/-- The paths of the leaves of a formula. -/
def _root_.PWS.LKStar.Formula.LeafPath : Formula → Path → Prop
  | .lit .., [] => True
  | .lit .., _ :: _ => False
  | .conj .., [] | .disj .., [] => False
  | .conj A _, false :: s | .disj A _, false :: s => A.LeafPath s
  | .conj _ B, true :: s | .disj _ B, true :: s => B.LeafPath s

/-- Formulas built from literals by conjunction only. -/
def _root_.PWS.LKStar.Formula.Conjs : Formula → Prop
  | .lit .. => True
  | .conj A B => A.Conjs ∧ B.Conjs
  | .disj .. => False

/-- A pure conjunction: a conjunction whose connectives are all conjunctions. -/
def _root_.PWS.LKStar.Formula.PureConj (F : Formula) : Prop := (∃ A B, F = .conj A B) ∧ F.Conjs

lemma _root_.PWS.LKStar.Formula.exists_leaf : ∀ A : Formula, ∃ l, A.LeafPath l
  | .lit .. => ⟨[], trivial⟩
  | .conj A _ => let ⟨l, h⟩ := Formula.exists_leaf A; ⟨false :: l, h⟩
  | .disj A _ => let ⟨l, h⟩ := Formula.exists_leaf A; ⟨false :: l, h⟩

/-- A pure conjunction has a leaf on each side, so its leaves are not empty paths. -/
lemma _root_.PWS.LKStar.Formula.PureConj.two (h : F.PureConj) :
    ∃ l₁ l₂, F.LeafPath (false :: l₁) ∧ F.LeafPath (true :: l₂) := by
  obtain ⟨⟨A, B, rfl⟩, -⟩ := h
  obtain ⟨l₁, h₁⟩ := A.exists_leaf
  obtain ⟨l₂, h₂⟩ := B.exists_leaf
  exact ⟨l₁, l₂, h₁, h₂⟩

lemma _root_.PWS.LKStar.Formula.PureConj.leaf_ne_nil (h : F.PureConj) {l : Path} (hl : F.LeafPath l) : l ≠ [] := by
  obtain ⟨⟨A, B, rfl⟩, -⟩ := h
  rintro rfl
  exact hl

lemma _root_.PWS.LKStar.Formula.PureConj.ne_disj (h : F.PureConj) : F ≠ .disj A B := by
  obtain ⟨⟨_, _, rfl⟩, -⟩ := h
  simp

/-! ## Full cliques -/

/-- A **full clique** over the position with path `c`, whose subformula is `F`: every
leaf of `F` carries a token of `K`, every token of `K` lies over a leaf of `F`, and
any two tokens of `K` are joined. -/
def FullClique (g : Graph ι) (F : Formula) (c : Path) (K : Set (Token ι)) : Prop :=
  (∀ l, F.LeafPath l → ∃ u ∈ K, (u, c ++ l) ∈ g.vertices) ∧
  (∀ u ∈ K, ∃ l, F.LeafPath l ∧ (u, c ++ l) ∈ g.vertices) ∧
  (∀ u ∈ K, ∀ v ∈ K, u ≠ v → g.Linked u v)

lemma FullClique.nonempty {g : Graph ι} {c : Path} {K : Set (Token ι)}
    (k : FullClique g F c K) : ∃ u ∈ K, ∃ l, F.LeafPath l ∧ (u, c ++ l) ∈ g.vertices := by
  obtain ⟨l, hl⟩ := F.exists_leaf
  obtain ⟨u, hu, m⟩ := k.1 l hl
  exact ⟨u, hu, l, hl, m⟩

/-- Move a full clique down one branch of a binary graph operation. -/
lemma FullClique.descend {g g₀ : Graph ι} {c : Path} {K : Set (Token ι)} (b : Bool)
    (k : FullClique g F (b :: c) K)
    (rec : ∀ u s, (u, b :: s) ∈ g.vertices → (u, s) ∈ g₀.vertices)
    (sup : ∀ u ∈ K, u ∈ g₀.support)
    (lnk : ∀ u v, u ∈ g₀.support → v ∈ g₀.support → g.Linked u v → g₀.Linked u v) :
    FullClique g₀ F c K := by
  refine ⟨fun l hl => ?_, fun u hu => ?_, fun u hu v hv n => ?_⟩
  · obtain ⟨u, hu, m⟩ := k.1 l hl
    exact ⟨u, hu, rec _ _ m⟩
  · obtain ⟨l, hl, m⟩ := k.2.1 u hu
    exact ⟨l, hl, rec _ _ m⟩
  · exact lnk u v (sup u hu) (sup v hv) (k.2.2 u hu v hv n)

/-! ## Drawings of well-formed derivations -/

section Facts

variable {t : FPT} {f : t.Wire → ι}

/-- A naming of the wires by their atoms, for the typing lemma. -/
def atomName (t : FPT) (f : t.Wire → ι) (i : ι) : ℕ :=
  if h : ∃ w, f w = i then t.atom (Classical.choose h) else 0

lemma atomName_spec (hf : Function.Injective f) (w : t.Wire) : atomName t f (f w) = t.atom w := by
  have h : ∃ w', f w' = f w := ⟨w, rfl⟩
  simp only [atomName, h, ↓reduceDIte]
  rw [hf (Classical.choose_spec h)]

variable (h : FGood t) (hf : Function.Injective f)
include h hf

lemma typedAt {z : Addr} {A : Formula} {g : Graph ι} (hz : t.concl z = some A)
    (hg : lax t f z = some g) : Typed (atomName t f) A g :=
  typed_lax h hf (atomName_spec hf) ⟨hz, hg⟩

/-- Edges of a drawing join tokens of the same graph. -/
lemma closedAt {z : Addr} {g : Graph ι} (hg : lax t f z = some g) : g.Closed := by
  obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp
    (mt (lax_none h.1).mpr (by rw [hg]; simp))
  exact (typedAt h hf hA hg).closed

/-- A token has one record in its graph. -/
lemma recUnique {z : Addr} {g : Graph ι} (hg : lax t f z = some g) {u : Token ι} {s s' : Path}
    (a : (u, s) ∈ g.vertices) (b : (u, s') ∈ g.vertices) : s = s' := by
  have d := (distinct_lax h.1 hf).nodup z
  rw [endsAt_of_some hg] at d
  have := Multiset.inj_on_of_nodup_map d _ a _ b rfl
  exact (Prod.mk.inj this).2

/-- A token lies at one root only. -/
lemma sepAt {z z' : Addr} (n : z ≠ z') {g g' : Graph ι} (hg : lax t f z = some g)
    (hg' : lax t f z' = some g') {u : Token ι} (a : u ∈ g.support) : u ∉ g'.support := by
  have d := (distinct_lax h.1 hf).disj z z' n
  rw [endsAt_of_some hg, endsAt_of_some hg'] at d
  exact Multiset.disjoint_left.mp d a

/-- Tokens are labelled by the wires of the derivation. -/
lemma rangeAt {z : Addr} {g : Graph ι} (hg : lax t f z = some g) {u : Token ι}
    (a : u ∈ g.support) : u.1 ∈ Set.range f := by
  have := (distinct_lax h.1 hf).range z u
  rw [endsAt_of_some hg] at this
  exact this a

end Facts

lemma linked_closed {g : Graph ι} (c : g.Closed) {u v : Token ι} (l : g.Linked u v) :
    u ∈ g.support ∧ v ∈ g.support := by
  rcases l with e | e
  · exact c e
  · exact (c e).symm

/-! ## Lemma T -/

/-- The path step of a unary rule from its input `d`. -/
def _root_.PWS.LKStar.Perm.URule.step : URule → ℕ → Path → Path
  | .ctr, _, s => s
  | _, d, s => decide (d = 1) :: s

/-- **Lemma T at a unary rule.** A record at the conclusion `x` comes from a record at
an input `d :: x`. Its path grows by the digit `d` for a rule of `∨` type and is
unchanged for contraction. -/
theorem lemmaT_un {t : FPT} {f : t.Wire → ι} {g : Graph ι}
    (hg : lax (.un r x t) f x = some g) {u : Token ι} {s : Path} (m : (u, s) ∈ g.vertices) :
    ∃ d ∈ r.digits, ∃ g₀ s₀, lax t f (d :: x) = some g₀ ∧ (u, s₀) ∈ g₀.vertices ∧
      s = r.step d s₀ := by
  simp only [lax, unOp, ite_true] at hg
  cases r with
  | or₀ B =>
    obtain ⟨g₀, e, rfl⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨s₀, rfl⟩ : ∃ s₀, s = false :: s₀ := by
      simp only [Graph.fork, Multiset.mem_add, Multiset.mem_map, Graph.empty,
        Multiset.notMem_zero] at m
      rcases m with ⟨⟨a, c⟩, -, e'⟩ | ⟨-, h, -⟩
      · exact ⟨c, (Prod.mk.inj e').2.symm⟩
      · exact h.elim
    exact ⟨0, by simp [URule.digits], g₀, s₀, e, left_record.mp m, rfl⟩
  | or₁ A =>
    obtain ⟨g₀, e, rfl⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨s₀, rfl⟩ : ∃ s₀, s = true :: s₀ := by
      simp only [Graph.fork, Multiset.mem_add, Multiset.mem_map, Graph.empty,
        Multiset.notMem_zero] at m
      rcases m with ⟨-, h, -⟩ | ⟨⟨a, c⟩, -, e'⟩
      · exact h.elim
      · exact ⟨c, (Prod.mk.inj e').2.symm⟩
    exact ⟨1, by simp [URule.digits], g₀, s₀, e, right_record.mp m, rfl⟩
  | or₂ =>
    simp only [URule.graph] at hg
    split at hg
    next g₀ g₁ e₀ e₁ =>
      cases hg
      simp only [Graph.fork, Multiset.mem_add, Multiset.mem_map] at m
      rcases m with ⟨⟨a, c⟩, m, e'⟩ | ⟨⟨a, c⟩, m, e'⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact ⟨0, by simp [URule.digits], g₀, c, e₀, m, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact ⟨1, by simp [URule.digits], g₁, c, e₁, m, rfl⟩
    next => cases hg
  | ctr =>
    simp only [URule.graph] at hg
    split at hg
    next g₀ g₁ e₀ e₁ =>
      cases hg
      rcases Multiset.mem_add.mp m with m | m
      · exact ⟨2, by simp [URule.digits], g₀, s, e₀, m, rfl⟩
      · exact ⟨3, by simp [URule.digits], g₁, s, e₁, m, rfl⟩
    next => cases hg

/-- **Lemma T at a conjunction.** A record at the conclusion comes from one conjunct,
its path grown by one digit. -/
theorem lemmaT_and {P Q : FPT} {f : (FPT.and x P Q).Wire → ι} {g : Graph ι}
    (hg : lax (.and x P Q) f x = some g) {u : Token ι} {s : Path} (m : (u, s) ∈ g.vertices) :
    (∃ g₀ s₀, lax P (f ∘ Sum.inl) (0 :: x) = some g₀ ∧ (u, s₀) ∈ g₀.vertices ∧
      s = false :: s₀) ∨
    (∃ g₁ s₁, lax Q (f ∘ Sum.inr) (1 :: x) = some g₁ ∧ (u, s₁) ∈ g₁.vertices ∧
      s = true :: s₁) := by
  simp only [lax, andOp, ite_true, andV] at hg
  split at hg
  next g₀ g₁ e₀ e₁ =>
    cases hg
    simp only [Graph.fork, Multiset.mem_add, Multiset.mem_map] at m
    rcases m with ⟨⟨a, c⟩, m, e'⟩ | ⟨⟨a, c⟩, m, e'⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact .inl ⟨g₀, c, e₀, m, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact .inr ⟨g₁, c, e₁, m, rfl⟩
  next => cases hg

/-- **Lemma T elsewhere.** At a root other than the principal address and the inputs,
a unary rule changes nothing. -/
theorem lemmaT_un_other {t : FPT} {f : t.Wire → ι} (n : z ≠ x)
    (i : z ∉ r.digits.map (· :: x)) : lax (.un r x t) f z = lax t f z := by
  simp [lax, unOp, n, i]

/-! ## Lemma O -/

/-- A full clique below a branch of a fork lies in that side. -/
lemma clique_fork {g₀ g₁ : Graph ι} {c : Path} {K : Set (Token ι)} (b d : Bool)
    (k : FullClique (fork b g₀ g₁) F (d :: c) K) (c₀ : g₀.Closed) (c₁ : g₁.Closed)
    (sep : ∀ u, u ∈ g₀.support → u ∉ g₁.support) : FullClique (cond d g₁ g₀) F c K := by
  have rc : ∀ u s, (u, d :: s) ∈ (fork b g₀ g₁).vertices → (u, s) ∈ (cond d g₁ g₀).vertices := by
    intro u s m
    cases d
    · exact left_record.mp m
    · exact right_record.mp m
  have sup : ∀ u ∈ K, u ∈ (cond d g₁ g₀).support := by
    intro u hu
    obtain ⟨l, -, m⟩ := k.2.1 u hu
    exact mem_support.mpr ⟨_, rc _ _ (by simpa using m)⟩
  apply k.descend d rc sup
  intro u v hu hv l
  cases d
  · rcases linked_fork.mp l with l | l | ⟨-, ⟨a, b'⟩ | ⟨a, b'⟩⟩
    · exact l
    · exact absurd (linked_closed c₁ l).1 (sep u hu)
    · exact absurd b' (sep v hv)
    · exact absurd b' (sep u hu)
  · rcases linked_fork.mp l with l | l | ⟨-, ⟨a, b'⟩ | ⟨a, b'⟩⟩
    · exact absurd hu (sep u (linked_closed c₀ l).1)
    · exact l
    · exact absurd hu (sep u a)
    · exact absurd hv (sep v a)

/-- A full clique over a contraction lies in one of its two copies. -/
lemma clique_merge {g₀ g₁ : Graph ι} {c : Path} {K : Set (Token ι)}
    (k : FullClique (merge g₀ g₁) F c K) (c₀ : g₀.Closed) (c₁ : g₁.Closed)
    (sep : ∀ u, u ∈ g₀.support → u ∉ g₁.support) :
    FullClique g₀ F c K ∨ FullClique g₁ F c K := by
  have side : ∀ {h₀ h₁ : Graph ι}, h₀.Closed → h₁.Closed →
      (∀ u, u ∈ h₀.support → u ∉ h₁.support) → (∀ u v, (merge g₀ g₁).Linked u v →
        h₀.Linked u v ∨ h₁.Linked u v) →
      (∀ u s, (u, s) ∈ (merge g₀ g₁).vertices → (u, s) ∈ h₀.vertices ∨ (u, s) ∈ h₁.vertices) →
      ∀ u₀ ∈ K, u₀ ∈ h₀.support → FullClique h₀ F c K := by
    intro h₀ h₁ d₀ d₁ sp lk rv u₀ h0 m0
    have inG : ∀ v ∈ K, v ∈ h₀.support := by
      intro v hv
      by_cases e : v = u₀
      · subst e; exact m0
      rcases lk _ _ (k.2.2 u₀ h0 v hv (Ne.symm e)) with l | l
      · exact (linked_closed d₀ l).2
      · exact absurd (linked_closed d₁ l).1 (sp u₀ m0)
    have recG : ∀ v ∈ K, ∀ s, (v, s) ∈ (merge g₀ g₁).vertices → (v, s) ∈ h₀.vertices := by
      intro v hv s m
      rcases rv v s m with m | m
      · exact m
      · exact absurd (mem_support.mpr ⟨_, m⟩) (sp v (inG v hv))
    refine ⟨fun l hl => ?_, fun u hu => ?_, fun u hu v hv n => ?_⟩
    · obtain ⟨u, hu, m⟩ := k.1 l hl
      exact ⟨u, hu, recG u hu _ m⟩
    · obtain ⟨l, hl, m⟩ := k.2.1 u hu
      exact ⟨l, hl, recG u hu _ m⟩
    · rcases lk _ _ (k.2.2 u hu v hv n) with l | l
      · exact l
      · exact absurd (linked_closed d₁ l).1 (sp u (inG u hu))
  obtain ⟨u₀, h0, l0, -, m0⟩ := k.nonempty
  rcases Multiset.mem_add.mp m0 with m0 | m0
  · exact .inl (side c₀ c₁ sep (fun u v l => linked_merge.mp l)
      (fun u s m => Multiset.mem_add.mp m) u₀ h0 (mem_support.mpr ⟨_, m0⟩))
  · exact .inr (side c₁ c₀ (fun u a b => sep u b a) (fun u v l => (linked_merge.mp l).symm)
      (fun u s m => (Multiset.mem_add.mp m).symm) u₀ h0 (mem_support.mpr ⟨_, m0⟩))

/-- The conclusion of an `∧` instance at `y`, with a labelling witness.
See `lemmaO_subproof` for the canonical wire inclusion. -/
def AndAt (y : Addr) (F : Formula) (K : Set (Token ι)) (C : Context) (τ : FPT) : Prop :=
  ∃ (P Q : FPT) (fl : (FPT.and y P Q).Wire → ι) (g' : Graph ι),
    τ = C.plug (.and y P Q) ∧ (FPT.and y P Q).concl y = some F ∧
    lax (.and y P Q) fl y = some g' ∧ FullClique g' F [] K

/-- **Lemma O (clique origin).** A full clique over a pure conjunction `F` in the
drawing of a derivation with atomic axioms is carried, with all its edges, by the
conclusion of one `∧` instance whose formula is `F`. -/
theorem lemmaO (τ : FPT) : ∀ {f : τ.Wire → ι}, FGood τ → τ.Atomic → Function.Injective f →
    ∀ {z : Addr} {A F : Formula} {c : Path} {g : Graph ι} {K : Set (Token ι)},
    τ.concl z = some A → lax τ f z = some g → A.sub c = some F → F.PureConj →
    FullClique g F c K → ∃ (C : Context) (y : Addr), AndAt y F K C τ := by
  induction τ with
  | ax p q n =>
    intro f h _ _ z A F c g K hz hg hs hF k
    exfalso
    obtain ⟨u, -, l, hl, m⟩ := k.nonempty
    have ln := hF.leaf_ne_nil hl
    simp only [lax, axOp] at hg
    split_ifs at hg <;> (cases hg; simp [Graph.point] at m; simp_all)
  | ident => intro f h a; exact a.elim
  | star => intro f h _ _ z A F c g K hz hg; cases hg
  | mark x t ih =>
    intro f h ha hf z A F c g K hz hg hs hF k
    obtain ⟨C, y, P, Q, fl, g', e, h1, h2, h3⟩ := ih h.mark ha hf hz hg hs hF k
    exact ⟨.mark x C, y, P, Q, fl, g', by rw [e]; rfl, h1, h2, h3⟩
  | wk x A₀ t ih =>
    intro f h ha hf z A F c g K hz hg hs hF k
    by_cases e : z = x
    · subst e
      simp only [lax, addRoot, ite_true, Option.some.injEq] at hg
      subst hg
      obtain ⟨u, -, l, -, m⟩ := k.nonempty
      simp [Graph.empty] at m
    have hg' : lax t f z = some g := by simpa [lax, addRoot, e] using hg
    have hz' : t.concl z = some A := by simpa [FPT.concl, addRoot, e] using hz
    obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ := ih h.wk ha hf hz' hg' hs hF k
    exact ⟨.wk x A₀ C, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
  | mix p q ip iq =>
    intro f h ha hf z A F c g K hz hg hs hF k
    simp only [lax, mixOp] at hg
    cases ep : lax p (f ∘ Sum.inl) z with
    | some g₀ =>
      simp only [ep, Option.some_or, Option.some.injEq] at hg
      subst hg
      have pz : p.concl z ≠ none := fun e' => by
        have := (lax_none (f := f ∘ Sum.inl) h.mix.1.1).mpr e'
        rw [ep] at this; cases this
      have hz' : p.concl z = some A := by
        simp only [FPT.concl, mixOp] at hz
        cases e : p.concl z <;> simp_all
      obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ :=
        ip h.mix.1 ha.1 (hf.comp Sum.inl_injective) hz' ep hs hF k
      exact ⟨.mixL C q, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
    | none =>
      simp only [ep, Option.none_or] at hg
      have pz : p.concl z = none := (lax_none (f := f ∘ Sum.inl) h.mix.1.1).mp ep
      have hz' : q.concl z = some A := by simpa [FPT.concl, mixOp, pz] using hz
      obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ :=
        iq h.mix.2 ha.2 (hf.comp Sum.inr_injective) hz' hg hs hF k
      exact ⟨.mixR p C, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
  | un r x t ih =>
    intro f h ha hf z A F c g K hz hg hs hF k
    have ht := h.un
    by_cases e : z = x
    · subst e
      have hg₀ := hg
      simp only [lax, unOp, ite_true] at hg
      simp only [FPT.concl, unOp, ite_true] at hz
      cases r with
      | or₀ B =>
        obtain ⟨g₀, e₀, rfl⟩ := Option.map_eq_some_iff.mp hg
        obtain ⟨A₀, a₀, rfl⟩ := Option.map_eq_some_iff.mp hz
        match c, hs, k with
        | [], hs, _ => exact absurd (Option.some.inj hs).symm hF.ne_disj
        | true :: c', _, k =>
          exfalso
          obtain ⟨u, -, l, -, m⟩ := k.nonempty
          simp [Graph.fork, Graph.empty] at m
        | false :: c', hs, k =>
          have k' := clique_fork false false k (closedAt ht hf e₀) (by simp [Graph.Closed, Graph.empty])
            (by simp [Graph.empty, Graph.support])
          obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ := ih ht ha hf a₀ e₀ hs hF k'
          exact ⟨.un (.or₀ B) z C, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
      | or₁ A₁ =>
        obtain ⟨g₀, e₀, rfl⟩ := Option.map_eq_some_iff.mp hg
        obtain ⟨B₀, a₀, rfl⟩ := Option.map_eq_some_iff.mp hz
        match c, hs, k with
        | [], hs, _ => exact absurd (Option.some.inj hs).symm hF.ne_disj
        | false :: c', _, k =>
          exfalso
          obtain ⟨u, -, l, -, m⟩ := k.nonempty
          simp [Graph.fork, Graph.empty] at m
        | true :: c', hs, k =>
          have k' := clique_fork false true k (by simp [Graph.Closed, Graph.empty])
            (closedAt ht hf e₀) (by simp [Graph.empty, Graph.support])
          obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ := ih ht ha hf a₀ e₀ hs hF k'
          exact ⟨.un (.or₁ A₁) z C, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
      | or₂ =>
        simp only [URule.graph] at hg
        simp only [URule.fseq] at hz
        split at hg
        next g₀ g₁ e₀ e₁ =>
          cases hg
          split at hz
          next A₀ B₀ a₀ b₀ =>
            cases hz
            have sep : ∀ u, u ∈ g₀.support → u ∉ g₁.support :=
              fun u m => sepAt ht hf (by simp) e₀ e₁ m
            match c, hs, k with
            | [], hs, _ => exact absurd (Option.some.inj hs).symm hF.ne_disj
            | false :: c', hs, k =>
              have k' := clique_fork false false k (closedAt ht hf e₀) (closedAt ht hf e₁) sep
              obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ := ih ht ha hf a₀ e₀ hs hF k'
              exact ⟨.un .or₂ z C, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
            | true :: c', hs, k =>
              have k' := clique_fork false true k (closedAt ht hf e₀) (closedAt ht hf e₁) sep
              obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ := ih ht ha hf b₀ e₁ hs hF k'
              exact ⟨.un .or₂ z C, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
          next => cases hz
        next => cases hg
      | ctr =>
        simp only [URule.graph] at hg
        obtain ⟨A₀, a₂, a₃⟩ := fctr_seq_ne_none h.1.2.1
        have hA : A = A₀ := by
          simp only [URule.fseq, a₂, a₃, ite_true] at hz
          exact (Option.some.inj hz).symm
        subst hA
        split at hg
        next g₀ g₁ e₀ e₁ =>
          cases hg
          have sep : ∀ u, u ∈ g₀.support → u ∉ g₁.support :=
            fun u m => sepAt ht hf (by simp) e₀ e₁ m
          rcases clique_merge k (closedAt ht hf e₀) (closedAt ht hf e₁) sep with k' | k'
          · obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ := ih ht ha hf a₂ e₀ hs hF k'
            exact ⟨.un .ctr z C, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
          · obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ := ih ht ha hf a₃ e₁ hs hF k'
            exact ⟨.un .ctr z C, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
        next => cases hg
    by_cases i : z ∈ r.digits.map (· :: x)
    · simp [lax, unOp, e, i] at hg
    have hg' : lax t f z = some g := by simpa [lax, unOp, e, i] using hg
    have hz' : t.concl z = some A := by simpa [FPT.concl, unOp, e, i] using hz
    obtain ⟨C, y, P, Q, fl, g', e', h1, h2, h3⟩ := ih ht ha hf hz' hg' hs hF k
    exact ⟨.un r x C, y, P, Q, fl, g', by rw [e']; rfl, h1, h2, h3⟩
  | and x p q ip iq =>
    intro f h ha hf z A F c g K hz hg hs hF k
    have hp := h.and.1
    have hq := h.and.2
    have fl := hf.comp (Sum.inl_injective (α := p.Wire) (β := q.Wire))
    have fr := hf.comp (Sum.inr_injective (α := p.Wire) (β := q.Wire))
    by_cases e : z = x
    · subst e
      have hg₀ := hg
      simp only [lax, andOp, ite_true, andV] at hg
      simp only [FPT.concl, andOp, ite_true, andSeq, andV] at hz
      split at hg
      next g₀ g₁ e₀ e₁ =>
        cases hg
        split at hz
        next A₀ B₀ a₀ b₀ =>
          cases hz
          have sep : ∀ u, u ∈ g₀.support → u ∉ g₁.support := by
            intro u m₀ m₁
            obtain ⟨w₀, h₀⟩ := rangeAt hp fl e₀ m₀
            obtain ⟨w₁, h₁⟩ := rangeAt hq fr e₁ m₁
            have := hf (h₀.trans h₁.symm)
            cases this
          match c, hs, k with
          | [], hs, k =>
            refine ⟨.hole, z, p, q, f, _, rfl, ?_, hg₀, k⟩
            simp only [FPT.concl, andOp, ite_true, andSeq, andV, a₀, b₀]
            exact hs
          | false :: c', hs, k =>
            have k' := clique_fork true false k (closedAt hp fl e₀) (closedAt hq fr e₁) sep
            obtain ⟨C, y, P, Q, fl', g', e', h1, h2, h3⟩ := ip hp ha.1 fl a₀ e₀ hs hF k'
            exact ⟨.andL z C q, y, P, Q, fl', g', by rw [e']; rfl, h1, h2, h3⟩
          | true :: c', hs, k =>
            have k' := clique_fork true true k (closedAt hp fl e₀) (closedAt hq fr e₁) sep
            obtain ⟨C, y, P, Q, fl', g', e', h1, h2, h3⟩ := iq hq ha.2 fr b₀ e₁ hs hF k'
            exact ⟨.andR z p C, y, P, Q, fl', g', by rw [e']; rfl, h1, h2, h3⟩
        next => cases hz
      next => cases hg
    by_cases e0 : z = 0 :: x
    · simp [lax, andOp, e0] at hg
    by_cases e1 : z = 1 :: x
    · simp [lax, andOp, e1] at hg
    simp only [lax, andOp, e, e0, e1, ite_false] at hg
    simp only [FPT.concl, andOp, e, e0, e1, ite_false] at hz
    cases ep : lax p (f ∘ Sum.inl) z with
    | some g₀ =>
      simp only [ep, Option.some_or, Option.some.injEq] at hg
      subst hg
      have pz : p.concl z ≠ none := fun e' => by
        have := (lax_none (f := f ∘ Sum.inl) hp.1).mpr e'
        rw [ep] at this; cases this
      have hz' : p.concl z = some A := by cases e : p.concl z <;> simp_all
      obtain ⟨C, y, P, Q, fl', g', e', h1, h2, h3⟩ := ip hp ha.1 fl hz' ep hs hF k
      exact ⟨.andL x C q, y, P, Q, fl', g', by rw [e']; rfl, h1, h2, h3⟩
    | none =>
      simp only [ep, Option.none_or] at hg
      have pz : p.concl z = none := (lax_none (f := f ∘ Sum.inl) hp.1).mp ep
      have hz' : q.concl z = some A := by simpa [pz] using hz
      obtain ⟨C, y, P, Q, fl', g', e', h1, h2, h3⟩ := iq hq ha.2 fr hz' hg hs hF k
      exact ⟨.andR x p C, y, P, Q, fl', g', by rw [e']; rfl, h1, h2, h3⟩

/-! ## Lemma Ed -/

/-- The `∧` instance at `y`, with conclusion formula `B`, that creates the edge
`(u, v)`: `u` lies in its left conjunct and `v` in its right one. -/
def EdgeAt (y : Addr) (B : Formula) (u v : Token ι) (C : Context) (τ : FPT) : Prop :=
  ∃ (P Q : FPT) (fl : (FPT.and y P Q).Wire → ι) (g' : Graph ι) (s s' : Path),
    τ = C.plug (.and y P Q) ∧ (FPT.and y P Q).concl y = some B ∧
    lax (.and y P Q) fl y = some g' ∧ (u, false :: s) ∈ g'.vertices ∧
    (v, true :: s') ∈ g'.vertices ∧ (u, v) ∈ g'.edges

/-- The conclusion of Lemma Ed at a root of formula `A`. -/
def EdgeOrigin (A : Formula) (g : Graph ι) (u v : Token ι) (τ : FPT) : Prop :=
  ∃ (c s s' : Path) (B : Formula), (u, c ++ false :: s) ∈ g.vertices ∧
    (v, c ++ true :: s') ∈ g.vertices ∧ A.sub c = some B ∧ (∃ D E, B = .conj D E) ∧
    ∃ C y, EdgeAt y B u v C τ

lemma EdgeOrigin.lift {A A' : Formula} {g g' : Graph ι} {u v : Token ι} {τ τ' : FPT}
    (e : EdgeOrigin A g u v τ) (d : Bool) (hA : ∀ c, A'.sub (d :: c) = A.sub c)
    (rc : ∀ w s, (w, s) ∈ g.vertices → (w, d :: s) ∈ g'.vertices)
    (ctx : ∀ C y B, EdgeAt y B u v C τ → ∃ C', EdgeAt y B u v C' τ') :
    EdgeOrigin A' g' u v τ' := by
  obtain ⟨c, s, s', B, m₁, m₂, hs, hB, C, y, eA⟩ := e
  obtain ⟨C', eA'⟩ := ctx C y B eA
  exact ⟨d :: c, s, s', B, rc _ _ m₁, rc _ _ m₂, by rw [hA]; exact hs, hB, C', y, eA'⟩

lemma EdgeOrigin.same {A : Formula} {g g' : Graph ι} {u v : Token ι} {τ τ' : FPT}
    (e : EdgeOrigin A g u v τ)
    (rc : ∀ w s, (w, s) ∈ g.vertices → (w, s) ∈ g'.vertices)
    (ctx : ∀ C y B, EdgeAt y B u v C τ → ∃ C', EdgeAt y B u v C' τ') :
    EdgeOrigin A g' u v τ' := by
  obtain ⟨c, s, s', B, m₁, m₂, hs, hB, C, y, eA⟩ := e
  obtain ⟨C', eA'⟩ := ctx C y B eA
  exact ⟨c, s, s', B, rc _ _ m₁, rc _ _ m₂, hs, hB, C', y, eA'⟩

/-- Moving an `∧` instance into a larger context. -/
lemma EdgeAt.into {y : Addr} {B : Formula} {u v : Token ι} {C : Context} {τ : FPT}
    (D : Context) (e : EdgeAt y B u v C τ) : EdgeAt y B u v (D.comp C) (D.plug τ) := by
  obtain ⟨P, Q, fl, g', s, s', rfl, h1, h2, h3, h4, h5⟩ := e
  exact ⟨P, Q, fl, g', s, s', (Context.plug_comp D C _).symm, h1, h2, h3, h4, h5⟩

/-- **Lemma Ed (where edges come from).** In a derivation with atomic axioms, an edge
joins tokens over leaves `c ++ false :: s` and `c ++ true :: s'`. The subformula at
the lowest common ancestor `c` is a conjunction, and one `∧` instance with this
conclusion formula creates the edge, its two tokens on its two sides. -/
theorem lemmaEd (τ : FPT) : ∀ {f : τ.Wire → ι}, FGood τ → τ.Atomic → Function.Injective f →
    ∀ {z : Addr} {A : Formula} {g : Graph ι} {u v : Token ι},
    τ.concl z = some A → lax τ f z = some g → (u, v) ∈ g.edges → EdgeOrigin A g u v τ := by
  induction τ with
  | ax p q n =>
    intro f h _ _ z A g u v hz hg e
    simp only [lax, axOp] at hg
    split_ifs at hg <;> (cases hg; simp [Graph.point] at e)
  | ident => intro f h a; exact a.elim
  | star => intro f h _ _ z A g u v hz hg; cases hg
  | mark x t ih =>
    intro f h ha hf z A g u v hz hg e
    exact (ih h.mark ha hf hz hg e).same (fun _ _ m => m)
      (fun C y B k => ⟨(Context.mark x .hole).comp C, k.into (.mark x .hole)⟩)
  | wk x A₀ t ih =>
    intro f h ha hf z A g u v hz hg e
    by_cases ez : z = x
    · subst ez
      simp only [lax, addRoot, ite_true, Option.some.injEq] at hg
      subst hg
      simp [Graph.empty] at e
    have hg' : lax t f z = some g := by simpa [lax, addRoot, ez] using hg
    have hz' : t.concl z = some A := by simpa [FPT.concl, addRoot, ez] using hz
    exact (ih h.wk ha hf hz' hg' e).same (fun _ _ m => m)
      (fun C y B k => ⟨(Context.wk x A₀ .hole).comp C, k.into (.wk x A₀ .hole)⟩)
  | mix p q ip iq =>
    intro f h ha hf z A g u v hz hg e
    simp only [lax, mixOp] at hg
    cases ep : lax p (f ∘ Sum.inl) z with
    | some g₀ =>
      simp only [ep, Option.some_or, Option.some.injEq] at hg
      subst hg
      have pz : p.concl z ≠ none := fun e' => by
        have := (lax_none (f := f ∘ Sum.inl) h.mix.1.1).mpr e'
        rw [ep] at this; cases this
      have hz' : p.concl z = some A := by
        simp only [FPT.concl, mixOp] at hz
        cases e : p.concl z <;> simp_all
      exact (ip h.mix.1 ha.1 (hf.comp Sum.inl_injective) hz' ep e).same (fun _ _ m => m)
        (fun C y B k => ⟨(Context.mixL .hole q).comp C, k.into (.mixL .hole q)⟩)
    | none =>
      simp only [ep, Option.none_or] at hg
      have pz : p.concl z = none := (lax_none (f := f ∘ Sum.inl) h.mix.1.1).mp ep
      have hz' : q.concl z = some A := by simpa [FPT.concl, mixOp, pz] using hz
      exact (iq h.mix.2 ha.2 (hf.comp Sum.inr_injective) hz' hg e).same (fun _ _ m => m)
        (fun C y B k => ⟨(Context.mixR p .hole).comp C, k.into (.mixR p .hole)⟩)
  | un r x t ih =>
    intro f h ha hf z A g u v hz hg e
    have ht := h.un
    have up : ∀ C y B, EdgeAt y B u v C t → ∃ C', EdgeAt y B u v C' (.un r x t) :=
      fun C y B k => ⟨(Context.un r x .hole).comp C, k.into (.un r x .hole)⟩
    by_cases ez : z = x
    · subst ez
      simp only [lax, unOp, ite_true] at hg
      simp only [FPT.concl, unOp, ite_true] at hz
      cases r with
      | or₀ B₀ =>
        obtain ⟨g₀, e₀, rfl⟩ := Option.map_eq_some_iff.mp hg
        obtain ⟨A₀, a₀, rfl⟩ := Option.map_eq_some_iff.mp hz
        have e' : (u, v) ∈ g₀.edges := by simpa [Graph.fork, Graph.empty] using e
        exact (ih ht ha hf a₀ e₀ e').lift false (fun _ => rfl)
          (fun _ _ m => left_record.mpr m) up
      | or₁ A₁ =>
        obtain ⟨g₀, e₀, rfl⟩ := Option.map_eq_some_iff.mp hg
        obtain ⟨B₀, a₀, rfl⟩ := Option.map_eq_some_iff.mp hz
        have e' : (u, v) ∈ g₀.edges := by simpa [Graph.fork, Graph.empty] using e
        exact (ih ht ha hf a₀ e₀ e').lift true (fun _ => rfl)
          (fun _ _ m => right_record.mpr m) up
      | or₂ =>
        simp only [URule.graph] at hg
        simp only [URule.fseq] at hz
        split at hg
        next g₀ g₁ e₀ e₁ =>
          cases hg
          split at hz
          next A₀ B₀ a₀ b₀ =>
            cases hz
            simp only [Graph.fork, Multiset.mem_add, Bool.false_eq_true, ite_false,
              Multiset.notMem_zero, or_false] at e
            rcases e with e | e
            · exact (ih ht ha hf a₀ e₀ e).lift false (fun _ => rfl)
                (fun _ _ m => left_record.mpr m) up
            · exact (ih ht ha hf b₀ e₁ e).lift true (fun _ => rfl)
                (fun _ _ m => right_record.mpr m) up
          next => cases hz
        next => cases hg
      | ctr =>
        simp only [URule.graph] at hg
        obtain ⟨A₀, a₂, a₃⟩ := fctr_seq_ne_none h.1.2.1
        have hA : A = A₀ := by
          simp only [URule.fseq, a₂, a₃, ite_true] at hz
          exact (Option.some.inj hz).symm
        subst hA
        split at hg
        next g₀ g₁ e₀ e₁ =>
          cases hg
          rcases Multiset.mem_add.mp e with e | e
          · exact (ih ht ha hf a₂ e₀ e).same (fun _ _ m => Multiset.mem_add.mpr (.inl m)) up
          · exact (ih ht ha hf a₃ e₁ e).same (fun _ _ m => Multiset.mem_add.mpr (.inr m)) up
        next => cases hg
    by_cases i : z ∈ r.digits.map (· :: x)
    · simp [lax, unOp, ez, i] at hg
    have hg' : lax t f z = some g := by simpa [lax, unOp, ez, i] using hg
    have hz' : t.concl z = some A := by simpa [FPT.concl, unOp, ez, i] using hz
    exact (ih ht ha hf hz' hg' e).same (fun _ _ m => m) up
  | and x p q ip iq =>
    intro f h ha hf z A g u v hz hg e
    have hp := h.and.1
    have hq := h.and.2
    have fl := hf.comp (Sum.inl_injective (α := p.Wire) (β := q.Wire))
    have fr := hf.comp (Sum.inr_injective (α := p.Wire) (β := q.Wire))
    have upL : ∀ C y B, EdgeAt y B u v C p → ∃ C', EdgeAt y B u v C' (.and x p q) :=
      fun C y B k => ⟨(Context.andL x .hole q).comp C, k.into (.andL x .hole q)⟩
    have upR : ∀ C y B, EdgeAt y B u v C q → ∃ C', EdgeAt y B u v C' (.and x p q) :=
      fun C y B k => ⟨(Context.andR x p .hole).comp C, k.into (.andR x p .hole)⟩
    by_cases ez : z = x
    · subst ez
      have hg₀ := hg
      have hz₀ := hz
      simp only [lax, andOp, ite_true, andV] at hg
      simp only [FPT.concl, andOp, ite_true, andSeq, andV] at hz
      split at hg
      next g₀ g₁ e₀ e₁ =>
        cases hg
        split at hz
        next A₀ B₀ a₀ b₀ =>
          cases hz
          simp only [Graph.fork, Multiset.mem_add, ite_true] at e
          rcases e with (e | e) | e
          · exact (ip hp ha.1 fl a₀ e₀ e).lift false (fun _ => rfl)
              (fun _ _ m => left_record.mpr m) upL
          · exact (iq hq ha.2 fr b₀ e₁ e).lift true (fun _ => rfl)
              (fun _ _ m => right_record.mpr m) upR
          · obtain ⟨k1, k2⟩ := Multiset.mem_product.mp e
            obtain ⟨⟨a, s⟩, v1, e1⟩ := Multiset.mem_map.mp k1
            obtain ⟨⟨a', s'⟩, v2, e2⟩ := Multiset.mem_map.mp k2
            simp only at e1 e2
            subst e1 e2
            refine ⟨[], s, s', .conj A₀ B₀, left_record.mpr v1, right_record.mpr v2, rfl,
              ⟨_, _, rfl⟩, .hole, z, p, q, f, _, s, s', rfl, hz₀, hg₀,
              left_record.mpr v1, right_record.mpr v2, ?_⟩
            simp only [Graph.fork, Multiset.mem_add, ite_true]
            exact .inr (Multiset.mem_product.mpr ⟨Multiset.mem_map.mpr ⟨_, v1, rfl⟩,
              Multiset.mem_map.mpr ⟨_, v2, rfl⟩⟩)
        next => cases hz
      next => cases hg
    by_cases e0 : z = 0 :: x
    · simp [lax, andOp, e0] at hg
    by_cases e1 : z = 1 :: x
    · simp [lax, andOp, e1] at hg
    simp only [lax, andOp, ez, e0, e1, ite_false] at hg
    simp only [FPT.concl, andOp, ez, e0, e1, ite_false] at hz
    cases ep : lax p (f ∘ Sum.inl) z with
    | some g₀ =>
      simp only [ep, Option.some_or, Option.some.injEq] at hg
      subst hg
      have pz : p.concl z ≠ none := fun e' => by
        have := (lax_none (f := f ∘ Sum.inl) hp.1).mpr e'
        rw [ep] at this; cases this
      have hz' : p.concl z = some A := by cases e : p.concl z <;> simp_all
      exact (ip hp ha.1 fl hz' ep e).same (fun _ _ m => m) upL
    | none =>
      simp only [ep, Option.none_or] at hg
      have pz : p.concl z = none := (lax_none (f := f ∘ Sum.inl) hp.1).mp ep
      have hz' : q.concl z = some A := by simpa [pz] using hz
      exact (iq hq ha.2 fr hz' hg e).same (fun _ _ m => m) upR

/-! ## Lemma Λ -/

lemma fg_lit_adj {n : ℕ} {s : Bool} (a b : (FG (.lit n s)).V) :
    ¬ (FG (.lit n s)).G.Adj a b := by
  have : a = b := by cases s <;> exact Subsingleton.elim (α := Unit) a b
  subst this
  exact (FG _).G.irrefl

lemma fg_disj_adj {A B : Formula} {a b : (FG (.disj A B)).V}
    (h : (FG (.disj A B)).G.Adj a b) :
    (∃ a' b', a = Sum.inl a' ∧ b = Sum.inl b' ∧ (FG A).G.Adj a' b') ∨
    (∃ a' b', a = Sum.inr a' ∧ b = Sum.inr b' ∧ (FG B).G.Adj a' b') := by
  rcases a with a' | a' <;> rcases b with b' | b'
  · exact .inl ⟨a', b', rfl, rfl, h⟩
  · exact h.elim
  · exact h.elim
  · exact .inr ⟨a', b', rfl, rfl, h⟩

lemma leaf_fmPath : ∀ (A : Formula) (a : (FG A).V), A.LeafPath (fmPath A a)
  | .lit _ false, _ => trivial
  | .lit _ true, _ => trivial
  | .conj A _, .inl a => leaf_fmPath A a
  | .conj _ B, .inr b => leaf_fmPath B b
  | .disj A _, .inl a => leaf_fmPath A a
  | .disj _ B, .inr b => leaf_fmPath B b

/-- Below disjunctions only, a leaf adjacent to a leaf under `c` is under `c` too. -/
lemma adj_under : ∀ (A : Formula) {c : Path} {F : Formula} {l : Path} {a b : (FG A).V},
    A.sub c = some F →
    (∀ (c₁ : Path) (d : Bool) (c₂ : Path), c₁ ++ d :: c₂ = c →
      ∃ D E, A.sub c₁ = some (.disj D E)) →
    fmPath A a = c ++ l → (FG A).G.Adj a b → ∃ l', F.LeafPath l' ∧ fmPath A b = c ++ l'
  | .lit n s, _, _, _, a, b, _, _, _, adj => (fg_lit_adj a b adj).elim
  | .conj A B, [], F, _, a, b, hs, _, _, _ => by
    obtain rfl : F = .conj A B := (Option.some.inj hs).symm
    exact ⟨fmPath (.conj A B) b, leaf_fmPath _ b, rfl⟩
  | .conj A B, d :: c, _, _, _, _, _, anc, _, _ => by
    obtain ⟨D, E, h⟩ := anc [] d c rfl
    cases h
  | .disj A B, [], F, _, a, b, hs, _, _, _ => by
    obtain rfl : F = .disj A B := (Option.some.inj hs).symm
    exact ⟨fmPath (.disj A B) b, leaf_fmPath _ b, rfl⟩
  | .disj A B, d :: c, F, l, a, b, hs, anc, pa, adj => by
    rcases fg_disj_adj adj with ⟨a', b', rfl, rfl, adj'⟩ | ⟨a', b', rfl, rfl, adj'⟩
    · have pa' : false :: fmPath A a' = d :: (c ++ l) := pa
      obtain ⟨rfl, pa2⟩ := List.cons.inj pa'
      obtain ⟨l', hl', pb⟩ := adj_under A hs
        (fun c₁ d' c₂ e => anc (false :: c₁) d' c₂ (by rw [← e]; rfl)) pa2 adj'
      exact ⟨l', hl', show false :: fmPath A b' = false :: (c ++ l') by rw [pb]⟩
    · have pa' : true :: fmPath B a' = d :: (c ++ l) := pa
      obtain ⟨rfl, pa2⟩ := List.cons.inj pa'
      obtain ⟨l', hl', pb⟩ := adj_under B hs
        (fun c₁ d' c₂ e => anc (true :: c₁) d' c₂ (by rw [← e]; rfl)) pa2 adj'
      exact ⟨l', hl', show true :: fmPath B b' = true :: (c ++ l') by rw [pb]⟩

/-- **Lemma Λ (clique liveness).** Let `K` be a full clique over a position of a
conclusion occurrence whose proper ancestors are all disjunctions. If the partner
of every token of `K` lies at a literal root, the wires of `K` are in the hub. -/
theorem lemmaΛ {τ : FPT} {f : τ.Wire → ι} (h : FGood τ) (hf : Function.Injective f)
    {z : Addr} {A F : Formula} {c : Path} {g : Graph ι} {K : Set (Token ι)}
    (hz : τ.concl z = some A) (hg : lax τ f z = some g) (hs : A.sub c = some F)
    (anc : ∀ (c₁ : Path) (d : Bool) (c₂ : Path), c₁ ++ d :: c₂ = c →
      ∃ D E, A.sub c₁ = some (.disj D E))
    (k : FullClique g F c K)
    (partner : ∀ u ∈ K, ∃ z' n b g', τ.concl z' = some (.lit n b) ∧ lax τ f z' = some g' ∧
      (u.1, !u.2) ∈ g'.support) :
    ∀ u ∈ K, u.1 ∈ Hub τ.concl (lax τ f) ∅ := by
  have al : Allowed τ.concl (lax τ f) ∅ {i | ∃ u ∈ K, u.1 = i} := by
    intro z' A' g' sl
    refine ⟨?_, fun _ => Set.notMem_empty _⟩
    intro u a m b adj
    obtain ⟨m, w, hw, ew⟩ := keep_record.mp m
    have uz' : u ∈ g'.support := mem_support.mpr ⟨_, m⟩
    obtain ⟨lw, -, mw⟩ := k.2.1 w hw
    have wz : w ∈ g.support := mem_support.mpr ⟨_, mw⟩
    by_cases eu : u = w
    · subst eu
      have ez : z' = z := by
        by_contra n
        exact sepAt h hf n sl.2 hg uz' wz
      subst ez
      obtain rfl : A' = A := Option.some.inj (sl.1.symm.trans hz)
      obtain rfl : g' = g := Option.some.inj (sl.2.symm.trans hg)
      have pa : fmPath A' a = c ++ lw := recUnique h hf hg m mw
      obtain ⟨l', hl', pb⟩ := adj_under A' hs anc pa adj
      obtain ⟨v, hv, mv⟩ := k.1 l' hl'
      have mv' : (v, fmPath A' b) ∈ g'.vertices := by rw [pb]; exact mv
      refine ⟨v, b, keep_record.mpr ⟨mv', v, hv, rfl⟩, ?_, (FG A').G.irrefl⟩
      have nuv : u ≠ v := by
        rintro rfl
        have := recUnique h hf hg m mv'
        exact (FG A').G.ne_of_adj adj (fmPath_injective A' this)
      exact keep_link.mpr ⟨k.2.2 u hw v hv nuv, ⟨u, hw, rfl⟩, ⟨v, hv, rfl⟩⟩
    · have pu : u = (w.1, !w.2) := by
        obtain ⟨u1, u2⟩ := u
        obtain ⟨w1, w2⟩ := w
        simp only at ew ⊢
        subst ew
        cases u2 <;> cases w2 <;> simp_all
      obtain ⟨z'', n, bb, g'', lz, lg, lm⟩ := partner w hw
      have ez : z' = z'' := by
        by_contra ne
        exact sepAt h hf ne sl.2 lg uz' (pu ▸ lm)
      subst ez
      obtain rfl : A' = .lit n bb := Option.some.inj (sl.1.symm.trans lz)
      exact (fg_lit_adj a b adj).elim
  intro u hu
  exact al.subset_hub ⟨u, hu, rfl⟩

end PWS.LKStar.Weak.Full
