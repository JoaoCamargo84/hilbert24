import ProofsWithoutSyntax.Clauses

/-!
# Propositions, their graphs, and Lemma 4.1

* `Formula ι` — propositions over the variables `ι` (§2), with valuations and truth;
* `Formula.toGraph φ` — the `𝒜`-labelled graph `G(φ)` of `φ` (§3);
* `Formula.isTrue_iff_graphTrue` — **Lemma 4.1**: `φ` is true iff `G(φ)` is true.
-/

namespace PWS

universe u

/-- Propositions (§2): generated freely from variables by `∧`, `∨`, `⇒`, `¬`, `1`, `0`. -/
inductive Formula (ι : Type u) where
  /-- a variable `p` -/
  | var (p : ι)
  /-- `1` (true) -/
  | tt
  /-- `0` (false) -/
  | ff
  /-- `¬φ` -/
  | not (φ : Formula ι)
  /-- `φ ∧ ψ` -/
  | and (φ ψ : Formula ι)
  /-- `φ ∨ ψ` -/
  | or (φ ψ : Formula ι)
  /-- `φ ⇒ ψ` -/
  | imp (φ ψ : Formula ι)

namespace Formula

variable {ι : Type u}

/-- The extension `f̂` of a valuation `f : ι → {0, 1}` to propositions. -/
def eval (f : ι → Bool) : Formula ι → Bool
  | var p => f p
  | tt => true
  | ff => false
  | not φ => !φ.eval f
  | and φ ψ => φ.eval f && ψ.eval f
  | or φ ψ => φ.eval f || ψ.eval f
  | imp φ ψ => !φ.eval f || ψ.eval f

/-- A proposition is *true* if it evaluates to `1` under every valuation. -/
def IsTrue (φ : Formula ι) : Prop :=
  ∀ f : ι → Bool, φ.eval f = true

end Formula

/-- A (bundled) finite `𝒜`-labelled graph. -/
structure LGraph (ι : Type u) where
  /-- vertices -/
  V : Type
  [instFintype : Fintype V]
  /-- edges -/
  G : SimpleGraph V
  /-- labels -/
  label : V → Atom ι

attribute [instance] LGraph.instFintype

namespace LGraph

variable {ι : Type u}

/-- An atom `a`, identified with a single vertex labelled `a`. -/
def atom (a : Atom ι) : LGraph ι where
  V := Unit
  G := ⊥
  label _ := a

/-- `¬G`: complement the graph and every label. -/
def neg (X : LGraph ι) : LGraph ι where
  V := X.V
  G := X.Gᶜ
  label := Atom.dual ∘ X.label

/-- The union `G ∨ G'`. -/
def union (X Y : LGraph ι) : LGraph ι where
  V := X.V ⊕ Y.V
  G := gUnion X.G Y.G
  label := Sum.elim X.label Y.label

/-- The join `G ∧ G'`. -/
def join (X Y : LGraph ι) : LGraph ι where
  V := X.V ⊕ Y.V
  G := gJoin X.G Y.G
  label := Sum.elim X.label Y.label

/-- `G ⇒ G' = (¬G) ∨ G'`. -/
def imp (X Y : LGraph ι) : LGraph ι := union X.neg Y

end LGraph

namespace Formula

variable {ι : Type u}

/-- The `𝒜`-labelled graph `G(φ)` of a proposition `φ` (§3). -/
def toGraph : Formula ι → LGraph ι
  | var p => LGraph.atom (.pos p)
  | tt => LGraph.atom .one
  | ff => LGraph.atom .zero
  | not φ => φ.toGraph.neg
  | and φ ψ => φ.toGraph.join ψ.toGraph
  | or φ ψ => φ.toGraph.union ψ.toGraph
  | imp φ ψ => φ.toGraph.imp ψ.toGraph

instance nonempty_toGraph_V (φ : Formula ι) : Nonempty φ.toGraph.V := by
  induction φ with
  | var p => exact ⟨()⟩
  | tt => exact ⟨()⟩
  | ff => exact ⟨()⟩
  | not φ ih => exact ih
  | and φ ψ ih _ => exact ⟨Sum.inl ih.some⟩
  | or φ ψ ih _ => exact ⟨Sum.inl ih.some⟩
  | imp φ ψ ih _ => exact ⟨Sum.inl ih.some⟩

end Formula

/-! ## Graphs of propositions are cographs -/

section Cographs

variable {V : Type*} {W : Type*}

lemma P4Free.of_subsingleton [Subsingleton V] (G : SimpleGraph V) : P4Free G :=
  fun v w _ _ h => h.ne.1 (Subsingleton.elim v w)

/-- The complement of a `P₄`-free graph is `P₄`-free (`P₄` is self-complementary). -/
lemma P4Free.compl {G : SimpleGraph V} (h : P4Free G) : P4Free Gᶜ := by
  intro v w x y hp
  obtain ⟨-, n2, n3, -, n5, -⟩ := hp.ne
  obtain ⟨hvw, hwx, hxy, hvx, hvy, hwy⟩ := hp
  simp only [SimpleGraph.compl_adj, not_and, not_not] at hvw hwx hxy hvx hvy hwy
  exact h w y v x ⟨hwy n5, (hvy n3).symm, hvx n2, fun e => hvw.2 e.symm, hwx.2,
    fun e => hxy.2 e.symm⟩

lemma P4Free.gUnion {G : SimpleGraph V} {H : SimpleGraph W} (hG : P4Free G) (hH : P4Free H) :
    P4Free (gUnion G H) := by
  rintro (v | v) (w | w) (x | x) (y | y) h <;>
    simp only [IsP4, gUnion_inl_inl, gUnion_inr_inr, gUnion_inl_inr, gUnion_inr_inl,
      false_and, and_false] at h <;>
    first | exact hG _ _ _ _ h | exact hH _ _ _ _ h

lemma P4Free.gJoin {G : SimpleGraph V} {H : SimpleGraph W} (hG : P4Free G) (hH : P4Free H) :
    P4Free (gJoin G H) := by
  have := (hG.compl.gUnion hH.compl).compl
  rwa [compl_gUnion, compl_compl, compl_compl] at this

lemma Formula.p4Free_toGraph {ι : Type u} (φ : Formula ι) : P4Free φ.toGraph.G := by
  induction φ with
  | var p => exact P4Free.of_subsingleton (V := Unit) _
  | tt => exact P4Free.of_subsingleton (V := Unit) _
  | ff => exact P4Free.of_subsingleton (V := Unit) _
  | not φ ih => exact ih.compl
  | and φ ψ ih₁ ih₂ => exact ih₁.gJoin ih₂
  | or φ ψ ih₁ ih₂ => exact ih₁.gUnion ih₂
  | imp φ ψ ih₁ ih₂ => exact ih₁.compl.gUnion ih₂

/-- The graph `G(φ)` of any proposition is a cograph. -/
theorem Formula.isCograph_toGraph {ι : Type u} (φ : Formula ι) : IsCograph φ.toGraph.G :=
  isCograph_iff.mpr ⟨inferInstance, φ.p4Free_toGraph⟩

end Cographs

/-! ## Lemma 4.1 -/

section Lemma41

variable {ι : Type*} {V : Type*} {W : Type*}

/-- Some clause of `(G, ℓ)` has all its labels false under `f`. -/
def Falsified (f : ι → Bool) (G : SimpleGraph V) (ℓ : V → Atom ι) : Prop :=
  ∃ K, IsClause G K ∧ ∀ v ∈ K, (ℓ v).eval f = false

/-- A labelled graph is true iff no valuation falsifies one of its clauses. -/
lemma graphTrue_iff_forall_not_falsified {G : SimpleGraph V} {ℓ : V → Atom ι} :
    GraphTrue G ℓ ↔ ∀ f, ¬Falsified f G ℓ := by
  constructor
  · rintro hT f ⟨K, hK, hfalse⟩
    rcases hT K hK with ⟨v, hv, h1⟩ | ⟨v, hv, w, hw, p, hd | hd⟩
    · have := hfalse v hv
      rw [h1] at this
      simp at this
    · have h1 := hfalse v hv
      have h2 := hfalse w hw
      rw [hd.1] at h1
      rw [hd.2] at h2
      simp only [Atom.eval_pos, Atom.eval_neg] at h1 h2
      rw [h1] at h2
      simp at h2
    · have h1 := hfalse v hv
      have h2 := hfalse w hw
      rw [hd.1] at h1
      rw [hd.2] at h2
      simp only [Atom.eval_pos, Atom.eval_neg] at h1 h2
      rw [h2] at h1
      simp at h1
  · intro h K hK
    classical
    by_contra hnot
    apply h (fun p => decide (∃ w ∈ K, ℓ w = .neg p))
    refine ⟨K, hK, fun v hv => ?_⟩
    simp only [ClauseTrue, not_or, not_exists, not_and] at hnot
    obtain ⟨h1, h2⟩ := hnot
    cases hℓ : ℓ v with
    | pos p =>
      simp only [Atom.eval_pos, decide_eq_false_iff_not, not_exists, not_and]
      intro w hw hw'
      exact h2 v hv w hw ⟨p, Or.inl ⟨hℓ, hw'⟩⟩
    | neg p =>
      simp only [Atom.eval_neg, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]
      exact ⟨v, hv, hℓ⟩
    | one => exact absurd hℓ (h1 v hv)
    | zero => rfl

lemma isClause_of_subsingleton [Subsingleton V] [Nonempty V] {G : SimpleGraph V} {K : Set V} :
    IsClause G K ↔ K = Set.univ := by
  constructor
  · intro hK
    obtain ⟨y, hy⟩ := hK.nonempty
    ext x
    simp only [Set.mem_univ, iff_true]
    rwa [Subsingleton.elim x y]
  · rintro rfl
    refine ⟨fun a _ b _ hab => ?_, fun t _ _ => Set.subset_univ t⟩
    rw [Subsingleton.elim a b] at hab
    exact G.irrefl hab

lemma falsified_unit {f : ι → Bool} {G : SimpleGraph Unit} {ℓ : Unit → Atom ι} :
    Falsified f G ℓ ↔ (ℓ ()).eval f = false := by
  constructor
  · rintro ⟨K, hK, h⟩
    rw [isClause_of_subsingleton] at hK
    subst hK
    exact h () trivial
  · intro h
    exact ⟨Set.univ, isClause_of_subsingleton.mpr rfl, fun v _ => h⟩

/-- Clauses of a union are unions of clauses. -/
lemma isClause_gUnion_iff {G : SimpleGraph V} {H : SimpleGraph W} {K : Set (V ⊕ W)} :
    IsClause (gUnion G H) K ↔ IsClause G (Sum.inl ⁻¹' K) ∧ IsClause H (Sum.inr ⁻¹' K) := by
  constructor
  · rintro ⟨hst, hmax⟩
    refine ⟨⟨fun a ha b hb => hst ha hb, fun t ht hKt => ?_⟩,
      ⟨fun a ha b hb => hst ha hb, fun t ht hKt => ?_⟩⟩
    · let K' : Set (V ⊕ W) := {z | Sum.elim (· ∈ t) (fun c => Sum.inr c ∈ K) z}
      have hK' : IsStable (gUnion G H) K' := by
        rintro (a | a) ha (b | b) hb
        · exact ht ha hb
        · exact fun h => h
        · exact fun h => h
        · exact hst ha hb
      have hsub : K ⊆ K' := by
        rintro (a | a) h
        · exact hKt h
        · exact h
      intro a ha
      exact hmax hK' hsub (show Sum.inl a ∈ K' from ha)
    · let K' : Set (V ⊕ W) := {z | Sum.elim (fun c => Sum.inl c ∈ K) (· ∈ t) z}
      have hK' : IsStable (gUnion G H) K' := by
        rintro (a | a) ha (b | b) hb
        · exact hst ha hb
        · exact fun h => h
        · exact fun h => h
        · exact ht ha hb
      have hsub : K ⊆ K' := by
        rintro (a | a) h
        · exact h
        · exact hKt h
      intro a ha
      exact hmax hK' hsub (show Sum.inr a ∈ K' from ha)
  · rintro ⟨⟨hst1, hmax1⟩, ⟨hst2, hmax2⟩⟩
    refine ⟨?_, fun t ht hKt => ?_⟩
    · rintro (a | a) ha (b | b) hb
      · exact hst1 ha hb
      · exact fun h => h
      · exact fun h => h
      · exact hst2 ha hb
    · have h1 := hmax1 (t := Sum.inl ⁻¹' t) (fun a ha b hb => ht ha hb) (fun a ha => hKt ha)
      have h2 := hmax2 (t := Sum.inr ⁻¹' t) (fun a ha b hb => ht ha hb) (fun a ha => hKt ha)
      rintro (a | a) ha
      · exact h1 ha
      · exact h2 ha

lemma falsified_gUnion {f : ι → Bool} {G : SimpleGraph V} {H : SimpleGraph W}
    {ℓ₁ : V → Atom ι} {ℓ₂ : W → Atom ι} :
    Falsified f (gUnion G H) (Sum.elim ℓ₁ ℓ₂) ↔ Falsified f G ℓ₁ ∧ Falsified f H ℓ₂ := by
  constructor
  · rintro ⟨K, hK, hf⟩
    rw [isClause_gUnion_iff] at hK
    exact ⟨⟨_, hK.1, fun v hv => hf _ hv⟩, ⟨_, hK.2, fun v hv => hf _ hv⟩⟩
  · rintro ⟨⟨K₁, hK₁, hf₁⟩, ⟨K₂, hK₂, hf₂⟩⟩
    refine ⟨{z | Sum.elim (· ∈ K₁) (· ∈ K₂) z}, isClause_gUnion_iff.mpr ⟨hK₁, hK₂⟩, ?_⟩
    rintro (a | a) ha
    · exact hf₁ a ha
    · exact hf₂ a ha

lemma falsified_gJoin [Nonempty V] [Nonempty W] {f : ι → Bool} {G : SimpleGraph V}
    {H : SimpleGraph W} {ℓ₁ : V → Atom ι} {ℓ₂ : W → Atom ι} :
    Falsified f (gJoin G H) (Sum.elim ℓ₁ ℓ₂) ↔ Falsified f G ℓ₁ ∨ Falsified f H ℓ₂ := by
  constructor
  · rintro ⟨K, hK, hf⟩
    obtain ⟨z, hz⟩ := hK.nonempty
    rcases z with a | a
    · left
      have hnoR : ∀ c, Sum.inr c ∉ K := fun c hc => hK.1 hz hc trivial
      refine ⟨Sum.inl ⁻¹' K, ⟨fun x hx y hy => hK.1 hx hy, fun t ht hKt => ?_⟩,
        fun v hv => hf _ hv⟩
      let K' : Set (V ⊕ W) := {z | Sum.elim (· ∈ t) (fun _ => False) z}
      have hK' : IsStable (gJoin G H) K' := by
        rintro (x | x) hx (y | y) hy
        · exact ht hx hy
        · exact hy.elim
        · exact hx.elim
        · exact hx.elim
      have hsub : K ⊆ K' := by
        rintro (x | x) hx
        · exact hKt hx
        · exact hnoR x hx
      intro x hx
      exact hK.2 hK' hsub (show Sum.inl x ∈ K' from hx)
    · right
      have hnoL : ∀ c, Sum.inl c ∉ K := fun c hc => hK.1 hz hc trivial
      refine ⟨Sum.inr ⁻¹' K, ⟨fun x hx y hy => hK.1 hx hy, fun t ht hKt => ?_⟩,
        fun v hv => hf _ hv⟩
      let K' : Set (V ⊕ W) := {z | Sum.elim (fun _ => False) (· ∈ t) z}
      have hK' : IsStable (gJoin G H) K' := by
        rintro (x | x) hx (y | y) hy
        · exact hx.elim
        · exact hx.elim
        · exact hy.elim
        · exact ht hx hy
      have hsub : K ⊆ K' := by
        rintro (x | x) hx
        · exact hnoL x hx
        · exact hKt hx
      intro x hx
      exact hK.2 hK' hsub (show Sum.inr x ∈ K' from hx)
  · rintro (⟨K₁, hK₁, hf₁⟩ | ⟨K₂, hK₂, hf₂⟩)
    · obtain ⟨a, ha⟩ := hK₁.nonempty
      refine ⟨{z | Sum.elim (· ∈ K₁) (fun _ => False) z}, ⟨?_, fun t ht hKt => ?_⟩, ?_⟩
      · rintro (x | x) hx (y | y) hy
        · exact hK₁.1 hx hy
        · exact hy.elim
        · exact hx.elim
        · exact hx.elim
      · rintro (x | x) hx
        · exact hK₁.2 (t := Sum.inl ⁻¹' t) (fun p hp q hq => ht hp hq) (fun p hp => hKt hp) hx
        · exact (ht (hKt (show Sum.inl a ∈ _ from ha)) hx trivial).elim
      · rintro (x | x) hx
        · exact hf₁ x hx
        · exact hx.elim
    · obtain ⟨a, ha⟩ := hK₂.nonempty
      refine ⟨{z | Sum.elim (fun _ => False) (· ∈ K₂) z}, ⟨?_, fun t ht hKt => ?_⟩, ?_⟩
      · rintro (x | x) hx (y | y) hy
        · exact hx.elim
        · exact hx.elim
        · exact hy.elim
        · exact hK₂.1 hx hy
      · rintro (x | x) hx
        · exact (ht (hKt (show Sum.inr a ∈ _ from ha)) hx trivial).elim
        · exact hK₂.2 (t := Sum.inr ⁻¹' t) (fun p hp q hq => ht hp hq) (fun p hp => hKt hp) hx
      · rintro (x | x) hx
        · exact hx.elim
        · exact hf₂ x hx

lemma dual_comp_dual : (Atom.dual ∘ Atom.dual : Atom ι → Atom ι) = id := by
  funext a
  simp

/-- The key semantic fact behind Lemma 4.1: `φ` is false under `f` iff some clause of `G(φ)` is
falsified by `f`, and dually for `¬φ`. -/
theorem Formula.eval_iff_falsified (φ : Formula ι) (f : ι → Bool) :
    (φ.eval f = false ↔ Falsified f φ.toGraph.G φ.toGraph.label) ∧
    (φ.eval f = true ↔ Falsified f φ.toGraph.Gᶜ (Atom.dual ∘ φ.toGraph.label)) := by
  induction φ with
  | var p =>
    show (f p = false ↔ Falsified f (⊥ : SimpleGraph Unit) (fun _ => Atom.pos p)) ∧
      (f p = true ↔ Falsified f (⊥ : SimpleGraph Unit)ᶜ (Atom.dual ∘ fun _ => Atom.pos p))
    rw [falsified_unit, falsified_unit]
    simp
  | tt =>
    show (true = false ↔ Falsified f (⊥ : SimpleGraph Unit) (fun _ => Atom.one)) ∧
      (true = true ↔ Falsified f (⊥ : SimpleGraph Unit)ᶜ (Atom.dual ∘ fun _ => Atom.one))
    rw [falsified_unit, falsified_unit]
    simp
  | ff =>
    show (false = false ↔ Falsified f (⊥ : SimpleGraph Unit) (fun _ => Atom.zero)) ∧
      (false = true ↔ Falsified f (⊥ : SimpleGraph Unit)ᶜ (Atom.dual ∘ fun _ => Atom.zero))
    rw [falsified_unit, falsified_unit]
    simp
  | not φ ih =>
    show ((!φ.eval f) = false ↔ Falsified f φ.toGraph.Gᶜ (Atom.dual ∘ φ.toGraph.label)) ∧
      ((!φ.eval f) = true ↔
        Falsified f φ.toGraph.Gᶜᶜ (Atom.dual ∘ (Atom.dual ∘ φ.toGraph.label)))
    rw [compl_compl, ← Function.comp_assoc, dual_comp_dual, Function.id_comp, ← ih.1, ← ih.2]
    cases φ.eval f <;> simp
  | and φ ψ ih₁ ih₂ =>
    show ((φ.eval f && ψ.eval f) = false ↔
        Falsified f (gJoin φ.toGraph.G ψ.toGraph.G) (Sum.elim φ.toGraph.label ψ.toGraph.label)) ∧
      ((φ.eval f && ψ.eval f) = true ↔
        Falsified f (gJoin φ.toGraph.G ψ.toGraph.G)ᶜ
          (Atom.dual ∘ Sum.elim φ.toGraph.label ψ.toGraph.label))
    rw [compl_gJoin, Sum.comp_elim, falsified_gJoin, falsified_gUnion, ← ih₁.1, ← ih₂.1,
      ← ih₁.2, ← ih₂.2]
    cases φ.eval f <;> cases ψ.eval f <;> simp
  | or φ ψ ih₁ ih₂ =>
    show ((φ.eval f || ψ.eval f) = false ↔
        Falsified f (gUnion φ.toGraph.G ψ.toGraph.G) (Sum.elim φ.toGraph.label ψ.toGraph.label)) ∧
      ((φ.eval f || ψ.eval f) = true ↔
        Falsified f (gUnion φ.toGraph.G ψ.toGraph.G)ᶜ
          (Atom.dual ∘ Sum.elim φ.toGraph.label ψ.toGraph.label))
    rw [compl_gUnion, Sum.comp_elim, falsified_gJoin, falsified_gUnion, ← ih₁.1, ← ih₂.1,
      ← ih₁.2, ← ih₂.2]
    cases φ.eval f <;> cases ψ.eval f <;> simp
  | imp φ ψ ih₁ ih₂ =>
    show ((!φ.eval f || ψ.eval f) = false ↔
        Falsified f (gUnion φ.toGraph.Gᶜ ψ.toGraph.G)
          (Sum.elim (Atom.dual ∘ φ.toGraph.label) ψ.toGraph.label)) ∧
      ((!φ.eval f || ψ.eval f) = true ↔
        Falsified f (gUnion φ.toGraph.Gᶜ ψ.toGraph.G)ᶜ
          (Atom.dual ∘ Sum.elim (Atom.dual ∘ φ.toGraph.label) ψ.toGraph.label))
    rw [compl_gUnion, compl_compl, Sum.comp_elim, ← Function.comp_assoc, dual_comp_dual,
      Function.id_comp, falsified_gJoin, falsified_gUnion, ← ih₁.1, ← ih₂.1, ← ih₁.2, ← ih₂.2]
    cases φ.eval f <;> cases ψ.eval f <;> simp

/-- **Lemma 4.1.** A proposition `φ` is true if and only if its graph `G(φ)` is true. -/
theorem Formula.isTrue_iff_graphTrue (φ : Formula ι) :
    φ.IsTrue ↔ GraphTrue φ.toGraph.G φ.toGraph.label := by
  rw [graphTrue_iff_forall_not_falsified]
  refine forall_congr' fun f => ?_
  rw [← (φ.eval_iff_falsified f).1]
  cases φ.eval f <;> simp

end Lemma41

end PWS
