import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Relation

/-!
# Proofs without syntax — basic notions

This file formalizes the notation and terminology of §§2–4 of

  D. J. D. Hughes, *Proofs without syntax*, Annals of Mathematics **164** (2006), 1065–1076.

Graphs are Mathlib `SimpleGraph`s; finiteness of the vertex set is imposed by the
theorems (`[Finite V]`) or, for combinatorial proofs, by a `Fintype` field.
Vertex sets of subgraphs are `Set`s.
-/

namespace PWS

universe u v w

/-! ## Graphs (§2) -/

section Graphs

variable {V : Type u} {W : Type v}

/-- The *union* `G ∨ H` of graphs on disjoint vertex sets, realised on `V ⊕ W`:
the edges of `G` and of `H`, and no edge between the two sides. -/
def gUnion (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | _, _ => False
  symm := ⟨by
    rintro (a | a) (b | b) h
    exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by
    rintro (a | a) h
    exacts [G.irrefl h, H.irrefl h]⟩

/-- The *join* `G ∧ H` of graphs on disjoint vertex sets, realised on `V ⊕ W`:
the edges of `G` and of `H`, and every edge between the two sides. -/
def gJoin (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | _, _ => True
  symm := ⟨by
    rintro (a | a) (b | b) h
    exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by
    rintro (a | a) h
    exacts [G.irrefl h, H.irrefl h]⟩

section simpLemmas

variable {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}

@[simp] lemma gUnion_inl_inl : (gUnion G H).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl
@[simp] lemma gUnion_inr_inr : (gUnion G H).Adj (.inr c) (.inr d) ↔ H.Adj c d := Iff.rfl
@[simp] lemma gUnion_inl_inr : (gUnion G H).Adj (.inl a) (.inr c) ↔ False := Iff.rfl
@[simp] lemma gUnion_inr_inl : (gUnion G H).Adj (.inr c) (.inl a) ↔ False := Iff.rfl
@[simp] lemma gJoin_inl_inl : (gJoin G H).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl
@[simp] lemma gJoin_inr_inr : (gJoin G H).Adj (.inr c) (.inr d) ↔ H.Adj c d := Iff.rfl
@[simp] lemma gJoin_inl_inr : (gJoin G H).Adj (.inl a) (.inr c) ↔ True := Iff.rfl
@[simp] lemma gJoin_inr_inl : (gJoin G H).Adj (.inr c) (.inl a) ↔ True := Iff.rfl

end simpLemmas

/-- de Morgan for graphs: the complement of a union is the join of the complements. -/
lemma compl_gUnion (G : SimpleGraph V) (H : SimpleGraph W) : (gUnion G H)ᶜ = gJoin Gᶜ Hᶜ := by
  ext (a | a) (b | b) <;> simp [SimpleGraph.compl_adj]

/-- de Morgan for graphs: the complement of a join is the union of the complements. -/
lemma compl_gJoin (G : SimpleGraph V) (H : SimpleGraph W) : (gJoin G H)ᶜ = gUnion Gᶜ Hᶜ := by
  ext (a | a) (b | b) <;> simp [SimpleGraph.compl_adj]

/-! ### Cographs (§2) -/

/-- `v w x y` is an induced path on four vertices: the restriction of the edge set to
`{v, w, x, y}` is exactly `{vw, wx, xy}`. -/
def IsP4 (G : SimpleGraph V) (v w x y : V) : Prop :=
  G.Adj v w ∧ G.Adj w x ∧ G.Adj x y ∧ ¬G.Adj v x ∧ ¬G.Adj v y ∧ ¬G.Adj w y

/-- A graph is a *cograph* if its vertex set is non-empty and for any distinct
`v, w, x, y` the restriction of the edge set to `{v, w, x, y}` is not `{vw, wx, xy}`. -/
def IsCograph (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ v w x y : V, [v, w, x, y].Nodup → ¬IsP4 G v w x y

/-- No induced path on four vertices. -/
def P4Free (G : SimpleGraph V) : Prop :=
  ∀ v w x y : V, ¬IsP4 G v w x y

lemma IsP4.ne {G : SimpleGraph V} {v w x y : V} (h : IsP4 G v w x y) :
    v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ w ≠ x ∧ w ≠ y ∧ x ≠ y := by
  obtain ⟨hvw, hwx, hxy, hvx, hvy, hwy⟩ := h
  refine ⟨hvw.ne, ?_, ?_, hwx.ne, ?_, hxy.ne⟩
  · rintro rfl; exact hvy hxy
  · rintro rfl; exact hvx hxy.symm
  · rintro rfl; exact hvy hvw

lemma IsP4.nodup {G : SimpleGraph V} {v w x y : V} (h : IsP4 G v w x y) :
    [v, w, x, y].Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.ne
  simp [h1, h2, h3, h4, h5, h6]

/-- Distinctness in the definition of a cograph is automatic. -/
lemma isCograph_iff {G : SimpleGraph V} : IsCograph G ↔ Nonempty V ∧ P4Free G :=
  ⟨fun ⟨hne, h⟩ => ⟨hne, fun v w x y hp => h v w x y hp.nodup hp⟩,
   fun ⟨hne, h⟩ => ⟨hne, fun v w x y _ => h v w x y⟩⟩

/-! ### Homomorphisms and skew fibrations (§§2, 3) -/

/-- A (graph) *homomorphism* `h : G → G'`: `vw ∈ E` implies `h(v)h(w) ∈ E'`. -/
def IsHom (G : SimpleGraph V) (G' : SimpleGraph W) (h : V → W) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → G'.Adj (h v) (h w)

/-- A homomorphism `h : G → G'` is a *skew fibration* if for all `v ∈ V(G)` and
`h(v)w ∈ E(G')` there exists `vŵ ∈ E(G)` with `h(ŵ)w ∉ E(G')`. -/
def IsSkewFibration (G : SimpleGraph V) (G' : SimpleGraph W) (h : V → W) : Prop :=
  IsHom G G' h ∧ ∀ v w, G'.Adj (h v) w → ∃ w', G.Adj v w' ∧ ¬G'.Adj (h w') w

/-! ### Colourings (§§2, 3) -/

/-- An equivalence relation `c` on the vertices is a *colouring* of `G` if `v ∼ w` only if
`vw ∉ E`. -/
def IsColouring (G : SimpleGraph V) (c : Setoid V) : Prop :=
  ∀ ⦃v w⦄, c.r v w → ¬G.Adj v w

/-- The colour class (equivalence class) of `v`. -/
def colourClass (c : Setoid V) (v : V) : Set V := {w | c.r v w}

/-- A set `U` *induces a matching* if it is non-empty and every `w ∈ U` has a unique
`w' ∈ U` with `ww' ∈ E`. -/
def InducesMatching (G : SimpleGraph V) (U : Set V) : Prop :=
  U.Nonempty ∧ ∀ w ∈ U, ∃! w', w' ∈ U ∧ G.Adj w w'

/-- `U` is a union of two-vertex colour classes. -/
def IsUnionOfTwoVertexClasses (c : Setoid V) (U : Set V) : Prop :=
  ∀ u ∈ U, (colourClass c u).ncard = 2 ∧ colourClass c u ⊆ U

/-- A colouring is *nice* if every colour class has at most two vertices and no union of
two-vertex colour classes induces a matching. -/
def IsNice (G : SimpleGraph V) (c : Setoid V) : Prop :=
  (∀ v, (colourClass c v).ncard ≤ 2) ∧
    ∀ U, IsUnionOfTwoVertexClasses c U → ¬InducesMatching G U

/-! ### Stable sets and clauses (§4) -/

/-- `s` is *stable*: `vw ∉ E` for all `v, w ∈ s`. -/
def IsStable (G : SimpleGraph V) (s : Set V) : Prop :=
  ∀ ⦃v⦄, v ∈ s → ∀ ⦃w⦄, w ∈ s → ¬G.Adj v w

/-- A *clause* is a maximal stable set. -/
def IsClause (G : SimpleGraph V) (K : Set V) : Prop :=
  IsStable G K ∧ ∀ ⦃t⦄, IsStable G t → K ⊆ t → t ⊆ K

/-- A clause of the induced subgraph `G[S]`. -/
def IsClauseIn (G : SimpleGraph V) (S K : Set V) : Prop :=
  K ⊆ S ∧ IsStable G K ∧ ∀ ⦃t⦄, t ⊆ S → IsStable G t → K ⊆ t → t ⊆ K

end Graphs

/-! ## Atoms and labelled graphs (§§2–4) -/

/-- The atoms `𝒜`: literals `p`, `p̄` over a set of variables `ι`, and the constants `1`, `0`. -/
inductive Atom (ι : Type u) where
  /-- the literal `p` -/
  | pos (p : ι)
  /-- the literal `p̄ = ¬p` -/
  | neg (p : ι)
  /-- the constant `1` (true) -/
  | one
  /-- the constant `0` (false) -/
  | zero
  deriving DecidableEq

namespace Atom

variable {ι : Type u}

/-- Duality on atoms: `p ↔ p̄` and `0 ↔ 1`. -/
def dual : Atom ι → Atom ι
  | pos p => neg p
  | neg p => pos p
  | one => zero
  | zero => one

@[simp] lemma dual_dual (a : Atom ι) : a.dual.dual = a := by cases a <;> rfl

@[simp] lemma dual_pos (p : ι) : (pos p).dual = neg p := rfl
@[simp] lemma dual_neg (p : ι) : (neg p).dual = pos p := rfl
@[simp] lemma dual_one : (one : Atom ι).dual = zero := rfl
@[simp] lemma dual_zero : (zero : Atom ι).dual = one := rfl

/-- The value of an atom under a valuation `f : ι → {0, 1}`. -/
def eval (f : ι → Bool) : Atom ι → Bool
  | pos p => f p
  | neg p => !f p
  | one => true
  | zero => false

@[simp] lemma eval_pos (f : ι → Bool) (p : ι) : (pos p).eval f = f p := rfl
@[simp] lemma eval_neg (f : ι → Bool) (p : ι) : (neg p).eval f = !f p := rfl
@[simp] lemma eval_one (f : ι → Bool) : (one : Atom ι).eval f = true := rfl
@[simp] lemma eval_zero (f : ι → Bool) : (zero : Atom ι).eval f = false := rfl

@[simp] lemma eval_dual (f : ι → Bool) (a : Atom ι) : a.dual.eval f = !a.eval f := by
  cases a <;> simp [dual, eval]

end Atom

/-- `a` and `b` are *dual literals*: `{a, b} = {p, p̄}` for some variable `p`. -/
def DualLits {ι : Type u} (a b : Atom ι) : Prop :=
  ∃ p, (a = .pos p ∧ b = .neg p) ∨ (a = .neg p ∧ b = .pos p)

lemma DualLits.symm {ι : Type u} {a b : Atom ι} (h : DualLits a b) : DualLits b a := by
  obtain ⟨p, h | h⟩ := h
  · exact ⟨p, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨p, Or.inl ⟨h.2, h.1⟩⟩

section Labelled

variable {ι : Type w} {V : Type u} {W : Type v}

/-- A clause of an `𝒜`-labelled graph is *true* if it contains a `1`-labelled vertex or two
vertices labelled by dual literals. -/
def ClauseTrue (ℓ : V → Atom ι) (K : Set V) : Prop :=
  (∃ v ∈ K, ℓ v = .one) ∨ ∃ v ∈ K, ∃ w ∈ K, DualLits (ℓ v) (ℓ w)

/-- An `𝒜`-labelled graph `(G, ℓ)` is *true* if its clauses are true. -/
def GraphTrue (G : SimpleGraph V) (ℓ : V → Atom ι) : Prop :=
  ∀ K, IsClause G K → ClauseTrue ℓ K

/-- Truth of the induced labelled subgraph on `S`. -/
def TrueOn (G : SimpleGraph V) (ℓ : V → Atom ι) (S : Set V) : Prop :=
  ∀ K, IsClauseIn G S K → ClauseTrue ℓ K

/-! ## Combinatorial proofs (Definitions 3.1 and 4.1) -/

/-- Given `h : C → P` with `P` labelled by `ℓ`, a set `X` of vertices of `C` is *axiomatic* if
it is a single vertex `v` with `h(v)` labelled `1`, or a pair `{v, w}` with `h(v)` and `h(w)`
labelled by dual literals. -/
def IsAxiomatic (ℓ : V → Atom ι) (h : W → V) (X : Set W) : Prop :=
  (∃ v, X = {v} ∧ ℓ (h v) = .one) ∨
    ∃ v w, v ≠ w ∧ X = {v, w} ∧ DualLits (ℓ (h v)) (ℓ (h w))

/-- **Definition 4.1.** A *combinatorial proof* of the combinatorial proposition (`𝒜`-labelled
cograph) `(P, ℓ)` is a skew fibration `h : C → P` from a nicely coloured cograph `C` whose colour
classes are axiomatic.  (The vertex type of `C` is required to be finite.) -/
structure CombinatorialProof (P : SimpleGraph V) (ℓ : V → Atom ι) where
  /-- vertices of `C` -/
  W : Type
  [instFintype : Fintype W]
  /-- the graph `C` -/
  C : SimpleGraph W
  /-- the colouring of `C` -/
  colouring : Setoid W
  /-- the skew fibration `h : C → P` -/
  h : W → V
  isCograph : IsCograph C
  isColouring : IsColouring C colouring
  isNice : IsNice C colouring
  isSkewFibration : IsSkewFibration C P h
  axiomatic : ∀ v, IsAxiomatic ℓ h (colourClass colouring v)

/-- A skew fibration into the induced subgraph `P[S]` (used to run the inductions of §5). -/
def IsSkewOn (C : SimpleGraph W) (P : SimpleGraph V) (S : Set V) (h : W → V) : Prop :=
  (∀ u, h u ∈ S) ∧ IsHom C P h ∧
    ∀ u, ∀ w ∈ S, P.Adj (h u) w → ∃ u', C.Adj u u' ∧ ¬P.Adj (h u') w

/-- A combinatorial proof of the induced labelled subgraph `P[S]`. -/
structure CombProofOn (P : SimpleGraph V) (ℓ : V → Atom ι) (S : Set V) where
  /-- vertices of `C` -/
  W : Type
  [instFintype : Fintype W]
  /-- the graph `C` -/
  C : SimpleGraph W
  /-- the colouring of `C` -/
  colouring : Setoid W
  /-- the skew fibration `h : C → P[S]` -/
  h : W → V
  isCograph : IsCograph C
  isColouring : IsColouring C colouring
  isNice : IsNice C colouring
  isSkewOn : IsSkewOn C P S h
  axiomatic : ∀ v, IsAxiomatic ℓ h (colourClass colouring v)

attribute [instance] CombinatorialProof.instFintype CombProofOn.instFintype

end Labelled

end PWS
