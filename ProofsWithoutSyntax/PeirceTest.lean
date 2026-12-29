import ProofsWithoutSyntax.Example
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Testing the definitions on the paper's worked example: Peirce's law

The paper works through one example, Peirce's law `φ = ((p ⇒ q) ⇒ p) ⇒ p`. It draws `G(φ)` on
p. 1065 and a combinatorial proof `h : C → G(φ)` on p. 1066, and it comments on the drawings on
pp. 1069 and 1072. This file copies the two drawings into Lean exactly as drawn: vertices are
numbered `0, 1, 2, 3` from left to right, and edges, labels, colours and arrows are read off the
figures. It then checks the definitions of `Basic.lean` and `Propositions.lean` against every
claim the paper makes about the example, and checks that the definitions reject near misses.

Every test is a theorem (or, for Test 2, a definition that only typechecks if the test passes),
so this file compiles only if all tests pass. Most graph conditions are decided by `decide`,
i.e. by exhaustive evaluation in the kernel; no `native_decide` is used.

1. `G(φ)`, as computed by `Formula.toGraph`, is the drawn labelled graph (p. 1065).
2. The drawn arrows `h : C → G(φ)` satisfy every condition of Definition 3.1 (p. 1066).
3. "the image of the colour class ○ ○ under h is p̄ p" (p. 1069).
4. Exhaustive search: of the `4⁴ = 256` maps from the drawn coloured cograph `C` to `G(φ)`,
   exactly two are combinatorial proofs: the drawn `h` and its mirror image.
5. Near misses: each breaks exactly one condition of Definition 3.1, and the definitions reject
   it. (a) skew fibration; (b) axiomatic colour classes; (c) cograph; (d) niceness, which
   cannot fail on its own for Peirce's law, so it is tested on `(p ∧ q) ∨ (¬p ∧ ¬q)` (not
   from the paper); (e) the colouring condition cannot fail on its own: niceness implies it.
6. "the coloured cograph ○ ○—■ ■ is a fusion of ○ ○ and ■ ■, but is not a union or a join of
   coloured graphs" (p. 1072); the drawn `C` is this coloured cograph.
7. The clauses (maximal stable sets) of `G(φ)` are `{p̄, q, p}` and `{p̄, p}`. Both are true, so
   `G(φ)` is true, as Lemma 4.1 requires for the true proposition `φ`.
8. "The reader may find it instructive to consider why p ∧ ¬p has no combinatorial proof"
   (p. 1069): the obvious candidate fails exactly the skew fibration condition.
-/

namespace PWS.PeirceTest

open PWS

/-! ## Tools -/

section Tools

/-- The graph on `Fin n` whose edges are the listed pairs. -/
def ofEdges {n : ℕ} (E : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (E : List (Fin n × Fin n)) : DecidableRel (ofEdges E).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)))

variable {V W : Type*}

/-! Decision procedures, so that `decide` can check the conditions of Definition 3.1 that
involve neither sets of vertices nor labels. -/

section Decide

variable [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel G'.Adj]

instance (v w x y : V) : Decidable (IsP4 G v w x y) :=
  inferInstanceAs (Decidable (G.Adj v w ∧ G.Adj w x ∧ G.Adj x y ∧
    ¬G.Adj v x ∧ ¬G.Adj v y ∧ ¬G.Adj w y))

instance : Decidable (P4Free G) :=
  inferInstanceAs (Decidable (∀ v w x y : V, ¬IsP4 G v w x y))

instance (h : V → W) : Decidable (IsHom G G' h) :=
  inferInstanceAs (Decidable (∀ v w : V, G.Adj v w → G'.Adj (h v) (h w)))

instance (h : V → W) : Decidable (IsSkewFibration G G' h) :=
  inferInstanceAs (Decidable (IsHom G G' h ∧
    ∀ v w, G'.Adj (h v) w → ∃ w', G.Adj v w' ∧ ¬G'.Adj (h w') w))

instance (c : Setoid V) [DecidableRel c.r] : Decidable (IsColouring G c) :=
  inferInstanceAs (Decidable (∀ v w : V, c.r v w → ¬G.Adj v w))

instance (s : Set V) [DecidablePred (· ∈ s)] : Decidable (IsStable G s) :=
  inferInstanceAs (Decidable (∀ v, v ∈ s → ∀ w, w ∈ s → ¬G.Adj v w))

instance [DecidableEq V] (P : V → Prop) [DecidablePred P] : Decidable (∃! x, P x) :=
  inferInstanceAs (Decidable (∃ x, P x ∧ ∀ y, P y → y = x))

end Decide

section DecideAdj

variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

instance : DecidableRel (gUnion G H).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl _, .inr _ => isFalse id
  | .inr _, .inl _ => isFalse id

instance : DecidableRel (gJoin G H).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial

instance {A : Set V} {B : Set W} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    DecidableRel (fusion G H A B).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl a, .inr b => inferInstanceAs (Decidable (a ∈ A ∧ b ∈ B))
  | .inr b, .inl a => inferInstanceAs (Decidable (a ∈ A ∧ b ∈ B))

instance (c : Setoid V) (d : Setoid W) [DecidableRel c.r] [DecidableRel d.r] :
    DecidableRel (sumSetoid c d).r
  | .inl a, .inl b => inferInstanceAs (Decidable (c.r a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (d.r a b))
  | .inl _, .inr _ => isFalse id
  | .inr _, .inl _ => isFalse id

instance (α : Type*) : DecidableRel (trivialSetoid α).r := fun _ _ => isTrue trivial

end DecideAdj

end Tools

/-! ## General lemmas used by the tests -/

section Lemmas

variable {ι : Type*} {U V V' W : Type*}

/-- Skew fibrations can be transported along an isomorphism of the target graph. -/
lemma isSkewFibration_equiv {C : SimpleGraph U} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : V ≃ V') (he : ∀ x y, G.Adj x y ↔ G'.Adj (e x) (e y)) {f : U → V'} :
    IsSkewFibration C G (e.symm ∘ f) ↔ IsSkewFibration C G' f := by
  have he' : ∀ x y, G.Adj (e.symm x) (e.symm y) ↔ G'.Adj x y := fun x y => by
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  have he'' : ∀ x y, G.Adj (e.symm x) y ↔ G'.Adj x (e y) := fun x y => by
    rw [← he', e.symm_apply_apply]
  constructor
  · rintro ⟨hhom, hsk⟩
    refine ⟨fun v w hvw => (he' _ _).mp (hhom hvw), fun v w hvw => ?_⟩
    obtain ⟨w', h1, h2⟩ := hsk v (e.symm w) ((he' _ _).mpr hvw)
    exact ⟨w', h1, fun h => h2 ((he' _ _).mpr h)⟩
  · rintro ⟨hhom, hsk⟩
    refine ⟨fun v w hvw => (he' _ _).mpr (hhom hvw), fun v w hvw => ?_⟩
    obtain ⟨w', h1, h2⟩ := hsk v (e w) ((he'' _ _).mp hvw)
    exact ⟨w', h1, fun h => h2 ((he'' _ _).mp h)⟩

/-- Whether a set of vertices of `C` is axiomatic depends only on the labels of its images. -/
lemma isAxiomatic_congr {ℓ : V → Atom ι} {ℓ' : V' → Atom ι} {h : W → V} {h' : W → V'}
    (H : ∀ w, ℓ (h w) = ℓ' (h' w)) (X : Set W) : IsAxiomatic ℓ h X ↔ IsAxiomatic ℓ' h' X := by
  simp only [IsAxiomatic, H]

lemma isAxiomatic_singleton_iff {ℓ : V → Atom ι} {h : W → V} {u : W} :
    IsAxiomatic ℓ h {u} ↔ ℓ (h u) = .one := by
  constructor
  · rintro (⟨v, hv, h1⟩ | ⟨v, w, hvw, hX, -⟩)
    · rwa [Set.singleton_eq_singleton_iff.mp hv]
    · have hv : v ∈ ({u} : Set W) := by rw [hX]; exact Set.mem_insert v {w}
      have hw : w ∈ ({u} : Set W) := by rw [hX]; exact Set.mem_insert_of_mem v rfl
      exact absurd ((Set.mem_singleton_iff.mp hv).trans (Set.mem_singleton_iff.mp hw).symm) hvw
  · exact fun h1 => Or.inl ⟨u, rfl, h1⟩

lemma isAxiomatic_pair_iff {ℓ : V → Atom ι} {h : W → V} {u v : W} (huv : u ≠ v) :
    IsAxiomatic ℓ h {u, v} ↔ DualLits (ℓ (h u)) (ℓ (h v)) := by
  constructor
  · rintro (⟨w, hw, -⟩ | ⟨a, b, -, hab, hd⟩)
    · have hu : u ∈ ({w} : Set W) := by rw [← hw]; exact Set.mem_insert u {v}
      have hv : v ∈ ({w} : Set W) := by rw [← hw]; exact Set.mem_insert_of_mem u rfl
      exact absurd ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm) huv
    · rcases Set.pair_eq_pair_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hd, hd.symm]
  · exact fun hd => Or.inr ⟨u, v, huv, rfl, hd⟩

lemma mem_colourClass {c : Setoid W} {v w : W} : w ∈ colourClass c v ↔ c.r v w := Iff.rfl

lemma colourClass_eq_pair {c : Setoid W} {v w : W} (hvw : c.r v w)
    (hall : ∀ x, c.r v x → x = v ∨ x = w) : colourClass c v = {v, w} := by
  ext x
  rw [mem_colourClass, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨hall x, ?_⟩
  rintro (rfl | rfl)
  exacts [c.iseqv.refl _, hvw]

/-- A decidable sufficient condition for every colour class to be axiomatic: each class is a
pair `{v, w}` whose image `(h v, h w)` is in a list `D` of pairs labelled by dual literals. -/
lemma axiomatic_of_pairs {ℓ : V → Atom ι} {h : W → V} {c : Setoid W} (D : List (V × V))
    (hD : ∀ x y, (x, y) ∈ D → DualLits (ℓ x) (ℓ y))
    (H : ∀ v, ∃ w, w ≠ v ∧ c.r v w ∧ (∀ x, c.r v x → x = v ∨ x = w) ∧ (h v, h w) ∈ D)
    (v : W) : IsAxiomatic ℓ h (colourClass c v) := by
  obtain ⟨w, hwv, hvw, hall, hmem⟩ := H v
  rw [colourClass_eq_pair hvw hall, isAxiomatic_pair_iff (Ne.symm hwv)]
  exact hD _ _ hmem

lemma ncard_colourClass [Fintype W] (c : Setoid W) [DecidableRel c.r] (v : W) :
    (colourClass c v).ncard = (Finset.univ.filter (c.r v)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [colourClass]

/-- A colouring whose classes have at most two vertices is nice if each class contains a vertex
with no neighbour: such a vertex has no partner in an induced matching. -/
lemma isNice_of_isolated {G : SimpleGraph W} {c : Setoid W}
    (hcard : ∀ v, (colourClass c v).ncard ≤ 2) (hiso : ∀ v, ∃ w, c.r v w ∧ ∀ x, ¬G.Adj w x) :
    IsNice G c := by
  refine ⟨hcard, fun U hU hM => ?_⟩
  obtain ⟨⟨u, hu⟩, hm⟩ := hM
  obtain ⟨w, hw, hiso⟩ := hiso u
  obtain ⟨x, ⟨-, hx⟩, -⟩ := hm w ((hU u hu).2 hw)
  exact hiso x hx

/-- A colouring with only one-vertex classes is nice: no union of two-vertex classes is
non-empty. -/
lemma isNice_of_ncard_le_one {G : SimpleGraph W} {c : Setoid W}
    (h : ∀ v, (colourClass c v).ncard ≤ 1) : IsNice G c := by
  refine ⟨fun v => (h v).trans (Nat.le_succ 1), fun U hU hM => ?_⟩
  obtain ⟨u, hu⟩ := hM.1
  have h2 := (hU u hu).1
  have h1 := h u
  omega

end Lemmas

/-! ## The figures, copied as drawn -/

/-- The two colours of the figure on p. 1066. -/
inductive Colour where
  /-- `○` -/
  | white
  /-- `■` -/
  | grey
  deriving DecidableEq

section Figures

variable {ι : Type*} (p q : ι)

/-- **The lower graph of the figures on pp. 1065–1066**, `G(φ)`, as drawn: vertices `0, 1, 2, 3`
from left to right, edges `0 — 2` and `1 — 2`. -/
abbrev figG : SimpleGraph (Fin 4) := ofEdges [(0, 2), (1, 2)]

/-- Its labels, from left to right: `p̄, q, p̄, p`. -/
def figLabel : Fin 4 → Atom ι := ![.neg p, .pos q, .neg p, .pos p]

/-- **The upper graph `C` of the figure on p. 1066**: vertices `0, 1, 2, 3` from left to right,
and a single edge `0 — 1`. -/
abbrev figC : SimpleGraph (Fin 4) := ofEdges [(0, 1)]

/-- The colours of `C`, from left to right: `○ ■ ○ ■`. -/
def figColour : Fin 4 → Colour := ![.white, .grey, .white, .grey]

/-- The colouring of `C`: vertices are equivalent when they have the same colour. -/
def figColouring : Setoid (Fin 4) where
  r x y := figColour x = figColour y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

instance : DecidableRel figColouring.r :=
  fun x y => inferInstanceAs (Decidable (figColour x = figColour y))

/-- **The arrows of the figure on p. 1066**: `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 3`, `3 ↦ 3`. -/
def figH : Fin 4 → Fin 4 := ![0, 2, 3, 3]

/-- The pairs of vertices of the drawn `G(φ)` labelled by dual literals: `{0, 3}` and `{2, 3}`,
both `{p̄, p}`. -/
abbrev dualPairs : List (Fin 4 × Fin 4) := [(0, 3), (3, 0), (2, 3), (3, 2)]

theorem dualLits_figLabel_of_mem {i j : Fin 4} (h : (i, j) ∈ dualPairs) :
    DualLits (figLabel p q i) (figLabel p q j) := by
  simp only [dualPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨p, Or.inr ⟨rfl, rfl⟩⟩, ⟨p, Or.inl ⟨rfl, rfl⟩⟩, ⟨p, Or.inr ⟨rfl, rfl⟩⟩,
    ⟨p, Or.inl ⟨rfl, rfl⟩⟩]

/-- For distinct variables there are no other dual pairs. -/
theorem dualLits_figLabel (hpq : p ≠ q) (i j : Fin 4) :
    DualLits (figLabel p q i) (figLabel p q j) ↔ (i, j) ∈ dualPairs := by
  fin_cases i <;> fin_cases j <;> simp [figLabel, DualLits, hpq, hpq.symm]

/-- The colour classes of `C`: white `{0, 2}` and grey `{1, 3}`. -/
theorem colourClass_fig (v : Fin 4) :
    colourClass figColouring v = {0, 2} ∨ colourClass figColouring v = {1, 3} := by
  simp only [Set.ext_iff, mem_colourClass, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert v
  decide

theorem figColouring_ncard (v : Fin 4) : (colourClass figColouring v).ncard ≤ 2 := by
  rw [ncard_colourClass]
  revert v
  decide

end Figures

/-! ## Test 1: `G(φ)` is the drawn graph (p. 1065) -/

section Test1

variable {ι : Type*} (p q : ι)

/-- `Formula.toGraph` builds `G(φ)` on the vertex type `PV` (see `Example.lean`): four vertices. -/
example : (peirce p q).toGraph.V = PV := rfl

/-- The vertices of `G(φ)` as `Formula.toGraph` builds them, numbered from left to right as
drawn. -/
def num : PV ≃ Fin 4 where
  toFun
    | .inl (.inl (.inl ())) => 0
    | .inl (.inl (.inr ())) => 1
    | .inl (.inr ()) => 2
    | .inr () => 3
  invFun := ![pa, pb, pc, pd]
  left_inv := by rintro (((⟨⟩ | ⟨⟩) | ⟨⟩) | ⟨⟩) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

-- Deciding over the nested sum type `PV` needs a larger instance-size budget.
set_option synthInstance.maxSize 4096 in
/-- **Test 1a** (p. 1065). `num` is an isomorphism from `G(((p ⇒ q) ⇒ p) ⇒ p)`, as computed by
`Formula.toGraph`, onto the drawn graph. -/
theorem toGraph_peirce_adj (x y : PV) :
    (peirce p q).toGraph.G.Adj x y ↔ figG.Adj (num x) (num y) := by
  rw [peirce_adj]
  revert x y
  decide

/-- **Test 1b** (p. 1065). The isomorphism preserves labels. -/
theorem toGraph_peirce_label (x : PV) : (peirce p q).toGraph.label x = figLabel p q (num x) := by
  rcases x with ((⟨⟩ | ⟨⟩) | ⟨⟩) | ⟨⟩ <;> rfl

end Test1

/-! ## Test 2: the drawn `h : C → G(φ)` is a combinatorial proof (p. 1066) -/

section Test2

variable {ι : Type*} (p q : ι)

theorem figC_isCograph : IsCograph figC := isCograph_iff.mpr ⟨⟨0⟩, by decide⟩

theorem figC_isColouring : IsColouring figC figColouring := by decide

theorem figC_isNice : IsNice figC figColouring :=
  isNice_of_isolated figColouring_ncard (by decide)

theorem figH_isSkewFibration : IsSkewFibration figC figG figH := by decide

theorem figH_axiomatic (v : Fin 4) :
    IsAxiomatic (figLabel p q) figH (colourClass figColouring v) :=
  axiomatic_of_pairs dualPairs (fun _ _ => dualLits_figLabel_of_mem p q) (by decide) v

/-- The labels of `G(φ)` along `num.symm ∘ f` are the drawn labels along `f`. -/
theorem label_num_symm {α : Type*} (f : α → Fin 4) (w : α) :
    (peirce p q).toGraph.label ((num.symm ∘ f) w) = figLabel p q (f w) := by
  rw [Function.comp_apply, toGraph_peirce_label, Equiv.apply_symm_apply]

/-- **Test 2** (p. 1066). The drawn arrows, read through `num`, form a combinatorial proof of
Peirce's law (Definition 3.1). Each field is one condition of the definition, so this
definition typechecks only if the drawn `C`, colouring and `h` satisfy all of them. -/
def figProof : (peirce p q).CombinatorialProof where
  W := Fin 4
  C := figC
  colouring := figColouring
  h := num.symm ∘ figH
  isCograph := figC_isCograph
  isColouring := figC_isColouring
  isNice := figC_isNice
  isSkewFibration :=
    (isSkewFibration_equiv num (toGraph_peirce_adj p q)).mpr figH_isSkewFibration
  axiomatic v := (isAxiomatic_congr (label_num_symm p q figH) _).mpr (figH_axiomatic p q v)

end Test2

/-! ## Test 3: the image of the white colour class (p. 1069) -/

section Test3

variable {ι : Type*} (p q : ι)

/-- **Test 3** (p. 1069): "the image of the colour class ○ ○ under h is p̄ p". -/
theorem image_white_class :
    (figProof p q).h '' colourClass (figProof p q).colouring (0 : Fin 4) = {pa, pd} ∧
      (peirce p q).toGraph.label pa = .neg p ∧ (peirce p q).toGraph.label pd = .pos p := by
  refine ⟨?_, rfl, rfl⟩
  have h0 : colourClass figColouring 0 = {0, 2} := by
    simp only [Set.ext_iff, mem_colourClass, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  show (num.symm ∘ figH) '' colourClass figColouring 0 = {pa, pd}
  rw [h0, Set.image_pair]
  rfl

end Test3

/-! ## Test 4: exactly two maps `C → G(φ)` are combinatorial proofs -/

section Test4

variable {ι : Type*} (p q : ι)

theorem axiomatic_fig_iff {ℓ : Fin 4 → Atom ι} (h : Fin 4 → Fin 4) :
    (∀ v, IsAxiomatic ℓ h (colourClass figColouring v)) ↔
      DualLits (ℓ (h 0)) (ℓ (h 2)) ∧ DualLits (ℓ (h 1)) (ℓ (h 3)) := by
  have h0 : colourClass figColouring 0 = {0, 2} := by
    simp only [Set.ext_iff, mem_colourClass, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have h1 : colourClass figColouring 1 = {1, 3} := by
    simp only [Set.ext_iff, mem_colourClass, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  constructor
  · intro H
    have H0 := H 0
    have H1 := H 1
    rw [h0, isAxiomatic_pair_iff (by decide : (0 : Fin 4) ≠ 2)] at H0
    rw [h1, isAxiomatic_pair_iff (by decide : (1 : Fin 4) ≠ 3)] at H1
    exact ⟨H0, H1⟩
  · rintro ⟨d02, d13⟩ v
    rcases colourClass_fig v with hv | hv
    · rw [hv, isAxiomatic_pair_iff (by decide : (0 : Fin 4) ≠ 2)]
      exact d02
    · rw [hv, isAxiomatic_pair_iff (by decide : (1 : Fin 4) ≠ 3)]
      exact d13

/-- **Test 4**, on the drawings. For distinct variables `p ≠ q`, exactly two of the 256 maps
`h : Fin 4 → Fin 4` from the drawn coloured cograph `C` to the drawn `G(φ)` are combinatorial
proofs. They are the drawn `h = ![0, 2, 3, 3]` and its mirror image `![2, 0, 3, 3]`, which sends
the white end of the edge to the second `p̄` and the grey end to the first. (The other conditions
of Definition 3.1 do not involve `h`; they hold by Test 2.) -/
theorem figC_proofs (hpq : p ≠ q) (h : Fin 4 → Fin 4) :
    (IsSkewFibration figC figG h ∧ ∀ v, IsAxiomatic (figLabel p q) h (colourClass figColouring v))
      ↔ h = ![0, 2, 3, 3] ∨ h = ![2, 0, 3, 3] := by
  rw [axiomatic_fig_iff, dualLits_figLabel p q hpq, dualLits_figLabel p q hpq]
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Fin 4, h = ![a, b, c, d] :=
    ⟨h 0, h 1, h 2, h 3, by funext i; fin_cases i <;> rfl⟩
  revert a b c d
  decide

/-- **Test 4**, on `G(φ)` as computed by `Formula.toGraph`: the same two maps, read through
`num`, are the only combinatorial proofs `C → G(φ)` with the drawn coloured cograph `C`. -/
theorem figC_proofs_peirce (hpq : p ≠ q) (h : Fin 4 → PV) :
    (IsSkewFibration figC (peirce p q).toGraph.G h ∧
        ∀ v, IsAxiomatic (peirce p q).toGraph.label h (colourClass figColouring v)) ↔
      num ∘ h = ![0, 2, 3, 3] ∨ num ∘ h = ![2, 0, 3, 3] := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 4 → Fin 4, h = num.symm ∘ f :=
    ⟨num ∘ h, by funext w; simp⟩
  have hf : num ∘ (num.symm ∘ f) = f := by
    funext w
    simp
  rw [hf]
  exact (and_congr (isSkewFibration_equiv num (toGraph_peirce_adj p q))
    (forall_congr' fun v => isAxiomatic_congr (label_num_symm p q f) _)).trans
    (figC_proofs p q hpq f)

end Test4

/-! ## Test 5: near misses -/

section Test5

variable {ι : Type*} (p q : ι)

/-- **Test 5a** (skew fibration). Delete the edge of `C`. The result is still a nicely coloured
cograph with axiomatic colour classes, and `h` is still a homomorphism, but `h` is no longer a
skew fibration: the edge `h(0) — 2` (`p̄ — p̄`) of `G(φ)` has no skew lifting at `0`. -/
theorem nearMiss_noEdge :
    IsCograph (⊥ : SimpleGraph (Fin 4)) ∧ IsColouring ⊥ figColouring ∧ IsNice ⊥ figColouring ∧
      (∀ v, IsAxiomatic (peirce p q).toGraph.label (num.symm ∘ figH)
        (colourClass figColouring v)) ∧
      IsHom ⊥ (peirce p q).toGraph.G (num.symm ∘ figH) ∧
      ¬IsSkewFibration ⊥ (peirce p q).toGraph.G (num.symm ∘ figH) := by
  refine ⟨isCograph_iff.mpr ⟨⟨0⟩, p4Free_bot⟩, by decide, isNice_bot figColouring_ncard,
    (figProof p q).axiomatic, fun _ _ h => ((SimpleGraph.bot_adj _ _).mp h).elim,
    fun h => absurd ((isSkewFibration_equiv num (toGraph_peirce_adj p q)).mp h) (by decide)⟩

/-- The discrete colouring: every vertex is its own colour class. -/
def discrete : Setoid (Fin 4) where
  r x y := x = y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

instance : DecidableRel discrete.r := fun x y => inferInstanceAs (Decidable (x = y))

/-- **Test 5b** (axiomatic colour classes). Give every vertex of `C` its own colour. `C` is still
a nicely coloured cograph and `h` is still a skew fibration, but the colour class `{0}` is not
axiomatic: its image is labelled `p̄`, not `1`. -/
theorem nearMiss_discrete :
    IsCograph figC ∧ IsColouring figC discrete ∧ IsNice figC discrete ∧
      IsSkewFibration figC (peirce p q).toGraph.G (num.symm ∘ figH) ∧
      ¬IsAxiomatic (peirce p q).toGraph.label (num.symm ∘ figH) (colourClass discrete 0) := by
  have hcl : ∀ v, colourClass discrete v = {v} := fun v => by
    ext x
    exact eq_comm
  refine ⟨figC_isCograph, by decide,
    isNice_of_ncard_le_one fun v => by rw [hcl, Set.ncard_singleton],
    (figProof p q).isSkewFibration, ?_⟩
  rw [hcl, isAxiomatic_singleton_iff]
  show ¬(Atom.neg p = .one)
  exact nofun

/-- `C'`: the path `0 — 1 — 2 — 3` and the isolated vertices `4, 5, 6, 7`. -/
abbrev pathC : SimpleGraph (Fin 8) := ofEdges [(0, 1), (1, 2), (2, 3)]

/-- The colour classes of `C'`: `{0, 4}`, `{1, 5}`, `{2, 6}` and `{3, 7}`. -/
def pathColouring : Setoid (Fin 8) where
  r x y := x.val % 4 = y.val % 4
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

instance : DecidableRel pathColouring.r :=
  fun x y => inferInstanceAs (Decidable (x.val % 4 = y.val % 4))

/-- The path alternates between the two `p̄`s; the isolated vertices go to `p`. -/
def pathH : Fin 8 → Fin 4 := ![0, 2, 0, 2, 3, 3, 3, 3]

/-- **Test 5c** (cograph). Replace the edge of `C` by the path `0 — 1 — 2 — 3`, mapped
alternately to the two `p̄`s, and pair each path vertex with an isolated vertex mapped to `p`.
Everything in Definition 3.1 holds except that `C'` is not a cograph: `0 — 1 — 2 — 3` is an
induced `P₄`. -/
theorem nearMiss_path :
    ¬IsCograph pathC ∧ IsColouring pathC pathColouring ∧ IsNice pathC pathColouring ∧
      IsSkewFibration pathC (peirce p q).toGraph.G (num.symm ∘ pathH) ∧
      ∀ v, IsAxiomatic (peirce p q).toGraph.label (num.symm ∘ pathH)
        (colourClass pathColouring v) := by
  refine ⟨fun h => h.2 0 1 2 3 (by decide) (by decide), by decide,
    isNice_of_isolated (fun v => by rw [ncard_colourClass]; revert v; decide) (by decide),
    ?_, fun v => ?_⟩
  · exact (isSkewFibration_equiv num (toGraph_peirce_adj p q)).mpr (by decide)
  · exact (isAxiomatic_congr (label_num_symm p q pathH) _).mpr
      (axiomatic_of_pairs dualPairs (fun _ _ => dualLits_figLabel_of_mem p q) (by decide) v)

/-- The vertex type of `G((p ∧ q) ∨ (¬p ∧ ¬q))`. -/
abbrev XV := (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)

/-- `ψ = (p ∧ q) ∨ (¬p ∧ ¬q)`. -/
def xnor : Formula ι := .or (.and (.var p) (.var q)) (.and (.not (.var p)) (.not (.var q)))

/-- `G(ψ)`: the two disjoint edges `p — q` and `p̄ — q̄`. -/
abbrev xnorG : SimpleGraph XV :=
  gUnion (gJoin ⊥ ⊥) (gJoin (⊥ : SimpleGraph Unit)ᶜ (⊥ : SimpleGraph Unit)ᶜ)

/-- The labels of `G(ψ)`: `p, q` on the left edge and `p̄, q̄` on the right edge. -/
def xnorLabel : XV → Atom ι :=
  Sum.elim (Sum.elim (fun _ => .pos p) (fun _ => .pos q))
    (Sum.elim (fun _ => .neg p) (fun _ => .neg q))

/-- Colour classes `{p, p̄}` and `{q, q̄}`: a vertex is coloured by its variable. -/
def xnorColouring : Setoid XV where
  r x y := Sum.elim Sum.isLeft Sum.isLeft x = Sum.elim Sum.isLeft Sum.isLeft y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

instance : DecidableRel xnorColouring.r := fun x y =>
  inferInstanceAs (Decidable (Sum.elim Sum.isLeft Sum.isLeft x = Sum.elim Sum.isLeft Sum.isLeft y))

set_option synthInstance.maxSize 4096 in
/-- **Test 5d** (niceness; this example is not in the paper). On Peirce's law niceness cannot
fail on its own: every colour class of a candidate proof contains a vertex mapped to the
isolated `p`, which has no neighbour. So the test uses the false proposition
`ψ = (p ∧ q) ∨ (¬p ∧ ¬q)`. `G(ψ)` is the two disjoint edges `p — q` and `p̄ — q̄`. Take `C = G(ψ)`,
`h = id`, and colour classes `{p, p̄}` and `{q, q̄}`. Everything in Definition 3.1 holds except
niceness, because the union of the two classes induces the matching `{p — q, p̄ — q̄}`. Without
the niceness condition, the false `ψ` would have a combinatorial proof. -/
theorem nearMiss_xnor (hpq : p ≠ q) :
    ¬(xnor p q).IsTrue ∧ IsEmpty (xnor p q).CombinatorialProof ∧
      (xnor p q).toGraph = ⟨XV, xnorG, xnorLabel p q⟩ ∧
      IsCograph xnorG ∧ IsColouring xnorG xnorColouring ∧ IsSkewFibration xnorG xnorG id ∧
      (∀ v, IsAxiomatic (xnorLabel p q) id (colourClass xnorColouring v)) ∧
      ¬IsNice xnorG xnorColouring := by
  have hfalse : ¬(xnor p q).IsTrue := by
    intro h
    classical
    have := h fun r => decide (r = p)
    simp [xnor, Formula.eval, hpq.symm] at this
  refine ⟨hfalse,
    not_nonempty_iff.mp fun hne => hfalse ((soundness_and_completeness _).mpr hne), rfl,
    isCograph_iff.mpr ⟨⟨.inl (.inl ())⟩, by decide⟩, by decide, by decide, fun v => ?_, ?_⟩
  · refine axiomatic_of_pairs [(.inl (.inl ()), .inr (.inl ())), (.inr (.inl ()), .inl (.inl ())),
      (.inl (.inr ()), .inr (.inr ())), (.inr (.inr ()), .inl (.inr ()))] ?_ (by decide) v
    intro x y hxy
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨p, Or.inl ⟨rfl, rfl⟩⟩, ⟨p, Or.inr ⟨rfl, rfl⟩⟩, ⟨q, Or.inl ⟨rfl, rfl⟩⟩,
      ⟨q, Or.inr ⟨rfl, rfl⟩⟩]
  · rintro ⟨-, hnice⟩
    refine hnice Set.univ (fun u _ => ⟨?_, Set.subset_univ _⟩) ⟨Set.univ_nonempty, ?_⟩
    · rw [ncard_colourClass]
      revert u
      decide
    · decide

/-- **Test 5e** (the colouring condition). No near miss can break only the colouring condition,
because on a finite graph it follows from niceness. If `v ∼ w` were adjacent, their colour class
would be `{v, w}` (it has at most two vertices), and `{v, w}` would induce a matching. -/
theorem isColouring_of_isNice {W : Type*} [Finite W] {C : SimpleGraph W} {c : Setoid W}
    (h : IsNice C c) : IsColouring C c := by
  intro v w hvw hadj
  have hne : v ≠ w := hadj.ne
  have hcl : colourClass c v = {v, w} := by
    have hsub : ({v, w} : Set W) ⊆ colourClass c v := by
      rintro x (rfl | rfl)
      exacts [c.iseqv.refl _, hvw]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne]; exact h.1 v)).symm
  have hclw : colourClass c w = {v, w} := by
    rw [← hcl]
    ext x
    exact ⟨fun hx => c.iseqv.trans hvw hx, fun hx => c.iseqv.trans (c.iseqv.symm hvw) hx⟩
  refine h.2 {v, w} ?_ ⟨⟨v, Set.mem_insert v {w}⟩, ?_⟩
  · rintro u (rfl | rfl)
    · rw [hcl]
      exact ⟨Set.ncard_pair hne, subset_rfl⟩
    · rw [hclw]
      exact ⟨Set.ncard_pair hne, subset_rfl⟩
  · rintro u (rfl | rfl)
    · refine ⟨w, ⟨Set.mem_insert_of_mem _ rfl, hadj⟩, ?_⟩
      rintro y ⟨rfl | rfl, hy⟩
      · exact absurd hy C.irrefl
      · rfl
    · refine ⟨v, ⟨Set.mem_insert _ _, hadj.symm⟩, ?_⟩
      rintro y ⟨rfl | rfl, hy⟩
      · rfl
      · exact absurd hy C.irrefl

end Test5

/-! ## Test 6: `C` is a fusion, but not a union or join, of coloured graphs (p. 1072) -/

section Test6

/-- **The coloured cograph `○ ○—■ ■` of p. 1072**: the fusion of `○ ○` (two vertices, no edge,
one colour class) and `■ ■` that joins the second `○` to the first `■`. -/
abbrev fusedC : SimpleGraph (Fin 2 ⊕ Fin 2) := fusion ⊥ ⊥ {1} {0}

/-- Its colouring, inherited from `○ ○` and `■ ■`. -/
abbrev fusedColouring : Setoid (Fin 2 ⊕ Fin 2) := sumSetoid (trivialSetoid _) (trivialSetoid _)

/-- Matches the drawn `C` (p. 1066) with `○ ○—■ ■` (p. 1072). -/
def toFused : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![.inl 1, .inr 0, .inl 0, .inr 1]
  invFun := Sum.elim ![2, 0] ![1, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl

/-- **Test 6a** (p. 1072): "the coloured cograph ○ ○—■ ■ is a fusion of ○ ○ and ■ ■". The drawn
`C` is that fusion as a coloured graph: `toFused` preserves edges and colours. -/
theorem figC_eq_fusion :
    (∀ x y, figC.Adj x y ↔ fusedC.Adj (toFused x) (toFused y)) ∧
      ∀ x y, figColouring.r x y ↔ fusedColouring.r (toFused x) (toFused y) := by
  decide

/-- **Test 6b.** `○ ○` is a nice cograph and `{1}`, `{0}` are portions, so Lemma 5.6
(`fusion_nice_cograph`) applies. The fusion is a nice cograph, which agrees with the direct
check of `C` in Test 2. -/
theorem fusedC_nice_cograph :
    IsCograph fusedC ∧ IsColouring fusedC fusedColouring ∧ IsNice fusedC fusedColouring := by
  have hcog : IsCograph (⊥ : SimpleGraph (Fin 2)) := isCograph_iff.mpr ⟨⟨0⟩, p4Free_bot⟩
  have hnice : IsNice (⊥ : SimpleGraph (Fin 2)) (trivialSetoid _) :=
    isNice_bot fun _ => by rw [colourClass_trivialSetoid, Set.ncard_univ]; simp
  have hport : ∀ A : Set (Fin 2), IsPortion ⊥ A :=
    fun _ _ _ _ h => ((SimpleGraph.bot_adj _ _).mp h).elim
  exact fusion_nice_cograph hcog hcog (by decide) (by decide) hnice hnice (hport _) (hport _)

/-- **Test 6c** (p. 1072): "... but is not a union or a join of coloured graphs". Writing a
coloured graph as a union or a join of two coloured graphs splits its vertices into two
non-empty parts `S` and `Sᶜ`, each a union of colour classes. For every such split of `C`, some
edge and some non-edge cross between the parts. -/
theorem figC_not_union_not_join (S : Set (Fin 4))
    (hS : ∀ x y, figColouring.r x y → (x ∈ S ↔ y ∈ S)) (hne : S.Nonempty) (hne' : Sᶜ.Nonempty) :
    (∃ x ∈ S, ∃ y ∉ S, figC.Adj x y) ∧ ∃ x ∈ S, ∃ y ∉ S, ¬figC.Adj x y := by
  obtain ⟨b, rfl⟩ : ∃ b : Fin 4 → Bool, S = {x | b x = true} := by
    classical
    exact ⟨fun x => decide (x ∈ S), by ext; simp⟩
  simp only [Set.Nonempty, Set.mem_compl_iff, Set.mem_ofPred_eq] at hS hne hne' ⊢
  revert b
  decide

end Test6

/-! ## Test 7: the clauses of `G(φ)`, and truth -/

section Test7

variable {ι : Type*} (p q : ι)

/-- **Test 7a.** The clauses (maximal stable sets) of the drawn `G(φ)` are exactly `{0, 1, 3}`,
labelled `p̄, q, p`, and `{2, 3}`, labelled `p̄, p`. All 16 subsets are checked. -/
theorem figG_isClause_iff (K : Set (Fin 4)) : IsClause figG K ↔ K = {0, 1, 3} ∨ K = {2, 3} := by
  obtain ⟨b, rfl⟩ : ∃ b : Fin 4 → Bool, K = {x | b x = true} := by
    classical
    exact ⟨fun x => decide (x ∈ K), by ext; simp⟩
  rw [isClause_iff]
  simp only [Set.ext_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert b
  decide

/-- **Test 7b.** Both clauses contain `p̄` and `p`, so they are true, and so the drawn `G(φ)` is
true. This agrees with Lemma 4.1 (`Formula.isTrue_iff_graphTrue`), since Peirce's law is true
(`peirce_isTrue`). -/
theorem figG_graphTrue : GraphTrue figG (figLabel p q) := by
  intro K hK
  rcases (figG_isClause_iff K).mp hK with rfl | rfl
  · exact Or.inr ⟨0, by simp, 3, by simp, ⟨p, Or.inr ⟨rfl, rfl⟩⟩⟩
  · exact Or.inr ⟨2, by simp, 3, by simp, ⟨p, Or.inr ⟨rfl, rfl⟩⟩⟩

end Test7

/-! ## Test 8: why `p ∧ ¬p` has no combinatorial proof (p. 1069) -/

section Test8

variable {ι : Type*} (p : ι)

/-- The obvious candidate proof of `p ∧ ¬p`. `C` is two vertices with no edge, forming one colour
class, and `h` maps them onto the edge `p — p̄` of `G(p ∧ ¬p)`. -/
def contraH : Bool → (Formula.and (.var p) (.not (.var p))).toGraph.V
  | true => Sum.inl ()
  | false => Sum.inr ()

/-- **Test 8** (p. 1069): "The reader may find it instructive to consider why p ∧ ¬p has no
combinatorial proof". The candidate satisfies every condition except skewness: `h(true) — h(false)`
is an edge of `G(p ∧ ¬p)`, but `true` has no neighbour in `C`, so the edge has no skew lifting.
Indeed `p ∧ ¬p` has no combinatorial proof at all (`and_not_isEmpty_combinatorialProof`). -/
theorem nearMiss_contradiction :
    IsCograph (⊥ : SimpleGraph Bool) ∧ IsColouring ⊥ (trivialSetoid Bool) ∧
      IsNice ⊥ (trivialSetoid Bool) ∧
      (∀ v, IsAxiomatic (Formula.and (.var p) (.not (.var p))).toGraph.label (contraH p)
        (colourClass (trivialSetoid Bool) v)) ∧
      IsHom ⊥ (Formula.and (.var p) (.not (.var p))).toGraph.G (contraH p) ∧
      ¬IsSkewFibration ⊥ (Formula.and (.var p) (.not (.var p))).toGraph.G (contraH p) ∧
      IsEmpty (Formula.and (.var p) (.not (.var p))).CombinatorialProof := by
  refine ⟨isCograph_iff.mpr ⟨⟨true⟩, p4Free_bot⟩, by decide,
    isNice_bot fun _ => by rw [colourClass_trivialSetoid, Set.ncard_univ]; simp, fun v => ?_,
    fun _ _ h => ((SimpleGraph.bot_adj _ _).mp h).elim, fun ⟨_, hsk⟩ => ?_,
    and_not_isEmpty_combinatorialProof p⟩
  · have huniv : (Set.univ : Set Bool) = {true, false} := by
      ext b
      cases b <;> simp
    rw [colourClass_trivialSetoid, huniv, isAxiomatic_pair_iff (by decide : true ≠ false)]
    exact ⟨p, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨w, hw, -⟩ := hsk true (Sum.inr () : Unit ⊕ Unit) trivial
    exact (SimpleGraph.bot_adj _ _).mp hw

end Test8

end PWS.PeirceTest
