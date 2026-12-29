import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Disjoint
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Disjoint
import Mathlib.Tactic.Tauto
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.List.Infix
import Mathlib.Data.Fin.VecNotation

/-!
# The converse of Acclavio–Straßburger's Theorem 3.4, for relevant G3p derivations

M. Acclavio and L. Straßburger, *From syntactic proofs to combinatorial proofs* (IJCAR 2018),
show (Theorem 3.4) that G3p derivations related by the rule permutations of their Fig. 5 have the
same combinatorial proof.  This file proves a converse for *relevant* derivations (every rule's
principal formula is used by some axiom above it), and shows why the converse has to be stated
for *independent rotations* rather than for the permutations of Fig. 5.

## The model

`∨`-rules are invisible to combinatorial proofs (they are moved freely by the `∨/∨` and `∧/∨`
permutations of Fig. 5), so a derivation is represented by its `∧`-skeleton: a binary tree whose
nodes are `∧`-rule instances, labelled by the position of the principal conjunction in the root
sequent, and whose leaves are axiom instances, labelled by the positions of the two dual
literals.  A *decision state* records which conjunctions have been decomposed so far and towards
which conjunct; a position is *available* when every conjunction strictly above it has been
decomposed towards it.

The combinatorial proof of a relevant derivation (the paper's linear saturation, Lemma 4.6, which
does not delete or `mix` anything when every principal formula is used) has one `B`-edge per axiom
and, for every `∧`-rule `X`, an `R`-edge between each axiom vertex of the left premise that lies in
the left conjunct of `X` and each axiom vertex of the right premise that lies in the right
conjunct (`REdge`).

An *independent rotation* (`RotTop`, `Rot`) exchanges two adjacent `∧`-rules without copying or
deleting anything: of the three subderivations involved, the one that leaves the scope of a rule
does not use that rule's formula (G3p axioms absorb weakening, so it remains a derivation).

## Main results

* `rotEq_iff_rEdge`, `cpIso_iff_rotEq` — **the converse, corrected**: two relevant derivations of
  the same sequent have isomorphic combinatorial proofs iff (after renaming axiom instances) they
  are equivalent modulo independent rotations.  `rotEq_of_classes_eq` is the core statement.
* `rotation_example` — the converse fails for the permutations of Fig. 5 as stated, even for
  relevant derivations: two derivations differing by one rotation have the same combinatorial
  proof but are not related by Fig. 5.
* `fig5_andAnd_not_cpIso`, `medial_counterexample` — Theorem 3.4 itself fails for the `∧/∧`
  permutation of Fig. 5, which copies a rule: on relevant derivations it never preserves the
  combinatorial proof (the two proofs differ by a medial).
-/

namespace PWS.Converse

open Function

/-- Positions of subformula occurrences in the root sequent: the index of a formula of the
sequent, followed by the child indices chosen on the way down (`0` left, `1` right). -/
abbrev Pos := List ℕ

/-- The conjunct of the conjunction at `X` in which the position `p` lies (`true`: right). -/
def dir (X p : Pos) : Bool := p.getD X.length 0 == 1

/-- Decision states: which conjunctions have been decomposed, and towards which conjunct. -/
abbrev Dec := Pos → Option Bool

/-- `∧`-skeletons of G3p derivations: leaves are axiom instances (named by `ι`), nodes are
`∧`-rule instances labelled by the position of their principal formula. -/
inductive Tree (ι : Type*) where
  | leaf (i : ι)
  | node (X : Pos) (l r : Tree ι)

namespace Tree

variable {ι : Type*}

/-- The axiom instances of a derivation. -/
def leafSet : Tree ι → Set ι
  | leaf i => {i}
  | node _ l r => leafSet l ∪ leafSet r

/-- Axiom instances are named apart. -/
def WF : Tree ι → Prop
  | leaf _ => True
  | node _ l r => WF l ∧ WF r ∧ Disjoint (leafSet l) (leafSet r)

/-- `X` labels some `∧`-rule of the derivation. -/
def HasNode (X : Pos) : Tree ι → Prop
  | leaf _ => False
  | node Z l r => Z = X ∨ HasNode X l ∨ HasNode X r

@[simp] lemma leafSet_leaf (i : ι) : (leaf i : Tree ι).leafSet = {i} := rfl
@[simp] lemma leafSet_node (X : Pos) (l r : Tree ι) :
    (node X l r).leafSet = l.leafSet ∪ r.leafSet := rfl

end Tree

open Tree

section Defs

variable {ι : Type*} (isAnd : Pos → Prop) (lab : ι → Pos × Pos)

/-- `p` is available in `e`: every conjunction strictly above `p` has been decomposed towards
`p`. -/
def Avail (e : Dec) (p : Pos) : Prop :=
  ∀ Y, isAnd Y → Y <+: p → Y ≠ p → e Y = some (dir Y p)

/-- The axiom `i` uses (a literal inside) the formula at `X`. -/
def Uses (i : ι) (X : Pos) : Prop := X <+: (lab i).1 ∨ X <+: (lab i).2

/-- Validity of a skeleton in a decision state: every rule decomposes an available
conjunction, and every axiom links available literals. -/
def Valid : Dec → Tree ι → Prop
  | e, leaf i => ¬isAnd (lab i).1 ∧ ¬isAnd (lab i).2 ∧
      Avail isAnd e (lab i).1 ∧ Avail isAnd e (lab i).2
  | e, node X l r => isAnd X ∧ Avail isAnd e X ∧ e X = none ∧
      Valid (update e X (some false)) l ∧ Valid (update e X (some true)) r

/-- The *users* of the rule `X` at the root of `t`: the axioms of `t` that use `X`. -/
def users (X : Pos) (t : Tree ι) : Set ι := {i | i ∈ t.leafSet ∧ Uses lab i X}

/-- The *class data* of a derivation: one pair (principal formula, users) per `∧`-rule. -/
def classes : Tree ι → Set (Pos × Set ι)
  | leaf _ => ∅
  | node X l r => insert (X, users lab X (node X l r)) (classes l ∪ classes r)

/-- A derivation is *relevant* if every `∧`-rule has a user in each premise. -/
def Relevant : Tree ι → Prop
  | leaf _ => True
  | node X l r => (∃ i ∈ l.leafSet, Uses lab i X) ∧ (∃ i ∈ r.leafSet, Uses lab i X) ∧
      Relevant l ∧ Relevant r

/-- Valid, relevant, with axioms named apart. -/
def Good (e : Dec) (t : Tree ι) : Prop := Valid isAnd lab e t ∧ Relevant lab t ∧ t.WF

/-- The vertex `u` of the combinatorial proof: one of the two literals of the axiom `u.1`. -/
def posOf (u : ι × Bool) : Pos := if u.2 then (lab u.1).2 else (lab u.1).1

/-- `p` lies strictly inside the conjunct `b` of the conjunction at `X`. -/
def InSide (X : Pos) (b : Bool) (p : Pos) : Prop := X <+: p ∧ X ≠ p ∧ dir X p = b

/-- The `R`-edges of the combinatorial proof of a derivation: every `∧`-rule `X` joins the
vertices of its left premise lying in the left conjunct to the vertices of its right premise
lying in the right conjunct (the `∧`-rule of the linear saturation). -/
def REdge : Tree ι → ι × Bool → ι × Bool → Prop
  | leaf _, _, _ => False
  | node X l r, u, v => REdge l u v ∨ REdge r u v ∨
      (u.1 ∈ l.leafSet ∧ v.1 ∈ r.leafSet ∧
        InSide X false (posOf lab u) ∧ InSide X true (posOf lab v)) ∨
      (v.1 ∈ l.leafSet ∧ u.1 ∈ r.leafSet ∧
        InSide X false (posOf lab v) ∧ InSide X true (posOf lab u))

/-- The four *independent rotations*: two adjacent `∧`-rules are exchanged, the lower rule
keeping two of the three subderivations.  No subderivation is copied or deleted. -/
inductive RotTop : Tree ι → Tree ι → Prop
  | ll (X Y : Pos) (Q₁ Q₂ R : Tree ι) :
      RotTop (node Y (node X Q₁ Q₂) R) (node X (node Y Q₁ R) Q₂)
  | lr (X Y : Pos) (Q₁ Q₂ R : Tree ι) :
      RotTop (node Y (node X Q₁ Q₂) R) (node X Q₁ (node Y Q₂ R))
  | rl (X Y : Pos) (L Q₁ Q₂ : Tree ι) :
      RotTop (node Y L (node X Q₁ Q₂)) (node X (node Y L Q₁) Q₂)
  | rr (X Y : Pos) (L Q₁ Q₂ : Tree ι) :
      RotTop (node Y L (node X Q₁ Q₂)) (node X Q₁ (node Y L Q₂))

/-- A rotation anywhere in a derivation, between relevant valid derivations. -/
inductive Rot : Dec → Tree ι → Tree ι → Prop
  | top {e t t'} : RotTop t t' → Good isAnd lab e t → Good isAnd lab e t' → Rot e t t'
  | left {e X l l' r} : Rot (update e X (some false)) l l' →
      Good isAnd lab e (node X l r) → Good isAnd lab e (node X l' r) →
      Rot e (node X l r) (node X l' r)
  | right {e X l r r'} : Rot (update e X (some true)) r r' →
      Good isAnd lab e (node X l r) → Good isAnd lab e (node X l r') →
      Rot e (node X l r) (node X l r')

/-- Equivalence modulo independent rotations. -/
abbrev RotEq (e : Dec) : Tree ι → Tree ι → Prop := Relation.EqvGen (Rot isAnd lab e)

/-- No position mentioned in `t` (axiom literal or principal formula) lies at or below `Y`. -/
def Free (Y : Pos) : Tree ι → Prop
  | leaf i => ¬ Y <+: (lab i).1 ∧ ¬ Y <+: (lab i).2
  | node Z l r => ¬ Y <+: Z ∧ Free Y l ∧ Free Y r

end Defs

section Basic

variable {ι : Type*} {isAnd : Pos → Prop} {lab : ι → Pos × Pos}

lemma avail_update_of_not_prefix {e : Dec} {Y p : Pos} {b : Option Bool} (h : ¬ Y <+: p) :
    Avail isAnd (update e Y b) p ↔ Avail isAnd e p := by
  constructor <;> intro H Z hZ hZp hne
  · have hZY : Z ≠ Y := fun hh => h (hh ▸ hZp)
    have := H Z hZ hZp hne
    rwa [update_of_ne hZY] at this
  · have hZY : Z ≠ Y := fun hh => h (hh ▸ hZp)
    rw [update_of_ne hZY]
    exact H Z hZ hZp hne

/-- Decisions about formulas a derivation never mentions do not affect its validity. -/
lemma valid_update_of_free {Y : Pos} {b : Option Bool} :
    ∀ {e : Dec} {t : Tree ι}, Free lab Y t →
      (Valid isAnd lab (update e Y b) t ↔ Valid isAnd lab e t)
  | e, leaf i, ⟨h1, h2⟩ => by
    simp only [Valid, avail_update_of_not_prefix h1, avail_update_of_not_prefix h2]
  | e, node Z l r, ⟨hZ, hl, hr⟩ => by
    have hZY : Z ≠ Y := fun hh => hZ (hh ▸ List.prefix_refl Z)
    simp only [Valid, avail_update_of_not_prefix hZ, update_of_ne hZY]
    rw [update_comm (β := fun _ : Pos => Option Bool) hZY.symm b (some false) e,
      update_comm (β := fun _ : Pos => Option Bool) hZY.symm b (some true) e,
      valid_update_of_free hl, valid_update_of_free hr]

/-- A rule `X` never decided above or inside `t` cannot be mentioned by a valid `t`. -/
lemma free_of_valid {X : Pos} (hX : isAnd X) :
    ∀ {e : Dec} {t : Tree ι}, Valid isAnd lab e t → e X = none → ¬ t.HasNode X →
      Free lab X t
  | e, leaf i, ⟨n1, n2, a1, a2⟩, he, _ => by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have hne : X ≠ (lab i).1 := fun hh => n1 (hh ▸ hX)
      rw [a1 X hX hp hne] at he
      exact Option.some_ne_none _ he
    · have hne : X ≠ (lab i).2 := fun hh => n2 (hh ▸ hX)
      rw [a2 X hX hp hne] at he
      exact Option.some_ne_none _ he
  | e, node Z l r, ⟨_, aZ, _, vl, vr⟩, he, hn => by
    have hZX : Z ≠ X := fun hh => hn (Or.inl hh)
    refine ⟨fun hp => ?_, free_of_valid hX vl ?_ (fun h => hn (Or.inr (Or.inl h))),
      free_of_valid hX vr ?_ (fun h => hn (Or.inr (Or.inr h)))⟩
    · rw [aZ X hX hp (Ne.symm hZX)] at he
      exact Option.some_ne_none _ he
    · rwa [update_of_ne hZX.symm]
    · rwa [update_of_ne hZX.symm]

/-- Once `X` is decided, no rule of a valid derivation decomposes `X` again. -/
lemma not_hasNode_of_decided {X : Pos} :
    ∀ {e : Dec} {t : Tree ι}, Valid isAnd lab e t → e X ≠ none → ¬ t.HasNode X
  | _, leaf _, _, _ => id
  | e, node Z l r, ⟨_, _, hZ, vl, vr⟩, he => by
    have hZX : Z ≠ X := fun hh => he (hh ▸ hZ)
    rintro (h | h | h)
    · exact hZX h
    · exact not_hasNode_of_decided vl (by rwa [update_of_ne hZX.symm]) h
    · exact not_hasNode_of_decided vr (by rwa [update_of_ne hZX.symm]) h

/-- A relevant derivation none of whose axioms uses `Y` mentions nothing below `Y`. -/
lemma free_of_relevant {Y : Pos} :
    ∀ {t : Tree ι}, Relevant lab t → (∀ i ∈ t.leafSet, ¬ Uses lab i Y) → Free lab Y t
  | leaf i, _, h => by
    have := h i rfl
    exact ⟨fun hp => this (Or.inl hp), fun hp => this (Or.inr hp)⟩
  | node Z l r, ⟨⟨i, hi, hu⟩, _, rl, rr⟩, h => by
    refine ⟨fun hp => h i (Or.inl hi) ?_, free_of_relevant rl fun j hj => h j (Or.inl hj),
      free_of_relevant rr fun j hj => h j (Or.inr hj)⟩
    rcases hu with hu | hu
    · exact Or.inl (hp.trans hu)
    · exact Or.inr (hp.trans hu)

/-- Inside a derivation where `X` has been decided towards `b`, every literal below `X` lies in
the conjunct `b`. -/
lemma dir_of_decided {X : Pos} {b : Bool} (hX : isAnd X) :
    ∀ {e : Dec} {t : Tree ι}, Valid isAnd lab e t → e X = some b →
      ∀ i ∈ t.leafSet, ∀ p, (p = (lab i).1 ∨ p = (lab i).2) → X <+: p → dir X p = b
  | e, leaf i, ⟨n1, n2, a1, a2⟩, he, j, hj, p, hp, hXp => by
    obtain rfl : j = i := hj
    rcases hp with rfl | rfl
    · have hne : X ≠ (lab j).1 := fun hh => n1 (hh ▸ hX)
      have := a1 X hX hXp hne
      rw [he] at this
      exact (Option.some.inj this).symm
    · have hne : X ≠ (lab j).2 := fun hh => n2 (hh ▸ hX)
      have := a2 X hX hXp hne
      rw [he] at this
      exact (Option.some.inj this).symm
  | e, node Z l r, ⟨_, _, hZ, vl, vr⟩, he, j, hj, p, hp, hXp => by
    have hZX : Z ≠ X := fun hh => by rw [hh, he] at hZ; exact Option.some_ne_none _ hZ
    rcases hj with hj | hj
    · exact dir_of_decided hX vl (by rwa [update_of_ne hZX.symm]) j hj p hp hXp
    · exact dir_of_decided hX vr (by rwa [update_of_ne hZX.symm]) j hj p hp hXp

end Basic

section Classes

variable {ι : Type*} {isAnd : Pos → Prop} {lab : ι → Pos × Pos}

lemma mem_classes_node {X : Pos} {l r : Tree ι} {c : Pos × Set ι} :
    c ∈ classes lab (node X l r) ↔
      c = (X, users lab X (node X l r)) ∨ c ∈ classes lab l ∨ c ∈ classes lab r := by
  simp [classes]

@[simp] lemma classes_leaf (i : ι) : classes lab (leaf i) = ∅ := rfl

lemma not_uses_of_free {Y : Pos} : ∀ {t : Tree ι}, Free lab Y t → ∀ i ∈ t.leafSet, ¬ Uses lab i Y
  | leaf _, ⟨h1, h2⟩, j, hj, hu => by
    obtain rfl := hj
    rcases hu with hu | hu
    · exact h1 hu
    · exact h2 hu
  | node _ l r, ⟨_, hl, hr⟩, j, hj, hu => by
    rcases hj with hj | hj
    · exact not_uses_of_free hl j hj hu
    · exact not_uses_of_free hr j hj hu

/-- A derivation that is valid both in a state where `Z` is undecided and in one where `Z` is
decided never uses `Z`. -/
lemma not_uses_of_valid_twice {Z : Pos} (hZ : isAnd Z) {e e' : Dec} {t : Tree ι}
    (h : Valid isAnd lab e t) (he : e Z = none) (h' : Valid isAnd lab e' t) (he' : e' Z ≠ none) :
    ∀ i ∈ t.leafSet, ¬ Uses lab i Z :=
  not_uses_of_free (free_of_valid hZ h he (not_hasNode_of_decided h' he'))

lemma users_subset_of_mem_classes :
    ∀ {t : Tree ι} {c : Pos × Set ι}, c ∈ classes lab t → c.2 ⊆ t.leafSet
  | leaf _, _, h => absurd h (by simp)
  | node X l r, c, h => by
    rcases mem_classes_node.mp h with rfl | h | h
    · exact fun i hi => hi.1
    · exact (users_subset_of_mem_classes h).trans Set.subset_union_left
    · exact (users_subset_of_mem_classes h).trans Set.subset_union_right

lemma hasNode_of_mem_classes :
    ∀ {t : Tree ι} {c : Pos × Set ι}, c ∈ classes lab t → t.HasNode c.1
  | leaf _, _, h => absurd h (by simp)
  | node X l r, c, h => by
    rcases mem_classes_node.mp h with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hasNode_of_mem_classes h))
    · exact Or.inr (Or.inr (hasNode_of_mem_classes h))

lemma users_nonempty_of_mem_classes :
    ∀ {t : Tree ι} {c : Pos × Set ι}, Relevant lab t → c ∈ classes lab t → c.2.Nonempty
  | leaf _, _, _, h => absurd h (by simp)
  | node X l r, c, ⟨⟨i, hi, hu⟩, _, rl, rr⟩, h => by
    rcases mem_classes_node.mp h with rfl | h | h
    · exact ⟨i, Or.inl hi, hu⟩
    · exact users_nonempty_of_mem_classes rl h
    · exact users_nonempty_of_mem_classes rr h

/-- Two rules with the same principal formula and a common user are the same rule. -/
lemma eq_of_mem_classes :
    ∀ {e : Dec} {t : Tree ι} {c₁ c₂ : Pos × Set ι}, Valid isAnd lab e t → t.WF →
      c₁ ∈ classes lab t → c₂ ∈ classes lab t → c₁.1 = c₂.1 → (c₁.2 ∩ c₂.2).Nonempty → c₁ = c₂
  | _, leaf _, _, _, _, _, h, _, _, _ => absurd h (by simp)
  | e, node X l r, c₁, c₂, ⟨_, _, _, vl, vr⟩, ⟨wl, wr, hd⟩, h₁, h₂, hlab, hne => by
    have hXl : ¬ l.HasNode X := not_hasNode_of_decided vl (by simp)
    have hXr : ¬ r.HasNode X := not_hasNode_of_decided vr (by simp)
    obtain ⟨k, hk₁, hk₂⟩ := hne
    rcases mem_classes_node.mp h₁ with rfl | h₁ | h₁ <;>
      rcases mem_classes_node.mp h₂ with rfl | h₂ | h₂
    · rfl
    · have h := hasNode_of_mem_classes h₂
      rw [← hlab] at h
      exact (hXl h).elim
    · have h := hasNode_of_mem_classes h₂
      rw [← hlab] at h
      exact (hXr h).elim
    · have h := hasNode_of_mem_classes h₁
      rw [hlab] at h
      exact (hXl h).elim
    · exact eq_of_mem_classes vl wl h₁ h₂ hlab ⟨k, hk₁, hk₂⟩
    · exact absurd (users_subset_of_mem_classes h₂ hk₂)
        (Set.disjoint_left.mp hd (users_subset_of_mem_classes h₁ hk₁))
    · have h := hasNode_of_mem_classes h₁
      rw [hlab] at h
      exact (hXr h).elim
    · exact absurd (users_subset_of_mem_classes h₁ hk₁)
        (Set.disjoint_left.mp hd (users_subset_of_mem_classes h₂ hk₂))
    · exact eq_of_mem_classes vr wr h₁ h₂ hlab ⟨k, hk₁, hk₂⟩

/-- **Connectivity.** The axioms of a relevant derivation are connected through the users of its
rules: a set of axioms that no rule's users straddle contains all of them or none. -/
lemma leafSet_subset_of_respects {C : Set ι} :
    ∀ {t : Tree ι}, Relevant lab t → (∀ c ∈ classes lab t, c.2 ⊆ C ∨ Disjoint c.2 C) →
      (∃ i ∈ t.leafSet, i ∈ C) → t.leafSet ⊆ C
  | leaf i, _, _, ⟨j, hj, hjC⟩ => by
    obtain rfl := hj
    intro k hk
    obtain rfl := hk
    exact hjC
  | node X l r, ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩, rl, rr⟩, hresp, ⟨j, hj, hjC⟩ => by
    have hl' : ∀ c ∈ classes lab l, c.2 ⊆ C ∨ Disjoint c.2 C :=
      fun c hc => hresp c (mem_classes_node.mpr (Or.inr (Or.inl hc)))
    have hr' : ∀ c ∈ classes lab r, c.2 ⊆ C ∨ Disjoint c.2 C :=
      fun c hc => hresp c (mem_classes_node.mpr (Or.inr (Or.inr hc)))
    have hroot := hresp _ (mem_classes_node.mpr (Or.inl rfl))
    have hau : a ∈ users lab X (node X l r) := ⟨Or.inl ha, hua⟩
    have hbu : b ∈ users lab X (node X l r) := ⟨Or.inr hb, hub⟩
    rcases hj with hj | hj
    · have hL := leafSet_subset_of_respects rl hl' ⟨j, hj, hjC⟩
      have hbC : b ∈ C := by
        rcases hroot with h | h
        · exact h hbu
        · exact absurd (hL ha) (Set.disjoint_left.mp h hau)
      exact Set.union_subset hL (leafSet_subset_of_respects rr hr' ⟨b, hb, hbC⟩)
    · have hR := leafSet_subset_of_respects rr hr' ⟨j, hj, hjC⟩
      have haC : a ∈ C := by
        rcases hroot with h | h
        · exact h hau
        · exact absurd (hR hb) (Set.disjoint_left.mp h hbu)
      exact Set.union_subset (leafSet_subset_of_respects rl hl' ⟨a, ha, haC⟩) hR

end Classes

section Rotations

variable {ι : Type*} {isAnd : Pos → Prop} {lab : ι → Pos × Pos}

lemma ne_of_valid_nested {e : Dec} {X Y : Pos} {b : Bool} {l r : Tree ι}
    (h : Valid isAnd lab (update e Y (some b)) (node X l r)) : X ≠ Y := by
  rintro rfl
  have := h.2.2.1
  simp at this

/-- The users of a rule do not change when axioms not using it are moved elsewhere. -/
lemma users_eq_of_not_uses' {X : Pos} {A B : Set ι} {t t' : Tree ι}
    (ht : t.leafSet = A ∪ B) (ht' : t'.leafSet = A) (h : ∀ i ∈ B, ¬ Uses lab i X) :
    users lab X t = users lab X t' := by
  ext i
  simp only [users, Set.mem_ofPred_eq, ht, ht', Set.mem_union]
  constructor
  · rintro ⟨hi | hi, hu⟩
    · exact ⟨hi, hu⟩
    · exact absurd hu (h i hi)
  · rintro ⟨hi, hu⟩
    exact ⟨Or.inl hi, hu⟩

/-- Independent rotations preserve the axioms and the class data. -/
lemma RotTop.invariants {e : Dec} {t t' : Tree ι} (h : RotTop t t')
    (g : Good isAnd lab e t) (g' : Good isAnd lab e t') :
    t.leafSet = t'.leafSet ∧ classes lab t = classes lab t' := by
  obtain ⟨v, -, -⟩ := g
  obtain ⟨v', -, -⟩ := g'
  cases h with
  | ll X Y Q₁ Q₂ R =>
    have hXY : X ≠ Y := ne_of_valid_nested v.2.2.2.1
    obtain ⟨hY, -, eY, ⟨hX, -, -, -, vQ₂⟩, vR⟩ := v
    obtain ⟨-, -, eX, ⟨-, -, -, -, vR'⟩, vQ₂'⟩ := v'
    have n2 : ∀ i ∈ Q₂.leafSet, ¬ Uses lab i Y :=
      not_uses_of_valid_twice hY vQ₂' (by rwa [update_of_ne hXY.symm])
        vQ₂ (by rw [update_of_ne hXY.symm]; simp)
    have nR : ∀ i ∈ R.leafSet, ¬ Uses lab i X :=
      not_uses_of_valid_twice hX vR (by rwa [update_of_ne hXY])
        vR' (by rw [update_of_ne hXY]; simp)
    have hu1 : users lab Y (node Y (node X Q₁ Q₂) R) = users lab Y (node Y Q₁ R) :=
      users_eq_of_not_uses' (A := Q₁.leafSet ∪ R.leafSet) (B := Q₂.leafSet)
        (by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto) rfl n2
    have hu2 : users lab X (node X (node Y Q₁ R) Q₂) = users lab X (node X Q₁ Q₂) :=
      users_eq_of_not_uses' (A := Q₁.leafSet ∪ Q₂.leafSet) (B := R.leafSet)
        (by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto) rfl nR
    refine ⟨by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto, ?_⟩
    ext c
    simp only [mem_classes_node, hu1, hu2]
    tauto
  | lr X Y Q₁ Q₂ R =>
    have hXY : X ≠ Y := ne_of_valid_nested v.2.2.2.1
    obtain ⟨hY, -, eY, ⟨hX, -, -, vQ₁, -⟩, vR⟩ := v
    obtain ⟨-, -, eX, vQ₁', ⟨-, -, -, -, vR'⟩⟩ := v'
    have n1 : ∀ i ∈ Q₁.leafSet, ¬ Uses lab i Y :=
      not_uses_of_valid_twice hY vQ₁' (by rwa [update_of_ne hXY.symm])
        vQ₁ (by rw [update_of_ne hXY.symm]; simp)
    have nR : ∀ i ∈ R.leafSet, ¬ Uses lab i X :=
      not_uses_of_valid_twice hX vR (by rwa [update_of_ne hXY])
        vR' (by rw [update_of_ne hXY]; simp)
    have hu1 : users lab Y (node Y (node X Q₁ Q₂) R) = users lab Y (node Y Q₂ R) :=
      users_eq_of_not_uses' (A := Q₂.leafSet ∪ R.leafSet) (B := Q₁.leafSet)
        (by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto) rfl n1
    have hu2 : users lab X (node X Q₁ (node Y Q₂ R)) = users lab X (node X Q₁ Q₂) :=
      users_eq_of_not_uses' (A := Q₁.leafSet ∪ Q₂.leafSet) (B := R.leafSet)
        (by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto) rfl nR
    refine ⟨by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto, ?_⟩
    ext c
    simp only [mem_classes_node, hu1, hu2]
    tauto
  | rl X Y L Q₁ Q₂ =>
    have hXY : X ≠ Y := ne_of_valid_nested v.2.2.2.2
    obtain ⟨hY, -, eY, vL, ⟨hX, -, -, -, vQ₂⟩⟩ := v
    obtain ⟨-, -, eX, ⟨-, -, -, vL', -⟩, vQ₂'⟩ := v'
    have n2 : ∀ i ∈ Q₂.leafSet, ¬ Uses lab i Y :=
      not_uses_of_valid_twice hY vQ₂' (by rwa [update_of_ne hXY.symm])
        vQ₂ (by rw [update_of_ne hXY.symm]; simp)
    have nL : ∀ i ∈ L.leafSet, ¬ Uses lab i X :=
      not_uses_of_valid_twice hX vL (by rwa [update_of_ne hXY])
        vL' (by rw [update_of_ne hXY]; simp)
    have hu1 : users lab Y (node Y L (node X Q₁ Q₂)) = users lab Y (node Y L Q₁) :=
      users_eq_of_not_uses' (A := L.leafSet ∪ Q₁.leafSet) (B := Q₂.leafSet)
        (by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto) rfl n2
    have hu2 : users lab X (node X (node Y L Q₁) Q₂) = users lab X (node X Q₁ Q₂) :=
      users_eq_of_not_uses' (A := Q₁.leafSet ∪ Q₂.leafSet) (B := L.leafSet)
        (by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto) rfl nL
    refine ⟨by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto, ?_⟩
    ext c
    simp only [mem_classes_node, hu1, hu2]
    tauto
  | rr X Y L Q₁ Q₂ =>
    have hXY : X ≠ Y := ne_of_valid_nested v.2.2.2.2
    obtain ⟨hY, -, eY, vL, ⟨hX, -, -, vQ₁, -⟩⟩ := v
    obtain ⟨-, -, eX, vQ₁', ⟨-, -, -, vL', -⟩⟩ := v'
    have n1 : ∀ i ∈ Q₁.leafSet, ¬ Uses lab i Y :=
      not_uses_of_valid_twice hY vQ₁' (by rwa [update_of_ne hXY.symm])
        vQ₁ (by rw [update_of_ne hXY.symm]; simp)
    have nL : ∀ i ∈ L.leafSet, ¬ Uses lab i X :=
      not_uses_of_valid_twice hX vL (by rwa [update_of_ne hXY])
        vL' (by rw [update_of_ne hXY]; simp)
    have hu1 : users lab Y (node Y L (node X Q₁ Q₂)) = users lab Y (node Y L Q₂) :=
      users_eq_of_not_uses' (A := L.leafSet ∪ Q₂.leafSet) (B := Q₁.leafSet)
        (by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto) rfl n1
    have hu2 : users lab X (node X Q₁ (node Y L Q₂)) = users lab X (node X Q₁ Q₂) :=
      users_eq_of_not_uses' (A := Q₁.leafSet ∪ Q₂.leafSet) (B := L.leafSet)
        (by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto) rfl nL
    refine ⟨by simp only [leafSet_node]; ext; simp only [Set.mem_union]; tauto, ?_⟩
    ext c
    simp only [mem_classes_node, hu1, hu2]
    tauto

end Rotations

section Equivalence

variable {ι : Type*} {isAnd : Pos → Prop} {lab : ι → Pos × Pos}

lemma good_left {e : Dec} {X : Pos} {l r : Tree ι} (g : Good isAnd lab e (node X l r)) :
    Good isAnd lab (update e X (some false)) l :=
  ⟨g.1.2.2.2.1, g.2.1.2.2.1, g.2.2.1⟩

lemma good_right {e : Dec} {X : Pos} {l r : Tree ι} (g : Good isAnd lab e (node X l r)) :
    Good isAnd lab (update e X (some true)) r :=
  ⟨g.1.2.2.2.2, g.2.1.2.2.2, g.2.2.2.1⟩

lemma good_node_left {e : Dec} {X : Pos} {l l' r : Tree ι} (g : Good isAnd lab e (node X l r))
    (gl : Good isAnd lab (update e X (some false)) l') (hl : l.leafSet = l'.leafSet) :
    Good isAnd lab e (node X l' r) := by
  obtain ⟨⟨hX, aX, eX, -, vr⟩, ⟨⟨i, hi, hu⟩, hr', -, rr⟩, -, wr, hd⟩ := g
  obtain ⟨vl', rl', wl'⟩ := gl
  exact ⟨⟨hX, aX, eX, vl', vr⟩, ⟨⟨i, hl ▸ hi, hu⟩, hr', rl', rr⟩, wl', wr, hl ▸ hd⟩

lemma good_node_right {e : Dec} {X : Pos} {l r r' : Tree ι} (g : Good isAnd lab e (node X l r))
    (gr : Good isAnd lab (update e X (some true)) r') (hr : r.leafSet = r'.leafSet) :
    Good isAnd lab e (node X l r') := by
  obtain ⟨⟨hX, aX, eX, vl, -⟩, ⟨hl', ⟨i, hi, hu⟩, rl, -⟩, wl, -, hd⟩ := g
  obtain ⟨vr', rr', wr'⟩ := gr
  exact ⟨⟨hX, aX, eX, vl, vr'⟩, ⟨hl', ⟨i, hr ▸ hi, hu⟩, rl, rr'⟩, wl, wr', hr ▸ hd⟩

lemma Rot.invariants {e : Dec} {t t' : Tree ι} (h : Rot isAnd lab e t t') :
    Good isAnd lab e t ∧ Good isAnd lab e t' ∧ t.leafSet = t'.leafSet ∧
      classes lab t = classes lab t' := by
  induction h with
  | top h g g' => exact ⟨g, g', h.invariants g g'⟩
  | left _ g g' ih =>
    obtain ⟨-, -, hl, hc⟩ := ih
    refine ⟨g, g', by simp only [leafSet_node, hl], ?_⟩
    simp only [classes, users, leafSet_node, hl, hc]
  | right _ g g' ih =>
    obtain ⟨-, -, hr, hc⟩ := ih
    refine ⟨g, g', by simp only [leafSet_node, hr], ?_⟩
    simp only [classes, users, leafSet_node, hr, hc]

lemma RotEq.invariants {e : Dec} {t t' : Tree ι} (h : RotEq isAnd lab e t t') :
    (Good isAnd lab e t ↔ Good isAnd lab e t') ∧ t.leafSet = t'.leafSet ∧
      classes lab t = classes lab t' := by
  induction h with
  | rel a b h =>
    obtain ⟨g, g', hl, hc⟩ := h.invariants
    exact ⟨iff_of_true g g', hl, hc⟩
  | refl a => exact ⟨Iff.rfl, rfl, rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, ih₁.2.1.trans ih₂.2.1, ih₁.2.2.trans ih₂.2.2⟩

lemma RotEq.congr_left {e : Dec} {X : Pos} {r l l' : Tree ι}
    (h : RotEq isAnd lab (update e X (some false)) l l') (g : Good isAnd lab e (node X l r)) :
    RotEq isAnd lab e (node X l r) (node X l' r) := by
  revert g
  induction h with
  | rel a b hab =>
    intro g
    obtain ⟨-, gb, hl, -⟩ := hab.invariants
    exact .rel _ _ (.left hab g (good_node_left g gb hl))
  | refl a => exact fun _ => .refl _
  | symm a b hab ih =>
    intro g
    obtain ⟨hg, hl, -⟩ := RotEq.invariants hab
    exact .symm _ _ (ih (good_node_left g (hg.mpr (good_left g)) hl.symm))
  | trans a b c hab _ ih₁ ih₂ =>
    intro g
    obtain ⟨hg, hl, -⟩ := RotEq.invariants hab
    exact .trans _ _ _ (ih₁ g) (ih₂ (good_node_left g (hg.mp (good_left g)) hl))

lemma RotEq.congr_right {e : Dec} {X : Pos} {l r r' : Tree ι}
    (h : RotEq isAnd lab (update e X (some true)) r r') (g : Good isAnd lab e (node X l r)) :
    RotEq isAnd lab e (node X l r) (node X l r') := by
  revert g
  induction h with
  | rel a b hab =>
    intro g
    obtain ⟨-, gb, hr, -⟩ := hab.invariants
    exact .rel _ _ (.right hab g (good_node_right g gb hr))
  | refl a => exact fun _ => .refl _
  | symm a b hab ih =>
    intro g
    obtain ⟨hg, hr, -⟩ := RotEq.invariants hab
    exact .symm _ _ (ih (good_node_right g (hg.mpr (good_right g)) hr.symm))
  | trans a b c hab _ ih₁ ih₂ =>
    intro g
    obtain ⟨hg, hr, -⟩ := RotEq.invariants hab
    exact .trans _ _ _ (ih₁ g) (ih₂ (good_node_right g (hg.mp (good_right g)) hr))

/-- `X` cannot be decided strictly above an available `Y` while `X` is still undecided. -/
lemma not_prefix_of_avail {e : Dec} {X Y : Pos} (hX : isAnd X) (hXY : X ≠ Y)
    (aY : Avail isAnd e Y) (eX : e X = none) : ¬ X <+: Y := fun h => by
  rw [aY X hX h hXY] at eX
  exact Option.some_ne_none _ eX

lemma not_uses_of_subset_compl {Y : Pos} {C W : Set ι} {t : Tree ι} (hs : t.leafSet ⊆ C)
    (hW : Disjoint W C) (hU : ∀ i ∈ t.leafSet, Uses lab i Y → i ∈ W) :
    ∀ i ∈ t.leafSet, ¬ Uses lab i Y :=
  fun i hi hu => Set.disjoint_left.mp hW (hU i hi hu) (hs hi)

/-- Validity after a rotation `node Y (node X Q₁ Q₂) R ↦ node X (node Y Q₁ R) Q₂`. -/
lemma good_ll {e : Dec} {X Y : Pos} {Q₁ Q₂ R : Tree ι}
    (g : Good isAnd lab e (node Y (node X Q₁ Q₂) R)) (aX : Avail isAnd e X) (eX : e X = none)
    (hRX : ¬ R.HasNode X) (hQ₂ : ∀ i ∈ Q₂.leafSet, ¬ Uses lab i Y) :
    Good isAnd lab e (node X (node Y Q₁ R) Q₂) := by
  have hXY : X ≠ Y := ne_of_valid_nested g.1.2.2.2.1
  obtain ⟨⟨hY, aY, eY, ⟨hX, -, -, vQ₁, vQ₂⟩, vR⟩, ⟨⟨u, hu, huY⟩, ⟨w, hw, hwY⟩,
    ⟨⟨a, ha, haX⟩, ⟨b, hb, hbX⟩, rQ₁, rQ₂⟩, rR⟩, ⟨⟨wQ₁, wQ₂, d12⟩, wR, dXR⟩⟩ := g
  have hXpY := not_prefix_of_avail hX hXY aY eX
  have fR : Free lab X R := free_of_valid hX vR (by rwa [update_of_ne hXY]) hRX
  have fQ₂ : Free lab Y Q₂ := free_of_relevant rQ₂ hQ₂
  have hu₁ : u ∈ Q₁.leafSet := hu.resolve_right fun h => hQ₂ u h huY
  refine ⟨⟨hX, aX, eX, ⟨hY, (avail_update_of_not_prefix hXpY).mpr aY,
      by rwa [update_of_ne hXY.symm], ?_, ?_⟩, ?_⟩, ⟨⟨a, Or.inl ha, haX⟩, ⟨b, hb, hbX⟩,
      ⟨⟨u, hu₁, huY⟩, ⟨w, hw, hwY⟩, rQ₁, rR⟩, rQ₂⟩, ⟨⟨wQ₁, wR, ?_⟩, wQ₂, ?_⟩⟩
  · rwa [update_comm (β := fun _ : Pos => Option Bool) hXY (some false) (some false) e]
  · rw [update_comm (β := fun _ : Pos => Option Bool) hXY (some false) (some true) e,
      valid_update_of_free fR]
    exact vR
  · rw [update_comm (β := fun _ : Pos => Option Bool) hXY.symm (some false) (some true) e,
      valid_update_of_free fQ₂] at vQ₂
    exact vQ₂
  · exact (Set.disjoint_union_left.mp dXR).1
  · exact Set.disjoint_union_left.mpr ⟨d12, (Set.disjoint_union_left.mp dXR).2.symm⟩

/-- Validity after a rotation `node Y (node X Q₁ Q₂) R ↦ node X Q₁ (node Y Q₂ R)`. -/
lemma good_lr {e : Dec} {X Y : Pos} {Q₁ Q₂ R : Tree ι}
    (g : Good isAnd lab e (node Y (node X Q₁ Q₂) R)) (aX : Avail isAnd e X) (eX : e X = none)
    (hRX : ¬ R.HasNode X) (hQ₁ : ∀ i ∈ Q₁.leafSet, ¬ Uses lab i Y) :
    Good isAnd lab e (node X Q₁ (node Y Q₂ R)) := by
  have hXY : X ≠ Y := ne_of_valid_nested g.1.2.2.2.1
  obtain ⟨⟨hY, aY, eY, ⟨hX, -, -, vQ₁, vQ₂⟩, vR⟩, ⟨⟨u, hu, huY⟩, ⟨w, hw, hwY⟩,
    ⟨⟨a, ha, haX⟩, ⟨b, hb, hbX⟩, rQ₁, rQ₂⟩, rR⟩, ⟨⟨wQ₁, wQ₂, d12⟩, wR, dXR⟩⟩ := g
  have hXpY := not_prefix_of_avail hX hXY aY eX
  have fR : Free lab X R := free_of_valid hX vR (by rwa [update_of_ne hXY]) hRX
  have fQ₁ : Free lab Y Q₁ := free_of_relevant rQ₁ hQ₁
  have hu₂ : u ∈ Q₂.leafSet := hu.resolve_left fun h => hQ₁ u h huY
  refine ⟨⟨hX, aX, eX, ?_, ⟨hY, (avail_update_of_not_prefix hXpY).mpr aY,
      by rwa [update_of_ne hXY.symm], ?_, ?_⟩⟩, ⟨⟨a, ha, haX⟩, ⟨b, Or.inl hb, hbX⟩, rQ₁,
      ⟨⟨u, hu₂, huY⟩, ⟨w, hw, hwY⟩, rQ₂, rR⟩⟩, ⟨wQ₁, ⟨wQ₂, wR, ?_⟩, ?_⟩⟩
  · rw [update_comm (β := fun _ : Pos => Option Bool) hXY.symm (some false) (some false) e,
      valid_update_of_free fQ₁] at vQ₁
    exact vQ₁
  · rwa [update_comm (β := fun _ : Pos => Option Bool) hXY (some true) (some false) e]
  · rw [update_comm (β := fun _ : Pos => Option Bool) hXY (some true) (some true) e,
      valid_update_of_free fR]
    exact vR
  · exact (Set.disjoint_union_left.mp dXR).2
  · exact Set.disjoint_union_right.mpr ⟨d12, (Set.disjoint_union_left.mp dXR).1⟩

/-- Validity after a rotation `node Y L (node X Q₁ Q₂) ↦ node X (node Y L Q₁) Q₂`. -/
lemma good_rl {e : Dec} {X Y : Pos} {L Q₁ Q₂ : Tree ι}
    (g : Good isAnd lab e (node Y L (node X Q₁ Q₂))) (aX : Avail isAnd e X) (eX : e X = none)
    (hLX : ¬ L.HasNode X) (hQ₂ : ∀ i ∈ Q₂.leafSet, ¬ Uses lab i Y) :
    Good isAnd lab e (node X (node Y L Q₁) Q₂) := by
  have hXY : X ≠ Y := ne_of_valid_nested g.1.2.2.2.2
  obtain ⟨⟨hY, aY, eY, vL, ⟨hX, -, -, vQ₁, vQ₂⟩⟩, ⟨⟨w, hw, hwY⟩, ⟨u, hu, huY⟩, rL,
    ⟨⟨a, ha, haX⟩, ⟨b, hb, hbX⟩, rQ₁, rQ₂⟩⟩, ⟨wL, ⟨wQ₁, wQ₂, d12⟩, dLX⟩⟩ := g
  have hXpY := not_prefix_of_avail hX hXY aY eX
  have fL : Free lab X L := free_of_valid hX vL (by rwa [update_of_ne hXY]) hLX
  have fQ₂ : Free lab Y Q₂ := free_of_relevant rQ₂ hQ₂
  have hu₁ : u ∈ Q₁.leafSet := hu.resolve_right fun h => hQ₂ u h huY
  refine ⟨⟨hX, aX, eX, ⟨hY, (avail_update_of_not_prefix hXpY).mpr aY,
      by rwa [update_of_ne hXY.symm], ?_, ?_⟩, ?_⟩, ⟨⟨a, Or.inr ha, haX⟩, ⟨b, hb, hbX⟩,
      ⟨⟨w, hw, hwY⟩, ⟨u, hu₁, huY⟩, rL, rQ₁⟩, rQ₂⟩, ⟨⟨wL, wQ₁, ?_⟩, wQ₂, ?_⟩⟩
  · rw [update_comm (β := fun _ : Pos => Option Bool) hXY (some false) (some false) e,
      valid_update_of_free fL]
    exact vL
  · rwa [update_comm (β := fun _ : Pos => Option Bool) hXY (some false) (some true) e]
  · rw [update_comm (β := fun _ : Pos => Option Bool) hXY.symm (some true) (some true) e,
      valid_update_of_free fQ₂] at vQ₂
    exact vQ₂
  · exact (Set.disjoint_union_right.mp dLX).1
  · exact Set.disjoint_union_left.mpr ⟨(Set.disjoint_union_right.mp dLX).2, d12⟩

/-- Validity after a rotation `node Y L (node X Q₁ Q₂) ↦ node X Q₁ (node Y L Q₂)`. -/
lemma good_rr {e : Dec} {X Y : Pos} {L Q₁ Q₂ : Tree ι}
    (g : Good isAnd lab e (node Y L (node X Q₁ Q₂))) (aX : Avail isAnd e X) (eX : e X = none)
    (hLX : ¬ L.HasNode X) (hQ₁ : ∀ i ∈ Q₁.leafSet, ¬ Uses lab i Y) :
    Good isAnd lab e (node X Q₁ (node Y L Q₂)) := by
  have hXY : X ≠ Y := ne_of_valid_nested g.1.2.2.2.2
  obtain ⟨⟨hY, aY, eY, vL, ⟨hX, -, -, vQ₁, vQ₂⟩⟩, ⟨⟨w, hw, hwY⟩, ⟨u, hu, huY⟩, rL,
    ⟨⟨a, ha, haX⟩, ⟨b, hb, hbX⟩, rQ₁, rQ₂⟩⟩, ⟨wL, ⟨wQ₁, wQ₂, d12⟩, dLX⟩⟩ := g
  have hXpY := not_prefix_of_avail hX hXY aY eX
  have fL : Free lab X L := free_of_valid hX vL (by rwa [update_of_ne hXY]) hLX
  have fQ₁ : Free lab Y Q₁ := free_of_relevant rQ₁ hQ₁
  have hu₂ : u ∈ Q₂.leafSet := hu.resolve_left fun h => hQ₁ u h huY
  refine ⟨⟨hX, aX, eX, ?_, ⟨hY, (avail_update_of_not_prefix hXpY).mpr aY,
      by rwa [update_of_ne hXY.symm], ?_, ?_⟩⟩, ⟨⟨a, ha, haX⟩, ⟨b, Or.inr hb, hbX⟩, rQ₁,
      ⟨⟨w, hw, hwY⟩, ⟨u, hu₂, huY⟩, rL, rQ₂⟩⟩, ⟨wQ₁, ⟨wL, wQ₂, ?_⟩, ?_⟩⟩
  · rw [update_comm (β := fun _ : Pos => Option Bool) hXY.symm (some true) (some false) e,
      valid_update_of_free fQ₁] at vQ₁
    exact vQ₁
  · rw [update_comm (β := fun _ : Pos => Option Bool) hXY (some true) (some false) e,
      valid_update_of_free fL]
    exact vL
  · rwa [update_comm (β := fun _ : Pos => Option Bool) hXY (some true) (some true) e]
  · exact (Set.disjoint_union_right.mp dLX).2
  · exact Set.disjoint_union_right.mpr ⟨(Set.disjoint_union_right.mp dLX).1.symm, d12⟩

end Equivalence

section Main

variable {ι : Type*} {isAnd : Pos → Prop} {lab : ι → Pos × Pos}

lemma exists_mem_classes_of_hasNode {X : Pos} :
    ∀ {t : Tree ι}, t.HasNode X → ∃ c ∈ classes lab t, c.1 = X
  | leaf _, h => h.elim
  | node Z l r, h => by
    rcases h with rfl | h | h
    · exact ⟨_, mem_classes_node.mpr (Or.inl rfl), rfl⟩
    · obtain ⟨c, hc, hcX⟩ := exists_mem_classes_of_hasNode h
      exact ⟨c, mem_classes_node.mpr (Or.inr (Or.inl hc)), hcX⟩
    · obtain ⟨c, hc, hcX⟩ := exists_mem_classes_of_hasNode h
      exact ⟨c, mem_classes_node.mpr (Or.inr (Or.inr hc)), hcX⟩

lemma uses_iff_exists_pos {i : ι} {X : Pos} :
    Uses lab i X ↔ ∃ p, (p = (lab i).1 ∨ p = (lab i).2) ∧ X <+: p := by
  constructor
  · rintro (h | h)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  · rintro ⟨p, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- The two sides of the last rule `X` of a derivation, seen from the class data. -/
lemma sides_of_unique {e : Dec} {X : Pos} {U C : Set ι} {Q₁ Q₂ : Tree ι}
    {K : Set (Pos × Set ι)} (hX : isAnd X)
    (hside : ∀ i ∈ U, ∀ p, (p = (lab i).1 ∨ p = (lab i).2) → X <+: p →
      (i ∈ C ↔ dir X p = false))
    (g : Good isAnd lab e (node X Q₁ Q₂)) (hK : classes lab (node X Q₁ Q₂) ⊆ K)
    (huniq : ∀ c ∈ K, c.1 = X → c = (X, U))
    (hresp : ∀ c ∈ K, c ≠ (X, U) → c.2 ⊆ C ∨ Disjoint c.2 C) :
    users lab X (node X Q₁ Q₂) = U ∧ Q₁.leafSet ⊆ C ∧ Q₂.leafSet ⊆ Cᶜ := by
  obtain ⟨⟨-, -, -, v₁, v₂⟩, ⟨⟨a, ha, haX⟩, ⟨b, hb, hbX⟩, r₁, r₂⟩, -⟩ := g
  have hU : users lab X (node X Q₁ Q₂) = U :=
    congrArg Prod.snd (huniq _ (hK (mem_classes_node.mpr (Or.inl rfl))) rfl)
  have hX₁ : ¬ Q₁.HasNode X := not_hasNode_of_decided v₁ (by simp)
  have hX₂ : ¬ Q₂.HasNode X := not_hasNode_of_decided v₂ (by simp)
  have hne : ∀ {t : Tree ι}, ¬ t.HasNode X → ∀ c ∈ classes lab t, c ≠ (X, U) :=
    fun hn c hc h => hn (by subst h; exact hasNode_of_mem_classes hc)
  refine ⟨hU, ?_, ?_⟩
  · refine leafSet_subset_of_respects r₁ (fun c hc => hresp c
      (hK (mem_classes_node.mpr (Or.inr (Or.inl hc)))) (hne hX₁ c hc)) ⟨a, ha, ?_⟩
    obtain ⟨p, hp, hXp⟩ := uses_iff_exists_pos.mp haX
    exact (hside a (hU ▸ ⟨Or.inl ha, haX⟩) p hp hXp).mpr
      (dir_of_decided hX v₁ (by simp) a ha p hp hXp)
  · refine leafSet_subset_of_respects r₂ (fun c hc => ?_) ⟨b, hb, ?_⟩
    · rcases hresp c (hK (mem_classes_node.mpr (Or.inr (Or.inr hc)))) (hne hX₂ c hc) with h | h
      · exact Or.inr (Set.disjoint_left.mpr fun i hi hi' => hi' (h hi))
      · exact Or.inl fun i hi hi' => Set.disjoint_left.mp h hi hi'
    · obtain ⟨p, hp, hXp⟩ := uses_iff_exists_pos.mp hbX
      intro hbC
      have := (hside b (hU ▸ ⟨Or.inr hb, hbX⟩) p hp hXp).mp hbC
      rw [dir_of_decided (b := true) hX v₂ (by simp) b hb p hp hXp] at this
      exact absurd this (by decide)

/-- **Lifting lemma.** Suppose `(X, U)` is a rule of `t`, the only one with principal formula
`X`; no other rule's users straddle the set `C`; and the users of `(X, U)` in `C` are exactly
those in the left conjunct of `X`.  Then rotations bring `(X, U)` to the root of `t`. -/
theorem lift {X : Pos} {U C : Set ι} (hX : isAnd X)
    (hside : ∀ i ∈ U, ∀ p, (p = (lab i).1 ∨ p = (lab i).2) → X <+: p →
      (i ∈ C ↔ dir X p = false)) :
    ∀ {e : Dec} {t : Tree ι}, Good isAnd lab e t → Avail isAnd e X → e X = none →
      (X, U) ∈ classes lab t → (∀ c ∈ classes lab t, c.1 = X → c = (X, U)) →
      (∀ c ∈ classes lab t, c ≠ (X, U) → c.2 ⊆ C ∨ Disjoint c.2 C) →
      ∃ Q₁ Q₂, RotEq isAnd lab e t (node X Q₁ Q₂)
  | _, leaf _, _, _, _, hU, _, _ => absurd hU (by simp)
  | e, node Y l r, g, aX, eX, hU, huniq, hresp => by
    by_cases hYX : Y = X
    · subst hYX
      exact ⟨l, r, .refl _⟩
    have hY : isAnd Y := g.1.1
    have eY : e Y = none := g.1.2.2.1
    have hYpX : ¬ Y <+: X := not_prefix_of_avail hY hYX aX eY
    have hXY : X ≠ Y := Ne.symm hYX
    rcases mem_classes_node.mp hU with h | h | h
    · exact absurd (congrArg Prod.fst h) hXY
    · -- the rule `X` lies in the left premise: lift it there, then rotate it past `Y`
      obtain ⟨Q₁, Q₂, hrot⟩ := lift hX hside (good_left g)
        ((avail_update_of_not_prefix hYpX).mpr aX) (by rwa [update_of_ne hXY]) h
        (fun c hc => huniq c (mem_classes_node.mpr (Or.inr (Or.inl hc))))
        (fun c hc => hresp c (mem_classes_node.mpr (Or.inr (Or.inl hc))))
      have h₁ := RotEq.congr_left hrot g
      obtain ⟨hg₁, -, hc₁⟩ := RotEq.invariants h₁
      have g₁ := hg₁.mp g
      have hK : classes lab (node X Q₁ Q₂) ⊆ classes lab (node Y l r) := fun c hc =>
        hc₁ ▸ mem_classes_node.mpr (Or.inr (Or.inl hc))
      obtain ⟨hUX, hQ₁C, hQ₂C⟩ := sides_of_unique hX hside (good_left g₁) hK huniq hresp
      have hrX : ¬ r.HasNode X := by
        intro hn
        obtain ⟨c, hc, hcX⟩ := exists_mem_classes_of_hasNode (lab := lab) hn
        have hcU := huniq c (hc₁ ▸ mem_classes_node.mpr (Or.inr (Or.inr hc))) hcX
        obtain ⟨k, hk⟩ := users_nonempty_of_mem_classes g₁.2.1.2.2.1
          (mem_classes_node.mpr (Or.inl rfl) : (X, users lab X (node X Q₁ Q₂)) ∈ _)
        have hkr : k ∈ r.leafSet := users_subset_of_mem_classes hc (hcU ▸ hUX ▸ hk)
        exact Set.disjoint_left.mp g₁.2.2.2.2 hk.1 hkr
      have hW := hresp _ (hc₁ ▸ mem_classes_node.mpr (Or.inl rfl) :
        (Y, users lab Y (node Y (node X Q₁ Q₂) r)) ∈ classes lab (node Y l r))
        (fun h => hXY (congrArg Prod.fst h).symm)
      rcases hW with hW | hW
      · have hQ₂Y : ∀ i ∈ Q₂.leafSet, ¬ Uses lab i Y := fun i hi hu =>
          hQ₂C hi (hW ⟨Or.inl (Or.inr hi), hu⟩)
        exact ⟨_, _, .trans _ _ _ h₁ (.rel _ _ (.top (.ll X Y Q₁ Q₂ r) g₁
          (good_ll g₁ aX eX hrX hQ₂Y)))⟩
      · have hQ₁Y : ∀ i ∈ Q₁.leafSet, ¬ Uses lab i Y := fun i hi hu =>
          Set.disjoint_left.mp hW ⟨Or.inl (Or.inl hi), hu⟩ (hQ₁C hi)
        exact ⟨_, _, .trans _ _ _ h₁ (.rel _ _ (.top (.lr X Y Q₁ Q₂ r) g₁
          (good_lr g₁ aX eX hrX hQ₁Y)))⟩
    · -- the rule `X` lies in the right premise
      obtain ⟨Q₁, Q₂, hrot⟩ := lift hX hside (good_right g)
        ((avail_update_of_not_prefix hYpX).mpr aX) (by rwa [update_of_ne hXY]) h
        (fun c hc => huniq c (mem_classes_node.mpr (Or.inr (Or.inr hc))))
        (fun c hc => hresp c (mem_classes_node.mpr (Or.inr (Or.inr hc))))
      have h₁ := RotEq.congr_right hrot g
      obtain ⟨hg₁, -, hc₁⟩ := RotEq.invariants h₁
      have g₁ := hg₁.mp g
      have hK : classes lab (node X Q₁ Q₂) ⊆ classes lab (node Y l r) := fun c hc =>
        hc₁ ▸ mem_classes_node.mpr (Or.inr (Or.inr hc))
      obtain ⟨hUX, hQ₁C, hQ₂C⟩ := sides_of_unique hX hside (good_right g₁) hK huniq hresp
      have hlX : ¬ l.HasNode X := by
        intro hn
        obtain ⟨c, hc, hcX⟩ := exists_mem_classes_of_hasNode (lab := lab) hn
        have hcU := huniq c (hc₁ ▸ mem_classes_node.mpr (Or.inr (Or.inl hc))) hcX
        obtain ⟨k, hk⟩ := users_nonempty_of_mem_classes g₁.2.1.2.2.2
          (mem_classes_node.mpr (Or.inl rfl) : (X, users lab X (node X Q₁ Q₂)) ∈ _)
        have hkl : k ∈ l.leafSet := users_subset_of_mem_classes hc (hcU ▸ hUX ▸ hk)
        exact Set.disjoint_left.mp g₁.2.2.2.2 hkl hk.1
      have hW := hresp _ (hc₁ ▸ mem_classes_node.mpr (Or.inl rfl) :
        (Y, users lab Y (node Y l (node X Q₁ Q₂))) ∈ classes lab (node Y l r))
        (fun h => hXY (congrArg Prod.fst h).symm)
      rcases hW with hW | hW
      · have hQ₂Y : ∀ i ∈ Q₂.leafSet, ¬ Uses lab i Y := fun i hi hu =>
          hQ₂C hi (hW ⟨Or.inr (Or.inr hi), hu⟩)
        exact ⟨_, _, .trans _ _ _ h₁ (.rel _ _ (.top (.rl X Y l Q₁ Q₂) g₁
          (good_rl g₁ aX eX hlX hQ₂Y)))⟩
      · have hQ₁Y : ∀ i ∈ Q₁.leafSet, ¬ Uses lab i Y := fun i hi hu =>
          Set.disjoint_left.mp hW ⟨Or.inr (Or.inl hi), hu⟩ (hQ₁C hi)
        exact ⟨_, _, .trans _ _ _ h₁ (.rel _ _ (.top (.rr X Y l Q₁ Q₂) g₁
          (good_rr g₁ aX eX hlX hQ₁Y)))⟩

lemma classes_left_eq {e : Dec} {X : Pos} {A B : Tree ι} (g : Good isAnd lab e (node X A B)) :
    classes lab A = {c | c ∈ classes lab (node X A B) ∧ c.2 ⊆ A.leafSet ∧ c.1 ≠ X} := by
  have hXA : ¬ A.HasNode X := not_hasNode_of_decided g.1.2.2.2.1 (by simp)
  ext c
  constructor
  · intro hc
    exact ⟨mem_classes_node.mpr (Or.inr (Or.inl hc)), users_subset_of_mem_classes hc,
      fun h => hXA (h ▸ hasNode_of_mem_classes hc)⟩
  · rintro ⟨hc, hsub, hne⟩
    rcases mem_classes_node.mp hc with rfl | hc | hc
    · exact (hne rfl).elim
    · exact hc
    · obtain ⟨k, hk⟩ := users_nonempty_of_mem_classes g.2.1.2.2.2 hc
      exact (Set.disjoint_left.mp g.2.2.2.2 (hsub hk) (users_subset_of_mem_classes hc hk)).elim

lemma classes_right_eq {e : Dec} {X : Pos} {A B : Tree ι} (g : Good isAnd lab e (node X A B)) :
    classes lab B = {c | c ∈ classes lab (node X A B) ∧ c.2 ⊆ B.leafSet ∧ c.1 ≠ X} := by
  have hXB : ¬ B.HasNode X := not_hasNode_of_decided g.1.2.2.2.2 (by simp)
  ext c
  constructor
  · intro hc
    exact ⟨mem_classes_node.mpr (Or.inr (Or.inr hc)), users_subset_of_mem_classes hc,
      fun h => hXB (h ▸ hasNode_of_mem_classes hc)⟩
  · rintro ⟨hc, hsub, hne⟩
    rcases mem_classes_node.mp hc with rfl | hc | hc
    · exact (hne rfl).elim
    · obtain ⟨k, hk⟩ := users_nonempty_of_mem_classes g.2.1.2.2.1 hc
      exact (Set.disjoint_left.mp g.2.2.2.2 (users_subset_of_mem_classes hc hk) (hsub hk)).elim
    · exact hc

/-- **Main theorem (class-data form).** Two relevant derivations of the same sequent with the
same axioms and the same class data are equivalent modulo independent rotations. -/
theorem rotEq_of_classes_eq :
    ∀ {e : Dec} {t t' : Tree ι}, Good isAnd lab e t → Good isAnd lab e t' →
      t.leafSet = t'.leafSet → classes lab t = classes lab t' → RotEq isAnd lab e t t'
  | _, leaf i, leaf j, _, _, hl, _ => by
    obtain rfl : i = j := Set.singleton_eq_singleton_iff.mp hl
    exact .refl _
  | _, leaf _, node Y l r, _, _, _, hc => by
    have h : (Y, users lab Y (node Y l r)) ∈ classes lab (node Y l r) :=
      mem_classes_node.mpr (Or.inl rfl)
    rw [← hc] at h
    simp at h
  | e, node X L R, t', g, g', hl, hc => by
    have hX : isAnd X := g.1.1
    have aX : Avail isAnd e X := g.1.2.1
    have eX : e X = none := g.1.2.2.1
    have vL := g.1.2.2.2.1
    have vR := g.1.2.2.2.2
    have dLR : Disjoint L.leafSet R.leafSet := g.2.2.2.2
    have hXL : ¬ L.HasNode X := not_hasNode_of_decided vL (by simp)
    have hXR : ¬ R.HasNode X := not_hasNode_of_decided vR (by simp)
    -- the root rule is the only rule with principal formula `X`
    have huniq : ∀ c ∈ classes lab (node X L R), c.1 = X →
        c = (X, users lab X (node X L R)) := by
      intro c hc hcX
      rcases mem_classes_node.mp hc with h | h | h
      · exact h
      · exact (hXL (hcX ▸ hasNode_of_mem_classes h)).elim
      · exact (hXR (hcX ▸ hasNode_of_mem_classes h)).elim
    -- no other rule straddles the two premises
    have hresp : ∀ c ∈ classes lab (node X L R), c ≠ (X, users lab X (node X L R)) →
        c.2 ⊆ L.leafSet ∨ Disjoint c.2 L.leafSet := by
      intro c hc hne
      rcases mem_classes_node.mp hc with h | h | h
      · exact (hne h).elim
      · exact Or.inl (users_subset_of_mem_classes h)
      · exact Or.inr (Set.disjoint_left.mpr fun i hi hiL =>
          Set.disjoint_left.mp dLR hiL (users_subset_of_mem_classes h hi))
    -- the users in the left premise are those in the left conjunct
    have hside : ∀ i ∈ users lab X (node X L R), ∀ p, (p = (lab i).1 ∨ p = (lab i).2) →
        X <+: p → (i ∈ L.leafSet ↔ dir X p = false) := by
      intro i hi p hp hXp
      rcases hi.1 with hiL | hiR
      · simp [hiL, dir_of_decided (b := false) hX vL (by simp) i hiL p hp hXp]
      · have hd := dir_of_decided (b := true) hX vR (by simp) i hiR p hp hXp
        have hiL : i ∉ L.leafSet := fun h => Set.disjoint_left.mp dLR h hiR
        simp [hiL, hd]
    obtain ⟨Q₁, Q₂, h'⟩ := lift hX hside g' aX eX
      (hc ▸ mem_classes_node.mpr (Or.inl rfl)) (fun c h => huniq c (hc ▸ h))
      (fun c h => hresp c (hc ▸ h))
    obtain ⟨hg, hl', hc'⟩ := RotEq.invariants h'
    have g'' := hg.mp g'
    have hcls : classes lab (node X Q₁ Q₂) = classes lab (node X L R) := hc'.symm.trans hc.symm
    have hlfs : (node X Q₁ Q₂).leafSet = (node X L R).leafSet := hl'.symm.trans hl.symm
    obtain ⟨-, hQ₁C, hQ₂C⟩ := sides_of_unique hX hside g'' hcls.subset huniq hresp
    have hQ₁ : Q₁.leafSet = L.leafSet := by
      refine Set.Subset.antisymm hQ₁C fun i hi => ?_
      have : i ∈ (node X Q₁ Q₂).leafSet := hlfs ▸ Or.inl hi
      rcases this with h | h
      · exact h
      · exact absurd hi (hQ₂C h)
    have hQ₂ : Q₂.leafSet = R.leafSet := by
      refine Set.Subset.antisymm (fun i hi => ?_) fun i hi => ?_
      · have : i ∈ (node X L R).leafSet := hlfs ▸ Or.inr hi
        rcases this with h | h
        · exact absurd h (hQ₂C hi)
        · exact h
      · have : i ∈ (node X Q₁ Q₂).leafSet := hlfs ▸ Or.inr hi
        rcases this with h | h
        · exact absurd hi (Set.disjoint_left.mp dLR (hQ₁C h))
        · exact h
    have hcQ₁ : classes lab Q₁ = classes lab L := by
      rw [classes_left_eq g'', classes_left_eq g, hcls, hQ₁]
    have hcQ₂ : classes lab Q₂ = classes lab R := by
      rw [classes_right_eq g'', classes_right_eq g, hcls, hQ₂]
    have ih₁ := rotEq_of_classes_eq (good_left g) (good_left g'') hQ₁.symm hcQ₁.symm
    have ih₂ := rotEq_of_classes_eq (good_right g) (good_right g'') hQ₂.symm hcQ₂.symm
    have s₁ := RotEq.congr_left ih₁ g
    have s₂ := RotEq.congr_right ih₂ (good_node_left g (good_left g'') hQ₁.symm)
    exact .trans _ _ _ s₁ (.trans _ _ _ s₂ (.symm _ _ h'))

end Main

section CP

variable {ι : Type*} {isAnd : Pos → Prop} {lab : ι → Pos × Pos}

lemma posOf_cases (u : ι × Bool) : posOf lab u = (lab u.1).1 ∨ posOf lab u = (lab u.1).2 := by
  unfold posOf
  cases u.2 <;> simp

lemma uses_iff_posOf {i : ι} {X : Pos} : Uses lab i X ↔ ∃ s, X <+: posOf lab (i, s) := by
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨s, h⟩
    cases s
    · exact Or.inl h
    · exact Or.inr h

lemma uses_of_inSide {i : ι} {s b : Bool} {X : Pos} (h : InSide X b (posOf lab (i, s))) :
    Uses lab i X :=
  uses_iff_posOf.mpr ⟨s, h.1⟩

/-- Axioms of a valid derivation link literals, not conjunctions. -/
lemma not_isAnd_of_mem_leafSet :
    ∀ {e : Dec} {t : Tree ι}, Valid isAnd lab e t → ∀ i ∈ t.leafSet,
      ¬ isAnd (lab i).1 ∧ ¬ isAnd (lab i).2
  | _, leaf _, ⟨n1, n2, _, _⟩, j, hj => by
    obtain rfl := hj
    exact ⟨n1, n2⟩
  | _, node _ l r, ⟨_, _, _, vl, vr⟩, j, hj => by
    rcases hj with hj | hj
    · exact not_isAnd_of_mem_leafSet vl j hj
    · exact not_isAnd_of_mem_leafSet vr j hj

/-- The last rule of a derivation is its only rule with that principal formula. -/
lemma root_unique {e : Dec} {X : Pos} {l r : Tree ι} (g : Good isAnd lab e (node X l r)) :
    ∀ c ∈ classes lab (node X l r), c.1 = X → c = (X, users lab X (node X l r)) := by
  have hXl : ¬ l.HasNode X := not_hasNode_of_decided g.1.2.2.2.1 (by simp)
  have hXr : ¬ r.HasNode X := not_hasNode_of_decided g.1.2.2.2.2 (by simp)
  intro c hc hcX
  rcases mem_classes_node.mp hc with h | h | h
  · exact h
  · exact (hXl (hcX ▸ hasNode_of_mem_classes h)).elim
  · exact (hXr (hcX ▸ hasNode_of_mem_classes h)).elim

/-- In the last rule `X`, a vertex lying in the left (right) conjunct comes from the left
(right) premise. -/
lemma premise_of_inSide {e : Dec} {X : Pos} {l r : Tree ι} (g : Good isAnd lab e (node X l r))
    {w : ι × Bool} {b : Bool} (hw : w.1 ∈ (node X l r).leafSet) (hs : InSide X b (posOf lab w)) :
    (b = false → w.1 ∈ l.leafSet) ∧ (b = true → w.1 ∈ r.leafSet) := by
  have hX : isAnd X := g.1.1
  rcases hw with hl | hr
  · have := dir_of_decided (b := false) hX g.1.2.2.2.1 (by simp) w.1 hl (posOf lab w)
      (posOf_cases w) hs.1
    rw [hs.2.2] at this
    subst this
    exact ⟨fun _ => hl, fun h => absurd h (by decide)⟩
  · have := dir_of_decided (b := true) hX g.1.2.2.2.2 (by simp) w.1 hr (posOf lab w)
      (posOf_cases w) hs.1
    rw [hs.2.2] at this
    subst this
    exact ⟨fun h => absurd h (by decide), fun _ => hr⟩

/-- **The `R`-edges are determined by the class data**: two axiom vertices are joined iff they
are users of a common rule `X` and lie in opposite conjuncts of `X`. -/
theorem rEdge_iff : ∀ {e : Dec} {t : Tree ι}, Good isAnd lab e t → ∀ u v : ι × Bool,
    REdge lab t u v ↔ ∃ c ∈ classes lab t, u.1 ∈ c.2 ∧ v.1 ∈ c.2 ∧
      ((InSide c.1 false (posOf lab u) ∧ InSide c.1 true (posOf lab v)) ∨
        (InSide c.1 false (posOf lab v) ∧ InSide c.1 true (posOf lab u)))
  | _, leaf _, _, u, v => by simp [REdge]
  | e, node X l r, g, u, v => by
    have ihl := rEdge_iff (good_left g) u v
    have ihr := rEdge_iff (good_right g) u v
    constructor
    · rintro (h | h | ⟨hu, hv, hsu, hsv⟩ | ⟨hv, hu, hsv, hsu⟩)
      · obtain ⟨c, hc, h⟩ := ihl.mp h
        exact ⟨c, mem_classes_node.mpr (Or.inr (Or.inl hc)), h⟩
      · obtain ⟨c, hc, h⟩ := ihr.mp h
        exact ⟨c, mem_classes_node.mpr (Or.inr (Or.inr hc)), h⟩
      · exact ⟨_, mem_classes_node.mpr (Or.inl rfl), ⟨Or.inl hu, uses_of_inSide hsu⟩,
          ⟨Or.inr hv, uses_of_inSide hsv⟩, Or.inl ⟨hsu, hsv⟩⟩
      · exact ⟨_, mem_classes_node.mpr (Or.inl rfl), ⟨Or.inr hu, uses_of_inSide hsu⟩,
          ⟨Or.inl hv, uses_of_inSide hsv⟩, Or.inr ⟨hsv, hsu⟩⟩
    · rintro ⟨c, hc, hu, hv, hs⟩
      rcases mem_classes_node.mp hc with rfl | hc | hc
      · rcases hs with ⟨hsu, hsv⟩ | ⟨hsv, hsu⟩
        · exact Or.inr (Or.inr (Or.inl ⟨(premise_of_inSide g hu.1 hsu).1 rfl,
            (premise_of_inSide g hv.1 hsv).2 rfl, hsu, hsv⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨(premise_of_inSide g hv.1 hsv).1 rfl,
            (premise_of_inSide g hu.1 hsu).2 rfl, hsv, hsu⟩))
      · exact Or.inl (ihl.mpr ⟨c, hc, hu, hv, hs⟩)
      · exact Or.inr (Or.inl (ihr.mpr ⟨c, hc, hu, hv, hs⟩))

/-- Every rule of a relevant derivation has a user in each conjunct, and all its users lie
strictly inside its principal formula. -/
lemma class_witnesses : ∀ {e : Dec} {t : Tree ι}, Good isAnd lab e t → ∀ c ∈ classes lab t,
    (∃ u : ι × Bool, u.1 ∈ c.2 ∧ InSide c.1 false (posOf lab u)) ∧
    (∃ v : ι × Bool, v.1 ∈ c.2 ∧ InSide c.1 true (posOf lab v)) ∧
    (∀ i ∈ c.2, ∃ s b, InSide c.1 b (posOf lab (i, s)))
  | _, leaf _, _, c, hc => absurd hc (by simp)
  | e, node X l r, g, c, hc => by
    rcases mem_classes_node.mp hc with rfl | hc | hc
    · have hX : isAnd X := g.1.1
      have inside : ∀ i ∈ (node X l r).leafSet, ∀ s, X <+: posOf lab (i, s) →
          X ≠ posOf lab (i, s) := by
        intro i hi s _ h
        have hna := not_isAnd_of_mem_leafSet g.1 i hi
        rcases posOf_cases (lab := lab) (i, s) with hp | hp <;> rw [hp] at h
        · exact hna.1 (h ▸ hX)
        · exact hna.2 (h ▸ hX)
      obtain ⟨⟨a, ha, haX⟩, ⟨b, hb, hbX⟩, -, -⟩ := g.2.1
      obtain ⟨sa, hsa⟩ := uses_iff_posOf.mp haX
      obtain ⟨sb, hsb⟩ := uses_iff_posOf.mp hbX
      refine ⟨⟨(a, sa), ⟨Or.inl ha, haX⟩, hsa, inside a (Or.inl ha) sa hsa, ?_⟩,
        ⟨(b, sb), ⟨Or.inr hb, hbX⟩, hsb, inside b (Or.inr hb) sb hsb, ?_⟩, ?_⟩
      · exact dir_of_decided (b := false) hX g.1.2.2.2.1 (by simp) a ha _ (posOf_cases (a, sa)) hsa
      · exact dir_of_decided (b := true) hX g.1.2.2.2.2 (by simp) b hb _ (posOf_cases (b, sb)) hsb
      · intro i hi
        obtain ⟨s, hs⟩ := uses_iff_posOf.mp hi.2
        exact ⟨s, _, hs, inside i hi.1 s hs, rfl⟩
    · exact class_witnesses (good_left g) c hc
    · exact class_witnesses (good_right g) c hc

lemma getD_eq_of_prefix {Z W p : Pos} (hWp : W <+: p) (hlt : Z.length < W.length) :
    p.getD Z.length 0 = W[Z.length] := by
  rw [List.getD_eq_getElem p 0 (Nat.lt_of_lt_of_le hlt hWp.length_le)]
  exact (hWp.getElem hlt).symm

/-- Two vertices lying in opposite conjuncts determine the conjunction: it is the point where
their positions diverge. -/
lemma eq_of_inSide {X Y p q : Pos} (hX : InSide X false p ∧ InSide X true q)
    (hY : (InSide Y false p ∧ InSide Y true q) ∨ (InSide Y false q ∧ InSide Y true p)) :
    X = Y := by
  have key : ∀ {Z W : Pos}, W <+: p → W <+: q → Z.length < W.length → dir Z p = dir Z q := by
    intro Z W hWp hWq hlt
    unfold dir
    rw [getD_eq_of_prefix hWp hlt, getD_eq_of_prefix hWq hlt]
  obtain ⟨⟨hXp, -, dXp⟩, ⟨hXq, -, dXq⟩⟩ := hX
  have hYp : Y <+: p := by rcases hY with h | h; exacts [h.1.1, h.2.1]
  have hYq : Y <+: q := by rcases hY with h | h; exacts [h.2.1, h.1.1]
  rcases lt_trichotomy X.length Y.length with hlt | heq | hlt
  · have := key hYp hYq hlt
    rw [dXp, dXq] at this
    exact absurd this (by decide)
  · rw [List.prefix_iff_eq_take.mp hXp, List.prefix_iff_eq_take.mp hYp, heq]
  · have := key (Z := Y) hXp hXq hlt
    rcases hY with ⟨⟨-, -, h1⟩, ⟨-, -, h2⟩⟩ | ⟨⟨-, -, h1⟩, ⟨-, -, h2⟩⟩
    · rw [h1, h2] at this
      exact absurd this (by decide)
    · rw [h1, h2] at this
      exact absurd this (by decide)

/-- **The class data is determined by the `R`-edges.** -/
theorem classes_subset_of_rEdge {e : Dec} {t t' : Tree ι} (g : Good isAnd lab e t)
    (g' : Good isAnd lab e t') (hR : ∀ u v, REdge lab t u v ↔ REdge lab t' u v) :
    classes lab t ⊆ classes lab t' := by
  rintro ⟨X, U⟩ hc
  obtain ⟨⟨u, hu, hsu⟩, ⟨v, hv, hsv⟩, hall⟩ := class_witnesses g _ hc
  obtain ⟨⟨X', U'⟩, hc', hu', hv', hs'⟩ :=
    (rEdge_iff g' u v).mp ((hR u v).mp ((rEdge_iff g u v).mpr ⟨_, hc, hu, hv, Or.inl ⟨hsu, hsv⟩⟩))
  have hXX' : X = X' := eq_of_inSide ⟨hsu, hsv⟩ hs'
  subst hXX'
  -- users of the rule in `t` are users of the corresponding rule in `t'`, and conversely
  have transfer : ∀ {t₁ t₂ : Tree ι} {U₁ U₂ : Set ι}, Good isAnd lab e t₁ →
      Good isAnd lab e t₂ → (∀ u v, REdge lab t₁ u v → REdge lab t₂ u v) →
      (X, U₁) ∈ classes lab t₁ → (X, U₂) ∈ classes lab t₂ → u.1 ∈ U₁ → v.1 ∈ U₁ →
      u.1 ∈ U₂ → v.1 ∈ U₂ → U₁ ⊆ U₂ := by
    intro t₁ t₂ U₁ U₂ g₁ g₂ h₁₂ hc₁ hc₂ hu₁ hv₁ hu₂ hv₂ k hk
    obtain ⟨-, -, hall₁⟩ := class_witnesses g₁ _ hc₁
    obtain ⟨s, b, hsk⟩ := hall₁ k hk
    cases b
    · obtain ⟨c'', hc'', hk'', hv'', hs''⟩ := (rEdge_iff g₂ (k, s) v).mp (h₁₂ _ _
        ((rEdge_iff g₁ (k, s) v).mpr ⟨_, hc₁, hk, hv₁, Or.inl ⟨hsk, hsv⟩⟩))
      have hl'' : X = c''.1 := eq_of_inSide ⟨hsk, hsv⟩ hs''
      have := eq_of_mem_classes g₂.1 g₂.2.2 hc'' hc₂ hl''.symm ⟨v.1, hv'', hv₂⟩
      rw [this] at hk''
      exact hk''
    · obtain ⟨c'', hc'', hu'', hk'', hs''⟩ := (rEdge_iff g₂ u (k, s)).mp (h₁₂ _ _
        ((rEdge_iff g₁ u (k, s)).mpr ⟨_, hc₁, hu₁, hk, Or.inl ⟨hsu, hsk⟩⟩))
      have hl'' : X = c''.1 := eq_of_inSide ⟨hsu, hsk⟩ hs''
      have := eq_of_mem_classes g₂.1 g₂.2.2 hc'' hc₂ hl''.symm ⟨u.1, hu'', hu₂⟩
      rw [this] at hk''
      exact hk''
  have h₁ := transfer g g' (fun u v => (hR u v).mp) hc hc' hu hv hu' hv'
  have h₂ := transfer g' g (fun u v => (hR u v).mpr) hc' hc hu' hv' hu hv
  rwa [Set.Subset.antisymm h₁ h₂]

/-- **Converse of Theorem 3.4, corrected.** Two relevant derivations of the same sequent with
the same axiom instances have the same combinatorial proof if and only if they are equivalent
modulo independent rotations. -/
theorem rotEq_iff_rEdge {e : Dec} {t t' : Tree ι} (g : Good isAnd lab e t)
    (g' : Good isAnd lab e t') (hl : t.leafSet = t'.leafSet) :
    RotEq isAnd lab e t t' ↔ ∀ u v, REdge lab t u v ↔ REdge lab t' u v := by
  constructor
  · intro h u v
    obtain ⟨-, -, hc⟩ := RotEq.invariants h
    rw [rEdge_iff g, rEdge_iff g', hc]
  · intro hR
    exact rotEq_of_classes_eq g g' hl (Set.Subset.antisymm (classes_subset_of_rEdge g g' hR)
      (classes_subset_of_rEdge g' g fun u v => (hR u v).symm))

/-- **The `∧/∧` permutation of Fig. 5 never preserves the combinatorial proof of relevant
derivations**: it changes the number of `∧`-rules on each of the two formulas, and the class
data records that number. -/
theorem fig5_andAnd_changes_cp {e : Dec} {X Y : Pos} {P₁ P₂ P₃ P₄ : Tree ι}
    (g : Good isAnd lab e (node X (node Y P₁ P₂) (node Y P₃ P₄)))
    (g' : Good isAnd lab e (node Y (node X P₁ P₃) (node X P₂ P₄))) :
    ¬ ∀ u v, REdge lab (node X (node Y P₁ P₂) (node Y P₃ P₄)) u v ↔
      REdge lab (node Y (node X P₁ P₃) (node X P₂ P₄)) u v := by
  intro hR
  have hc := Set.Subset.antisymm (classes_subset_of_rEdge g g' hR)
    (classes_subset_of_rEdge g' g fun u v => (hR u v).symm)
  have h₁ : (Y, users lab Y (node Y P₁ P₂)) ∈
      classes lab (node X (node Y P₁ P₂) (node Y P₃ P₄)) :=
    mem_classes_node.mpr (Or.inr (Or.inl (mem_classes_node.mpr (Or.inl rfl))))
  have h₂ : (Y, users lab Y (node Y P₃ P₄)) ∈
      classes lab (node X (node Y P₁ P₂) (node Y P₃ P₄)) :=
    mem_classes_node.mpr (Or.inr (Or.inr (mem_classes_node.mpr (Or.inl rfl))))
  have e₁ := root_unique g' _ (hc ▸ h₁) rfl
  have e₂ := root_unique g' _ (hc ▸ h₂) rfl
  have hU : users lab Y (node Y P₁ P₂) = users lab Y (node Y P₃ P₄) :=
    (congrArg Prod.snd e₁).trans (congrArg Prod.snd e₂).symm
  obtain ⟨k, hk⟩ := users_nonempty_of_mem_classes g.2.1.2.2.1
    (mem_classes_node.mpr (Or.inl rfl) : (Y, users lab Y (node Y P₁ P₂)) ∈ classes lab _)
  have hk' : k ∈ users lab Y (node Y P₃ P₄) := hU ▸ hk
  exact Set.disjoint_left.mp g.2.2.2.2 hk.1 hk'.1

end CP

section Iso

variable {ι : Type*} {isAnd : Pos → Prop} {lab : ι → Pos × Pos}

/-- Renaming the axiom instances of a derivation. -/
def Tree.map (σ : ι → ι) : Tree ι → Tree ι
  | leaf i => leaf (σ i)
  | node X l r => node X (Tree.map σ l) (Tree.map σ r)

/-- The combinatorial proofs of `t` and `t'` are *isomorphic*: a renaming of axiom instances
that keeps their literals (hence the `B`-edges and the map to `G(Γ)`) carries the axioms and
the `R`-edges of `t` onto those of `t'`. -/
def CPIso (lab : ι → Pos × Pos) (t t' : Tree ι) : Prop :=
  ∃ σ : ι ≃ ι, (∀ i, lab (σ i) = lab i) ∧ σ '' t.leafSet = t'.leafSet ∧
    ∀ u v, REdge lab t u v ↔ REdge lab t' (σ u.1, u.2) (σ v.1, v.2)

lemma leafSet_map (σ : ι → ι) : ∀ t : Tree ι, (t.map σ).leafSet = σ '' t.leafSet
  | leaf i => by simp [Tree.map, Set.image_singleton]
  | node X l r => by simp [Tree.map, leafSet_map σ l, leafSet_map σ r, Set.image_union]

lemma wf_map (σ : ι ≃ ι) : ∀ {t : Tree ι}, (t.map σ).WF ↔ t.WF
  | leaf i => Iff.rfl
  | node X l r => by
    simp only [Tree.map, WF, wf_map σ, leafSet_map σ, Set.disjoint_image_iff σ.injective]

section Map

variable {σ : ι ≃ ι} (hσ : ∀ i, lab (σ i) = lab i)
include hσ

lemma valid_map : ∀ {e : Dec} {t : Tree ι}, Valid isAnd lab e (t.map σ) ↔ Valid isAnd lab e t
  | e, leaf i => by simp only [Tree.map, Valid, hσ]
  | e, node X l r => by simp only [Tree.map, Valid, valid_map]

lemma relevant_map : ∀ {t : Tree ι}, Relevant lab (t.map σ) ↔ Relevant lab t
  | leaf i => Iff.rfl
  | node X l r => by
    simp only [Tree.map, Relevant, leafSet_map σ, Set.mem_image, relevant_map, Uses, hσ,
      exists_exists_and_eq_and]

lemma good_map {e : Dec} {t : Tree ι} : Good isAnd lab e (t.map σ) ↔ Good isAnd lab e t := by
  simp only [Good, valid_map hσ, relevant_map hσ, wf_map σ]

lemma posOf_symm (u : ι × Bool) : posOf lab (σ.symm u.1, u.2) = posOf lab u := by
  have := hσ (σ.symm u.1)
  simp only [Equiv.apply_symm_apply] at this
  simp only [posOf, ← this]

lemma rEdge_map : ∀ (t : Tree ι) (u v : ι × Bool),
    REdge lab (t.map σ) u v ↔ REdge lab t (σ.symm u.1, u.2) (σ.symm v.1, v.2)
  | leaf i, u, v => Iff.rfl
  | node X l r, u, v => by
    have hmem : ∀ (A : Tree ι) (i : ι), i ∈ (A.map σ).leafSet ↔ σ.symm i ∈ A.leafSet := by
      intro A i
      rw [leafSet_map σ, Equiv.image_eq_preimage_symm]
      rfl
    simp only [Tree.map, REdge, rEdge_map l, rEdge_map r, hmem, posOf_symm hσ]

end Map

/-- **Converse of Theorem 3.4, corrected (isomorphism form).** Two relevant G3p derivations of
the same sequent have isomorphic combinatorial proofs if and only if, after renaming axiom
instances, they are equivalent modulo independent rotations. -/
theorem cpIso_iff_rotEq {e : Dec} {t t' : Tree ι} (g : Good isAnd lab e t)
    (g' : Good isAnd lab e t') :
    CPIso lab t t' ↔ ∃ σ : ι ≃ ι, (∀ i, lab (σ i) = lab i) ∧ RotEq isAnd lab e (t.map σ) t' := by
  constructor
  · rintro ⟨σ, hσ, hl, hR⟩
    refine ⟨σ, hσ, (rotEq_iff_rEdge ((good_map hσ).mpr g) g' (by rw [leafSet_map σ, hl])).mpr
      fun u v => ?_⟩
    rw [rEdge_map hσ, hR]
    simp
  · rintro ⟨σ, hσ, h⟩
    have gσ := (good_map hσ).mpr g
    obtain ⟨-, hl, -⟩ := RotEq.invariants h
    refine ⟨σ, hσ, by rw [← leafSet_map σ, hl], fun u v => ?_⟩
    rw [← (rotEq_iff_rEdge gσ g' hl).mp h, rEdge_map hσ]
    simp

/-- A derivation ending with `X` above two `Y`-rules has two different rules on `Y`. -/
lemma two_classes {e : Dec} {X Y : Pos} {P₁ P₂ P₃ P₄ : Tree ι}
    (g : Good isAnd lab e (node X (node Y P₁ P₂) (node Y P₃ P₄))) :
    ∃ c₁ ∈ classes lab (node X (node Y P₁ P₂) (node Y P₃ P₄)),
      ∃ c₂ ∈ classes lab (node X (node Y P₁ P₂) (node Y P₃ P₄)),
        c₁.1 = Y ∧ c₂.1 = Y ∧ c₁ ≠ c₂ := by
  refine ⟨_, mem_classes_node.mpr (Or.inr (Or.inl (mem_classes_node.mpr (Or.inl rfl)))),
    _, mem_classes_node.mpr (Or.inr (Or.inr (mem_classes_node.mpr (Or.inl rfl)))),
    rfl, rfl, fun h => ?_⟩
  have hU : users lab Y (node Y P₁ P₂) = users lab Y (node Y P₃ P₄) := congrArg Prod.snd h
  obtain ⟨k, hk⟩ := users_nonempty_of_mem_classes g.2.1.2.2.1
    (mem_classes_node.mpr (Or.inl rfl) : (Y, users lab Y (node Y P₁ P₂)) ∈ classes lab _)
  have hk' : k ∈ users lab Y (node Y P₃ P₄) := hU ▸ hk
  exact Set.disjoint_left.mp g.2.2.2.2 hk.1 hk'.1

/-- **The `∧/∧` permutation of Fig. 5 never preserves the combinatorial proof** of relevant
derivations, even up to isomorphism. -/
theorem fig5_andAnd_not_cpIso {e : Dec} {X Y : Pos} {P₁ P₂ P₃ P₄ : Tree ι}
    (g : Good isAnd lab e (node X (node Y P₁ P₂) (node Y P₃ P₄)))
    (g' : Good isAnd lab e (node Y (node X P₁ P₃) (node X P₂ P₄))) :
    ¬ CPIso lab (node X (node Y P₁ P₂) (node Y P₃ P₄)) (node Y (node X P₁ P₃) (node X P₂ P₄)) := by
  intro hiso
  obtain ⟨σ, hσ, h⟩ := (cpIso_iff_rotEq g g').mp hiso
  obtain ⟨-, -, hc⟩ := RotEq.invariants h
  have gσ := (good_map hσ).mpr g
  simp only [Tree.map] at gσ hc
  obtain ⟨c₁, h₁, c₂, h₂, hY₁, hY₂, hne⟩ := two_classes gσ
  rw [hc] at h₁ h₂
  exact hne ((root_unique g' c₁ h₁ hY₁).trans (root_unique g' c₂ h₂ hY₂).symm)

end Iso

/-! ## G3p derivations of concrete sequents -/

/-- Propositional formulas in negation normal form over atoms `ℕ` (`lit a true` is `a`,
`lit a false` is `ā`). -/
inductive Fm where
  | lit (a : ℕ) (pos : Bool)
  | and (A B : Fm)
  | or (A B : Fm)
  deriving DecidableEq

/-- The subformula of `A` at a path of child indices. -/
def Fm.sub? : Fm → Pos → Option Fm
  | A, [] => some A
  | .and A _, 0 :: p => A.sub? p
  | .and _ B, 1 :: p => B.sub? p
  | .or A _, 0 :: p => A.sub? p
  | .or _ B, 1 :: p => B.sub? p
  | _, _ => none

/-- The subformula occurrence at a position of the sequent `Γ`. -/
def subSeq (Γ : List Fm) : Pos → Option Fm
  | [] => none
  | i :: p => (Γ[i]?).bind (·.sub? p)

/-- Conjunction occurrences of `Γ`. -/
def isAndIn (Γ : List Fm) (X : Pos) : Bool :=
  match subSeq Γ X with
  | some (.and _ _) => true
  | _ => false

/-- An atomic axiom: a positive and a negative occurrence of the same atom. -/
def isAxiomIn (Γ : List Fm) (pq : Pos × Pos) : Bool :=
  match subSeq Γ pq.1, subSeq Γ pq.2 with
  | some (.lit a true), some (.lit b false) => a == b
  | _, _ => false

/-- A relevant G3p derivation of `⊢ Γ` with atomic axioms (as an `∧`-skeleton; disjunctions
are decomposed wherever needed). -/
def RelG3p {ι : Type*} (Γ : List Fm) (lab : ι → Pos × Pos) (t : Tree ι) : Prop :=
  Good (fun X => isAndIn Γ X = true) lab (fun _ => none) t ∧
    ∀ i ∈ t.leafSet, isAxiomIn Γ (lab i) = true

section Decide

variable {ι : Type*} [DecidableEq ι] (isAndB : Pos → Bool) (lab : ι → Pos × Pos)

def availB (e : Dec) (p : Pos) : Bool :=
  p.inits.all fun Y => !isAndB Y || decide (Y = p) || decide (e Y = some (dir Y p))

def validB : Dec → Tree ι → Bool
  | e, leaf i => !isAndB (lab i).1 && !isAndB (lab i).2 &&
      availB isAndB e (lab i).1 && availB isAndB e (lab i).2
  | e, node X l r => isAndB X && availB isAndB e X && decide (e X = none) &&
      validB (update e X (some false)) l && validB (update e X (some true)) r

def Tree.leafList : Tree ι → List ι
  | leaf i => [i]
  | node _ l r => leafList l ++ leafList r

def usesB (i : ι) (X : Pos) : Bool := decide (X <+: (lab i).1) || decide (X <+: (lab i).2)

def relevantB : Tree ι → Bool
  | leaf _ => true
  | node X l r => l.leafList.any (fun i => usesB lab i X) &&
      r.leafList.any (fun i => usesB lab i X) && relevantB l && relevantB r

def wfB : Tree ι → Bool
  | leaf _ => true
  | node _ l r => wfB l && wfB r && l.leafList.all fun i => decide (i ∉ r.leafList)

variable {isAndB lab}

omit [DecidableEq ι] in
lemma mem_leafList {i : ι} : ∀ {t : Tree ι}, i ∈ t.leafList ↔ i ∈ t.leafSet
  | leaf j => by simp [Tree.leafList]
  | node _ l r => by simp [Tree.leafList, mem_leafList (t := l), mem_leafList (t := r)]

omit [DecidableEq ι] in
lemma avail_of_availB {e : Dec} {p : Pos} (h : availB isAndB e p = true) :
    Avail (fun X => isAndB X = true) e p := by
  intro Y hY hYp hne
  have := List.all_eq_true.mp h Y ((List.mem_inits Y p).mpr hYp)
  simpa [hY, hne] using this

omit [DecidableEq ι] in
lemma valid_of_validB : ∀ {e : Dec} {t : Tree ι}, validB isAndB lab e t = true →
    Valid (fun X => isAndB X = true) lab e t
  | e, leaf i, h => by
    simp only [validB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨by simp [h1], by simp [h2], avail_of_availB h3, avail_of_availB h4⟩
  | e, node X l r, h => by
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨h1, avail_of_availB h2, h3, valid_of_validB h4, valid_of_validB h5⟩

omit [DecidableEq ι] in
lemma relevant_of_relevantB : ∀ {t : Tree ι}, relevantB lab t = true → Relevant lab t
  | leaf _, _ => trivial
  | node X l r, h => by
    simp only [relevantB, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨i, hi, hu⟩, ⟨j, hj, hv⟩⟩, h3⟩, h4⟩ := h
    refine ⟨⟨i, mem_leafList.mp hi, ?_⟩, ⟨j, mem_leafList.mp hj, ?_⟩,
      relevant_of_relevantB h3, relevant_of_relevantB h4⟩
    · simpa [usesB, Uses] using hu
    · simpa [usesB, Uses] using hv

lemma wf_of_wfB : ∀ {t : Tree ι}, wfB t = true → t.WF
  | leaf _, _ => trivial
  | node _ l r, h => by
    simp only [wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨wf_of_wfB h1, wf_of_wfB h2, Set.disjoint_left.mpr fun i hi hi' =>
      h3 i (mem_leafList.mpr hi) (mem_leafList.mpr hi')⟩

lemma good_of_bool {e : Dec} {t : Tree ι}
    (h : (validB isAndB lab e t && relevantB lab t && wfB t) = true) :
    Good (fun X => isAndB X = true) lab e t := by
  simp only [Bool.and_eq_true] at h
  exact ⟨valid_of_validB h.1.1, relevant_of_relevantB h.1.2, wf_of_wfB h.2⟩

end Decide

/-! ## Theorem 3.4 fails for the `∧/∧` permutation: a concrete instance -/

section Medial

/-- `⊢ a ∧ b, c ∧ d, ā ∧ c̄, ā ∧ d̄, b̄ ∧ c̄, b̄ ∧ d̄` (atoms `a, b, c, d` are `0, 1, 2, 3`). -/
def medialSeq : List Fm :=
  [.and (.lit 0 true) (.lit 1 true), .and (.lit 2 true) (.lit 3 true),
   .and (.lit 0 false) (.lit 2 false), .and (.lit 0 false) (.lit 3 false),
   .and (.lit 1 false) (.lit 2 false), .and (.lit 1 false) (.lit 3 false)]

/-- The eight axiom instances: `a ā`, `c c̄` (proving `⊢ a, c, …` from `ā ∧ c̄`), `a ā`, `d d̄`,
`b b̄`, `c c̄`, `b b̄`, `d d̄`. -/
def medialLab : Fin 8 → Pos × Pos :=
  ![([0, 0], [2, 0]), ([1, 0], [2, 1]), ([0, 0], [3, 0]), ([1, 1], [3, 1]),
    ([0, 1], [4, 0]), ([1, 0], [4, 1]), ([0, 1], [5, 0]), ([1, 1], [5, 1])]

/-- Proofs of `⊢ a, c, Γ`, `⊢ a, d, Γ`, `⊢ b, c, Γ`, `⊢ b, d, Γ`. -/
def Pac : Tree (Fin 8) := .node [2] (.leaf 0) (.leaf 1)
def Pad : Tree (Fin 8) := .node [3] (.leaf 2) (.leaf 3)
def Pbc : Tree (Fin 8) := .node [4] (.leaf 4) (.leaf 5)
def Pbd : Tree (Fin 8) := .node [5] (.leaf 6) (.leaf 7)

/-- Decompose `a ∧ b` first, then `c ∧ d` in each premise. -/
def medial₁ : Tree (Fin 8) := .node [0] (.node [1] Pac Pad) (.node [1] Pbc Pbd)
/-- Decompose `c ∧ d` first, then `a ∧ b` in each premise: Fig. 5's `∧/∧` permutation of
`medial₁`. -/
def medial₂ : Tree (Fin 8) := .node [1] (.node [0] Pac Pbc) (.node [0] Pad Pbd)

lemma medial_axioms : ∀ i, isAxiomIn medialSeq (medialLab i) = true := by decide

/-- **Counterexample to Theorem 3.4.** Two relevant G3p derivations of the same sequent,
related by the `∧/∧` permutation of Fig. 5, whose combinatorial proofs are not isomorphic. -/
theorem medial_counterexample :
    RelG3p medialSeq medialLab medial₁ ∧ RelG3p medialSeq medialLab medial₂ ∧
      ¬ CPIso medialLab medial₁ medial₂ := by
  have g₁ : Good (fun X => isAndIn medialSeq X = true) medialLab (fun _ => none) medial₁ :=
    good_of_bool (by decide)
  have g₂ : Good (fun X => isAndIn medialSeq X = true) medialLab (fun _ => none) medial₂ :=
    good_of_bool (by decide)
  exact ⟨⟨g₁, fun i _ => medial_axioms i⟩, ⟨g₂, fun i _ => medial_axioms i⟩,
    fig5_andAnd_not_cpIso g₁ g₂⟩

end Medial

/-! ## The converse fails for the permutations of Fig. 5: a concrete instance -/

section Fig5

variable {ι : Type*}

/-- One `∧/∧` permutation of Fig. 5 (the paper's only permutation of two `∧`-rules), anywhere in
a derivation.  (`∨`-rules are invisible in `∧`-skeletons, so the other permutations of Fig. 5
act trivially.) -/
inductive Fig5Step : Tree ι → Tree ι → Prop
  | top (X Y : Pos) (P₁ P₂ P₃ P₄ : Tree ι) :
      Fig5Step (node X (node Y P₁ P₂) (node Y P₃ P₄)) (node Y (node X P₁ P₃) (node X P₂ P₄))
  | left {X : Pos} {l l' r : Tree ι} : Fig5Step l l' → Fig5Step (node X l r) (node X l' r)
  | right {X : Pos} {l r r' : Tree ι} : Fig5Step r r' → Fig5Step (node X l r) (node X l r')

lemma not_fig5Step_of_leaf {i : ι} {t : Tree ι} : ¬ Fig5Step (leaf i) t := by
  rintro ⟨⟩

lemma not_fig5Step_to_leaf {i : ι} {t : Tree ι} : ¬ Fig5Step t (leaf i) := by
  rintro ⟨⟩

/-- A derivation with no `∧/∧` redex in either direction is alone in its Fig. 5 class. -/
lemma eq_of_fig5Eq_of_isolated {t t' : Tree ι}
    (hiso : ∀ s, ¬ Fig5Step t s ∧ ¬ Fig5Step s t) (h : Relation.EqvGen Fig5Step t t') :
    t' = t := by
  have key : ∀ a b, Relation.EqvGen Fig5Step a b → (a = t ↔ b = t) := by
    intro a b hab
    induction hab with
    | rel a b hs =>
      constructor
      · intro ha
        rw [ha] at hs
        exact ((hiso b).1 hs).elim
      · intro hb
        rw [hb] at hs
        exact ((hiso a).2 hs).elim
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key t t' h).mp rfl

end Fig5

section RotationExample

/-- `⊢ x ∧ y, x̄ ∧ (a ∨ ā), ȳ` (atoms `x, y, a` are `0, 1, 2`). -/
def rotSeq : List Fm :=
  [.and (.lit 0 true) (.lit 1 true), .and (.lit 0 false) (.or (.lit 2 true) (.lit 2 false)),
   .lit 1 false]

/-- The axioms `x x̄`, `a ā`, `y ȳ`. -/
def rotLab : Fin 3 → Pos × Pos := ![([0, 0], [1, 0]), ([1, 1, 0], [1, 1, 1]), ([0, 1], [2])]

/-- Decompose `x ∧ y`, then `x̄ ∧ (a ∨ ā)` in the left premise. -/
def rotEx₁ : Tree (Fin 3) := .node [0] (.node [1] (.leaf 0) (.leaf 1)) (.leaf 2)
/-- Decompose `x̄ ∧ (a ∨ ā)`, then `x ∧ y` in the left premise. -/
def rotEx₂ : Tree (Fin 3) := .node [1] (.node [0] (.leaf 0) (.leaf 2)) (.leaf 1)

lemma rotEx₁_isolated (s : Tree (Fin 3)) : ¬ Fig5Step rotEx₁ s ∧ ¬ Fig5Step s rotEx₁ := by
  unfold rotEx₁
  constructor
  · intro h
    rcases h with _ | ⟨h⟩ | ⟨h⟩
    · rcases h with _ | ⟨h⟩ | ⟨h⟩
      · exact not_fig5Step_of_leaf h
      · exact not_fig5Step_of_leaf h
    · exact not_fig5Step_of_leaf h
  · intro h
    rcases h with _ | ⟨h⟩ | ⟨h⟩
    · rcases h with _ | ⟨h⟩ | ⟨h⟩
      · exact not_fig5Step_to_leaf h
      · exact not_fig5Step_to_leaf h
    · exact not_fig5Step_to_leaf h

/-- **The literal converse of Theorem 3.4 is false, even for relevant derivations.** Two
relevant G3p derivations of the same sequent have isomorphic combinatorial proofs (they differ
by one independent rotation), but they are not related by the permutations of Fig. 5. -/
theorem rotation_example :
    RelG3p rotSeq rotLab rotEx₁ ∧ RelG3p rotSeq rotLab rotEx₂ ∧
      CPIso rotLab rotEx₁ rotEx₂ ∧ ¬ Relation.EqvGen Fig5Step rotEx₁ rotEx₂ := by
  have g₁ : Good (fun X => isAndIn rotSeq X = true) rotLab (fun _ => none) rotEx₁ :=
    good_of_bool (by decide)
  have g₂ : Good (fun X => isAndIn rotSeq X = true) rotLab (fun _ => none) rotEx₂ :=
    good_of_bool (by decide)
  have hax : ∀ i, isAxiomIn rotSeq (rotLab i) = true := by decide
  refine ⟨⟨g₁, fun i _ => hax i⟩, ⟨g₂, fun i _ => hax i⟩,
    (cpIso_iff_rotEq g₁ g₂).mpr ⟨Equiv.refl _, fun _ => rfl, ?_⟩, fun h => ?_⟩
  · exact .rel _ _ (.top (.ll [1] [0] (.leaf 0) (.leaf 1) (.leaf 2)) g₁ g₂)
  · have := eq_of_fig5Eq_of_isolated rotEx₁_isolated h
    simp [rotEx₁, rotEx₂] at this

end RotationExample

end PWS.Converse
