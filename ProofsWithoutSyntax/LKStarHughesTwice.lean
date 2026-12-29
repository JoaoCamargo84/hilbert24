import ProofsWithoutSyntax.LKStarHughesContext

/-!
# Early collection and Mix

The cut formula is p ∨ ¬p and the left proof is its axiom. The right proof links the
leaf ¬p of the cut formula to both conjuncts of p ∧ p, and its leaf p to ¬p. Both
proofs are Mix-free. Garbage is collected before every step, and still some
results have one Mix rule and some have two.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes.Examples

open PWS.LKStar.Formula
open Perm (Addr)
open Image (Annals)
open Atomic (StrongAt)
open Linking

/-- p ∧ p -/
abbrev A₇ : Formula := conj (lit 0 false) (lit 0 false)

/-- Link a joins the leaf ¬p of the cut formula to the conjunct a of p ∧ p, and link
none joins its leaf p to ¬p. -/
def T₇ : Table (Option Bool) where
  loc
    | (some a,b) => if b then ([1],[false]) else ([2],[a])
    | (none,b) => if b then ([3],[]) else ([1],[true])
  adj
    | (some a,b),(some f,c) => a != f && !b && !c
    | (some _,b),(none,c) => b && !c
    | (none,c),(some _,b) => b && !c
    | (none,_),(none,_) => false

lemma T₇_fits : T₇.Fits (form A₇) (fun _ => 0) (fun k => k.elim 0 fun _ => 1) where
  leaf := by rintro ⟨_|_|_,_|_⟩ <;> rfl
  symm := by decide
  hom := by decide
  p4 := by decide
  col := by decide
  nice := by decide

lemma T₇_form : ∀ u, user A₇ (T₇.loc u).1 = some (form A₇ (T₇.loc u).1) := by
  intro u
  exact ite_eq_left (by revert u; decide)

def forked : Linking (user A₇) := Table.linking T₇_fits T₇_form

lemma T₇_live : ∀ k, ¬ T₇.Bad (form A₇) (fun _ => True) k := by decide

lemma forked_lifts : forked.Lifts Set.univ :=
  (Table.linking_shows T₇_fits T₇_form).lifts user_forms T₇_live

/-- The proof that uses a leaf of the cut formula twice. -/
def Q₇ : Annals (user A₇) := forked.proof ⟨(none : Option Bool)⟩ forked_lifts

lemma Q₇_shows : (ofAnnals Q₇).Shows T₇ :=
  (Table.linking_shows T₇_fits T₇_form).iso (ofAnnals_proof forked _ forked_lifts).symm

lemma Q₇_meets : Meets Q₇ [1] := (ofAnnals_reaches Q₇ [1]).mp
  ((ofAnnals_proof forked _ forked_lifts).reaches.mpr ⟨(none,false),trivial,rfl⟩)

/-! ## The tables of two runs

After the compound step the cut at ¬p comes first, and its two links with ¬p are
the hosts. The two runs differ in the last step.
-/

def V₀ : Table (Unit ⊕ Option Bool) := T₅.encode T₇ [0] [1] [4]

def V₁ : Table (Unit ⊕ Option Bool) where
  loc
    | (.inl _,s) => (child [4] s,[false])
    | (.inr (some a),s) => if s then (child [4] false,[true]) else ([2],[a])
    | (.inr none,s) => if s then ([3],[]) else (child [4] true,[true])
  adj
    | (.inl _,s),(.inr (some _),t) => !s && t
    | (.inr (some _),t),(.inl _,s) => !s && t
    | (.inl _,s),(.inr none,t) => s && !t
    | (.inr none,t),(.inl _,s) => s && !t
    | (.inr (some a),s),(.inr (some b),t) => a != b && !s && !t
    | _,_ => false

def first₇ : Unit ⊕ Option Bool → (Unit ⊕ Option Bool) × Option Bool
  | .inl _ => (.inl (),none)
  | .inr (some a) => (.inr (some a),some false)
  | .inr none => (.inr none,some true)

/-- Both links with ¬p have a copy of the axiom, with false, and of the last link, with
true. -/
def V₂ : Table (Bool × Bool) where
  loc
    | ((a,false),s) => if s then (child [4] true,[false]) else ([2],[a])
    | ((_,true),s) => if s then ([3],[]) else (child [4] true,[true])
  adj
    | ((a,false),s),((b,false),t) => a != b && !s && !t
    | ((a,false),s),((b,true),t) => a == b && s && !t
    | ((b,true),t),((a,false),s) => a == b && s && !t
    | ((_,true),_),((_,true),_) => false

def second₇ : Bool × Bool → (Unit ⊕ Option Bool) ⊕ (Unit ⊕ Option Bool) × (Unit ⊕ Option Bool)
  | (a,false) => .inr (.inr (some a),.inl ())
  | (a,true) => .inr (.inr (some a),.inr none)

/-- Two links at each conjunct of p ∧ p. With side = false every link of one conjunct
meets every link of the other, with side = true just one of them. -/
def V₃ (side : Bool) : Table (Bool × Bool) where
  loc := fun u => if u.2 then ([3],[]) else ([2],[u.1.1])
  adj := fun u v => u.1.1 != v.1.1 && (!side || u.1.2 == v.1.2) && !u.2 && !v.2

def third₇ (side : Bool) (k : Bool × Bool) : (Bool × Bool) ⊕ (Bool × Bool) × (Bool × Bool) :=
  if side then .inr ((k.2,true),(k.1,false)) else .inr ((k.1,false),(k.2,true))

lemma trim₁ : (V₀.compound [4]).Clean (form A₇) (V₀.Part [4] false) first₇ [] := by decide

lemma equal₁ : ((V₀.compound [4]).pick first₇).Same V₁ := by decide

set_option synthInstance.maxSize 512 in
lemma trim₂ : (V₁.literal (child [4] false)).Clean (form A₇) (V₁.Slot (child [4] false) true)
    second₇ [.inl (.inr none)] := by decide

lemma equal₂ : ((V₁.literal (child [4] false)).pick second₇).Same V₂ := by decide

lemma trim₃ : ∀ side : Bool, (V₂.literal (child [4] true)).Clean (form A₇)
    (V₂.Slot (child [4] true) (cond side (!true) true)) (third₇ side) [] := by decide

lemma equal₃ : ∀ side : Bool,
    ((V₂.literal (child [4] true)).pick (third₇ side)).Same (V₃ side) := by decide

/-- Both tables belong to results with early collection. -/
theorem early₇ (side : Bool) : ∃ Z, EliminateEarly (cut₆ A₇) P₅ Q₇ Z ∧
    (ofAnnals Z).Shows (V₃ side) := by
  have h : Hub (form A₇) {[4]} V₀ (start (cut₆ A₇) (clear₆ A₇) (ofAnnals P₅) (ofAnnals Q₇)) :=
    Hub.start _ P₅_shows Q₇_shows (iff_of_true P₅_meets Q₇_meets) joined_forms rfl
  obtain ⟨_,r,h⟩ := h.choose_or (start_ok _) (Finset.mem_singleton_self _) rfl rfl rfl
    (fun d m n => (n (Finset.mem_singleton.mp m)).elim) trim₁
  have h : Hub (form A₇) halves V₁ _ := h.same equal₁
  obtain ⟨_,r',h⟩ := h.choose_literal (Finset.mem_insert_self _ _) form_child true trim₂
  have h : Hub (form A₇) {child [4] true} V₂ _ := halves_erase ▸ h.same equal₂
  obtain ⟨_,r'',h⟩ := h.choose_literal (Finset.mem_singleton_self _) form_child side (trim₃ side)
  have h : Hub (form A₇) ∅ (V₃ side) _ :=
    Finset.erase_singleton (child [4] true) ▸ h.same (equal₃ side)
  obtain ⟨Z,e,s⟩ := h.result ((r.trans r').trans r'') (start_ok _) (start_lax _ _ _) (start_rest _)
  exact ⟨Z,(eliminateEarly_iff _).mpr e,s⟩

/-! ## Mix rules -/

/-- One end of every component of Q₇. -/
def ends₇ (z : Addr) (_ : Path) : List (Token (Option Bool)) :=
  if z = [1] then [(none,false)] else [(some false,false)]

lemma T₇_grouped : ∀ z ∈ ({[1],[2],[3]} : Finset Addr),
    T₇.Grouped z (ends₇ z) (form A₇ z) [] ∧ ∃ u, (T₇.loc u).1 = z := by decide

lemma Q₇_free : StrongAt Q₇ 0 := (user_strong Q₇_shows ends₇ T₇_grouped 0).mpr (by decide)

/-- One component of the result with side = false, and two with side = true. -/
def endsV (side : Bool) (_ : Addr) (_ : Path) : List (Token (Bool × Bool)) :=
  if side then [((false,false),false),((false,true),false)] else [((false,false),false)]

lemma V₃_grouped : ∀ side : Bool, ∀ z ∈ ({[2],[3]} : Finset Addr),
    (V₃ side).Grouped z (endsV side z) (form A₇ z) [] ∧ ∃ u, ((V₃ side).loc u).1 = z := by decide

lemma V₃_groups : ∀ side : Bool, ∑ z ∈ ({[2],[3]} : Finset Addr),
    groups (endsV side z) (form A₇ z) [] = cond side 2 1 := by decide

/-- Early collection can leave the Mix-free fragment. Neither proof needs a Mix rule,
but one result with four links has exactly one Mix rule and another exactly two. -/
theorem twice : StrongAt P₅ 0 ∧ StrongAt Q₇ 0 ∧
    (∃ Z, EliminateEarly (cut₆ A₇) P₅ Q₇ Z ∧ ∀ k, StrongAt Z k ↔ k = 1) ∧
      ∃ Z, EliminateEarly (cut₆ A₇) P₅ Q₇ Z ∧ ∀ k, StrongAt Z k ↔ k = 2 := by
  have mix (side : Bool) : ∃ Z, EliminateEarly (cut₆ A₇) P₅ Q₇ Z ∧
      ∀ k, StrongAt Z k ↔ k = cond side 1 2 := by
    obtain ⟨Z,h,s⟩ := early₇ side
    refine ⟨Z,h,fun k => (joined_strong s (endsV side) (V₃_grouped side) k).trans ?_⟩
    have n : Fintype.card (Bool × Bool) = 4 := rfl
    rw [n,V₃_groups]
    cases side
    · change 4 = 1 + 1 + k ↔ k = 2; omega
    · change 4 = 1 + 2 + k ↔ k = 1; omega
  exact ⟨P₅_free,Q₇_free,mix true,mix false⟩

end PWS.LKStar.Hughes.Examples
