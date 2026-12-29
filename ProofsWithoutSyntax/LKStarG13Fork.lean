import ProofsWithoutSyntax.LKStarUnitECompoundFrame
import ProofsWithoutSyntax.LKStarUnitImageReject
import Mathlib.Tactic.FinCases

/-!
# G13 I: a small proof with ⊤ that fails the join test

The conclusion is (⊤ ∧ ⊤) ∧ ⊤. One vertex over the first ⊤ is joined to two over the second and two
over the third, and these four form two edges. The vertices over ⊤ ∧ ⊤ and those over the last ⊤ lie
in one component and are not completely joined.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Fork

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals target target_here row hit_row shape FG JoinOK)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound (Frame Target)
open PWS.LKStar.Image (Test hit down)

variable {Γ : ASeq} {w : Addr}

/-- (⊤ ∧ ⊤) ∧ ⊤ -/
abbrev form : Formula := .conj (.conj .top .top) .top

def edge (x y : Fin 5) : Bool :=
  ([(0,1),(0,2),(0,3),(0,4),(1,3),(2,4)] : List (Fin 5 × Fin 5)).contains (x,y)

def graph : SimpleGraph (Fin 5) where
  Adj x y := edge x y = true ∨ edge y x = true
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by decide⟩

lemma graph_adj (x y : Fin 5) : graph.Adj x y ↔ (edge x y = true ∨ edge y x = true) := Iff.rfl

def leaf : Fin 5 → (FG form).V
  | 0 => .inl (.inl ())
  | 1 => .inl (.inr ())
  | 2 => .inl (.inr ())
  | 3 => .inr ()
  | 4 => .inr ()

lemma leaf_hom {x y : Fin 5} (h : graph.Adj x y) : (FG form).G.Adj (leaf x) (leaf y) := by
  rw [graph_adj] at h
  fin_cases x <;> fin_cases y <;> first
    | exact trivial
    | exact absurd h (by decide)

lemma leaf_lift (x : Fin 5) (v : (FG form).V) (h : (FG form).G.Adj (leaf x) v) :
    ∃ y, graph.Adj x y ∧ ¬ (FG form).G.Adj (leaf y) v := by
  simp only [graph_adj]
  fin_cases x <;> rcases v with (v|v)|v <;> first
    | exact h.elim
    | exact ⟨0,by decide,fun h => h⟩
    | exact ⟨1,by decide,fun h => h⟩
    | exact ⟨2,by decide,fun h => h⟩
    | exact ⟨3,by decide,fun h => h⟩
    | exact ⟨4,by decide,fun h => h⟩

lemma cograph : IsCograph graph := by
  refine isCograph_iff.mpr ⟨⟨0⟩,?_⟩
  have key : ∀ u v w x : Fin 5, ¬ ((edge u v = true ∨ edge v u = true) ∧
      (edge v w = true ∨ edge w v = true) ∧ (edge w x = true ∨ edge x w = true) ∧
      ¬ (edge u w = true ∨ edge w u = true) ∧ ¬ (edge u x = true ∨ edge x u = true) ∧
      ¬ (edge v x = true ∨ edge x v = true)) := by decide +kernel
  exact key

/-- The proof, at any root with this formula. -/
def proof (h : Γ w = some form) : Annals Γ where
  W := Fin 5
  C := graph
  colouring := Image.Examples.discrete _
  h x := ⟨w,form,h,leaf x⟩
  isCograph := cograph
  isColouring := by
    intro x y e
    change x = y at e
    subst y
    exact graph.irrefl
  isNice := by
    constructor
    · intro v
      rw [Image.Examples.singleton_eq,Set.ncard_singleton]
      decide
    · rintro U u ⟨⟨x,m⟩,_⟩
      have bad := (u x m).1
      rw [Image.Examples.singleton_eq,Set.ncard_singleton] at bad
      contradiction
  isSkewFibration := by
    refine ⟨fun x y e => target_here.mpr (leaf_hom e),?_⟩
    rintro x ⟨z,A,k,v⟩ e
    have : z = w := by cases e; rfl
    subst this
    obtain rfl := Option.some.inj (h.symm.trans k)
    obtain ⟨y,a,b⟩ := leaf_lift x v (target_here.mp e)
    exact ⟨y,a,mt target_here.mp b⟩
  axiomatic := fun x => .inl ⟨x,Image.Examples.singleton_eq x,by fin_cases x <;> rfl⟩

/-- **It fails the join test at its root.** -/
theorem fails (h : Γ w = some form) : ¬ JoinOK (proof h) := by
  intro t
  have t : Test graph (shape form) (row (proof h).h w) := t w form h
  have all (x : Fin 5) : x ∈ hit (row (proof h).h w) := hit_row.mpr rfl
  have far := t.1.full 1 ⟨[true],rfl,rfl⟩ 4 ⟨[],rfl,rfl⟩ fun S c m =>
    c (all 0) (all 4) ((graph_adj 0 4).mpr (by decide)) (c (all 1) (all 0) ((graph_adj 1 0).mpr (by decide)) m)
  exact absurd ((graph_adj 1 4).mp far) (by decide)

/-! ## A cut with this proof on both sides and in the conclusion -/

def left : ASeq := fun z => if z = [0] then some form else none
def right : ASeq := fun z => if z = [0] then some form.dual else if z = [1] then some form else none
def after : ASeq := fun z => if z = [1] then some form else none

lemma left_live {z : Addr} (h : left z ≠ none) : z = [0] := by
  by_contra n; exact h (ite_eq_right n)

lemma right_live {z : Addr} (h : right z ≠ none) : z = [0] ∨ z = [1] := by
  by_contra n
  push Not at n
  exact h (by simp [right,n.1,n.2])

lemma after_live {z : Addr} (h : after z ≠ none) : z = [1] := by
  by_contra n; exact h (ite_eq_right n)

lemma frame : Frame left right after [0] [0] form where
  first := rfl
  second := rfl
  left n k := (n (left_live k)).elim
  right n k := by obtain rfl := (right_live k).resolve_left n; rfl
  apart n k _ _ := n (left_live k)
  cover k := by obtain rfl := after_live k; exact .inr ⟨by decide,by decide +kernel⟩

lemma left_target : Target left :=
  ⟨fun _ _ a b _ => (left_live a).trans (left_live b).symm,
    (Set.finite_singleton [0]).subset fun _ h => left_live h⟩

lemma right_target : Target right := by
  refine ⟨fun y z a b s => ?_,(Set.toFinite {[0],[1]}).subset fun _ h => right_live h⟩
  rcases right_live a with rfl|rfl <;> rcases right_live b with rfl|rfl <;>
    first | rfl | exact absurd s (by decide)

lemma after_incomp : Perm.Incomp after :=
  fun _ _ a b _ => (after_live a).trans (after_live b).symm

end PWS.LKStar.Units.Structural.G13.Fork
