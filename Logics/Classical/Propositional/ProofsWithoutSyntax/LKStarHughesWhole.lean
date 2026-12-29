import ProofsWithoutSyntax.LKStarHughesFit
import ProofsWithoutSyntax.LKStarHughesCounts

/-!
# The sample as a list of groups

A group consists of a cut formula and of the left and the right inputs. The tests in this
module say that every small cut is in the sample, and that no cut occurs twice.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals strongProof)
open Perm (Addr ASeq PT)

/-- A small compound cut. Both inputs are Mix-free LK* proofs that use every leaf, over one
atom and formulas with at most two nested connectives. The cut formula is a disjunction in X,
and there are at most four links in all. -/
structure Small {Γ Δ : ASeq} (X : Annals Γ) (Y : Annals Δ) (i j : Addr) (A : Formula) : Prop where
  left : Tiny X i A
  right : Tiny Y j A.dual
  disj : ∃ B C, A = disj B C
  links : Fintype.card (ofAnnals X).ι + Fintype.card (ofAnnals Y).ι ≤ 4

namespace Sample

/-- A cut formula with its left and its right inputs. -/
abbrev Group := Formula × List PT × List PT

/-- The cuts of a group with at most four links. -/
def cutsOf (g : Group) : List Trial := g.2.1.flatMap fun x =>
  (g.2.2.filter fun y => links x + links y ≤ 4).map fun y => ⟨g.1,x,y⟩

def flipped (g : Group) : Group := (mirror g.1,g.2.1.map mirrorProof,g.2.2.map mirrorProof)

def groups : List Group := inputs ++ inputs.map flipped

lemma links_mirror (x : PT) : links (mirrorProof x) = links x := by
  induction x with
  | ax => rfl
  | un _ _ _ ih => exact ih
  | and _ _ _ i j | mix _ _ i j => exact congrArg₂ (· + ·) i j

lemma sample_eq : sample = groups.flatMap cutsOf := by
  unfold sample groups
  rw [List.flatMap_append]
  refine congrArg₂ (· ++ ·) rfl ?_
  unfold mirrored listed
  rw [List.map_flatMap,List.flatMap_map]
  refine congrArg (fun f => List.flatMap f inputs) (funext fun g => ?_)
  unfold cutsOf flipped
  rw [List.map_flatMap,List.flatMap_map]
  refine congrArg (fun f => List.flatMap f g.2.1) (funext fun x => ?_)
  rw [List.filter_map,List.map_map,List.map_map]
  refine congrArg (List.map _) (List.filter_congr fun y _ => ?_)
  simp [links_mirror]

end Sample

namespace Eval

open Sample (Group links)

/-! ## The tests -/

/-- All derivations of the group are correct, and no two of them are similar. -/
def tidy (g : Group) : Bool :=
  cond (cond (every (good 1 g.1) g.2.1) (every (good 2 g.1.dual) g.2.2) false)
    (cond (differ 1 g.2.1) (differ 2 g.2.2) false) false

/-- The derivations with n links. -/
def having (n : ℕ) (xs : List PT) : List PT := sift (fun x => Nat.beq (links x) n) xs

def void {α : Type} (l : List α) : Bool := List.casesOn l true fun _ _ => false

/-- Every small cut with the cut formula A and these numbers of links is in one of the groups. -/
def handled (I : List Group) (A : Formula) (q : ℕ × ℕ) : Bool :=
  cond (void (options 1 A 2 q.1)) true (cond (void (options 2 A.dual 2 q.2)) true
    (someOf (fun g => cond (eqv g.1 A) (cond (covered 1 A 2 q.1 (having q.1 g.2.1))
      (covered 2 A.dual 2 q.2 (having q.2 g.2.2)) false) false) I))

def complete (I : List Group) (A : Formula) : Bool := every (handled I A) [(1,2),(1,3),(2,2)]

end Eval

end PWS.LKStar.Hughes
