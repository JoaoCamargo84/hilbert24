import ProofsWithoutSyntax.LKStarGentzenProgram

/-! The pending edge names of a cut-tree assembly. Bodies occur only
inside a phase. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Gentzen

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Perm (Addr ASeq Val)
open Compound Cell

open Weak.Full (FPT FProves FGood)


namespace Schedule

variable {E : Type} {e d : E} {es fs l : List E}
  {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {x y z : Term E Γ} {p q : Term E Δ}

def pending : {Γ : ASeq} → Term E Γ → List E
  | _,.leaf _ => []
  | _,.body .. => []
  | _,.cut e _ _ x y => e :: (pending x ++ pending y)

lemma Act.pending_perm (h : Act e x y) : (pending x).Perm (e::pending y) := by
  induction h with
  | here => exact .refl _
  | @left _ _ _ _ _ _ d _ _ x y p _ i =>
    simp only [pending]
    exact ((i.append_right _).cons d).trans (List.Perm.swap ..)
  | @right _ _ _ _ _ _ d _ _ p x y _ i =>
    simp only [pending]
    exact (((i.append_left _).trans List.perm_middle).cons d).trans (List.Perm.swap ..)

theorem Program.pending_perm (h : Program x es y) : (pending x).Perm (es ++ pending y) := by
  induction h with
  | nil => exact .refl _
  | cons k _ i => exact k.pending_perm.trans (i.cons _)

theorem Program.all_edges {p : Paper Γ} (h : Program x es (.leaf p)) :
    (pending x).Perm es ∧ x.cuts = es.length := by
  have a := h.pending_perm
  have b := h.count
  simp only [pending,List.append_nil] at a
  simp only [Term.cuts,zero_add] at b
  exact ⟨a,b.symm⟩

end Schedule

end PWS.LKStar.Gentzen
