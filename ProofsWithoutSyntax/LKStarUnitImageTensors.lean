import ProofsWithoutSyntax.LKStarUnitImageTest

/-! G7c. The component sum on raw unit trees. -/

noncomputable section

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Image

variable {ι : Type} {A : Formula}

def tensorCount : (A : Formula) → Tree ι A → ℕ
  | .lit .., _ | .top, _ => 0
  | .bot, u => nomatch u
  | .disj A _, .left l => tensorCount A l
  | .disj _ B, .right r => tensorCount B r
  | .disj A B, .both l r => tensorCount A l + tensorCount B r
  | .conj A B, s => (s.terms.map fun w =>
      1 + (tensorCount A w.1 + tensorCount B w.2)).sum

variable [Finite ι] {H : SimpleGraph (Token ι)} {g k : Graph ι}

/-- Every tensor witness contributes one induced component at its
occurrence. A merge adds their counts at every depth. -/
theorem count_extract {t : Tree ι A} (p : Piece H (extract A t)) :
    localJoins H (shape A) (recs (extract A t)) = tensorCount A t := by
  induction A with
  | lit | top => rfl
  | bot => exact Empty.elim t
  | disj A B ih ik =>
    cases t with
    | left a =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) closed_empty).mp p
      rw [shape,localJoins,down_left,down_right,ih l.left,count_empty,Nat.add_zero,tensorCount]
    | right b =>
      rw [extract] at p ⊢
      have l := (piece_fork closed_empty (extract_closed B b)).mp p
      rw [shape,localJoins,down_left,down_right,ik l.right,count_empty,Nat.zero_add,tensorCount]
    | both a b =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) (extract_closed B b)).mp p
      rw [shape,localJoins,down_left,down_right,ih l.left,ik l.right,tensorCount]
  | conj A B ih ik =>
    rw [extract] at p ⊢
    rw [tensorCount,shape]
    refine count_collect (α := Tree ι A × Tree ι B)
      (fun w => (extract_closed A w.1).fork (extract_closed B w.2) true) _ ?_ p
    rintro ⟨a,b⟩ h
    have q := (piece_fork (extract_closed A a) (extract_closed B b)).mp h
    rw [count_tensor q (extract_nonempty A a) (extract_nonempty B b),ih q.left,ik q.right]

end PWS.LKStar.Units.Image
