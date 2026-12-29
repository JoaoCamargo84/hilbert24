import ProofsWithoutSyntax.LKStarG11CutAll
import ProofsWithoutSyntax.LKStarG11CutSmall
import ProofsWithoutSyntax.LKStarG11CutCensusM0

/-!
# The contexts of small proofs

The kernel goes through all contexts with three links. Every context that has a table is a
row of the list.

The import of a census module is not used. It keeps `lake build` from running more than two of the
large evaluations at once, each of which needs about 5 GB.
-/

namespace PWS.LKStar.Hughes.Small

open Eval

set_option maxRecDepth 100000

theorem walk_0 : stroll 3 (((boards 3).drop 0).take 1100) (rows3.drop 0) = true := by
  decide +kernel

theorem walk_1 : stroll 3 (((boards 3).drop 1100).take 1100) (rows3.drop 107) = true := by
  decide +kernel

theorem walk_2 : stroll 3 (((boards 3).drop 2200).take 1100) (rows3.drop 284) = true := by
  decide +kernel

theorem walk_3 : stroll 3 (((boards 3).drop 3300).take 1100) (rows3.drop 425) = true := by
  decide +kernel

theorem walk_4 : stroll 3 (((boards 3).drop 4400).take 1100) (rows3.drop 589) = true := by
  decide +kernel

theorem walk_5 : stroll 3 (((boards 3).drop 5500).take 1100) (rows3.drop 680) = true := by
  decide +kernel

theorem walk_rest : (boards 3).drop 6600 = [] := by
  have h : Nat.ble (Eval.size (boards 3)) 6600 = true := by decide +kernel
  rw [size_eq] at h
  exact List.drop_eq_nil_of_le (Nat.le_of_ble_eq_true h)

/-- Every context with three links that has a table is listed. -/
theorem rowed_three : Rowed 3 (boards 3) rows3 := by
  have none_ : Rowed 3 ((boards 3).drop 6600) rows3 := by
    rw [walk_rest]; intro F m; cases m
  exact .part (i:=0) walk_0 (.part walk_1 (.part walk_2 (.part walk_3 (.part walk_4 (.part walk_5 none_)))))

theorem rowed_one : Rowed 1 (boards 1) rows1 := stroll_spec (by decide +kernel)
theorem rowed_two : Rowed 2 (boards 2) rows2 := stroll_spec (by decide +kernel)

end PWS.LKStar.Hughes.Small
