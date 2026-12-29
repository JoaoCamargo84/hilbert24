import ProofsWithoutSyntax.LKStarHughesWhole

/-!
# The cuts with another formula

The kernel compares all possible inputs with the listed ones.
-/

namespace PWS.LKStar.Hughes.Sample

open PWS.LKStar.Formula
open Eval

set_option maxRecDepth 100000

/-- All small cuts with the cut formula ¬p ∨ p are listed. -/
theorem whole_second : complete groups (disj (lit 0 true) (lit 0 false)) = true := by decide +kernel

theorem whole_equal : every (complete groups)
    [disj (lit 0 false) (lit 0 false),disj (lit 0 true) (lit 0 true)] = true := by decide +kernel

/-- All small cuts whose cut formula has more than two leaves are listed. -/
theorem whole_rest : every (complete groups) (sift (fun A => cond (Nat.beq (span A) 2) false true)
    (Eval.spread (shallow 1) fun B => each (disj B) (shallow 1))) = true := by decide +kernel

/-- The groups with at least 100 right inputs. -/
theorem tidy_large : every tidy (groups.filter fun g => ¬ g.2.2.length < 100) = true := by
  decide +kernel

end PWS.LKStar.Hughes.Sample
