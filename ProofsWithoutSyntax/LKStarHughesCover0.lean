import ProofsWithoutSyntax.LKStarHughesWhole

/-!
# The cuts with the formula p ∨ ¬p

The kernel compares all possible inputs with the listed ones.
-/

namespace PWS.LKStar.Hughes.Sample

open PWS.LKStar.Formula
open Eval

set_option maxRecDepth 100000

/-- All small cuts with the cut formula p ∨ ¬p are listed. -/
theorem whole_first : complete groups (disj (lit 0 false) (lit 0 true)) = true := by decide +kernel

/-- The groups with fewer than 100 right inputs. -/
theorem tidy_small : every tidy (groups.filter fun g => g.2.2.length < 100) = true := by
  decide +kernel

end PWS.LKStar.Hughes.Sample
