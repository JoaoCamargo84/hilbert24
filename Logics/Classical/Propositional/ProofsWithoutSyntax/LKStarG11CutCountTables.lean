import ProofsWithoutSyntax.LKStarG11CutAll
import ProofsWithoutSyntax.LKStarG11CutSmall
import ProofsWithoutSyntax.LKStarG11CutCensusM1

/-!
# The derivations of small proofs

Every listed derivation is correct, no two of one row agree, and every table of a row is the
table of one of its derivations.

The import of a census module is not used. It keeps `lake build` from running more than two of the
large evaluations at once, each of which needs about 5 GB.
-/

namespace PWS.LKStar.Hughes.Small

open Eval

set_option maxRecDepth 100000

theorem full_a : every (fun g => coversAll 3 g.1 g.2) rows3a = true := by decide +kernel
theorem full_b : every (fun g => coversAll 3 g.1 g.2) rows3b = true := by decide +kernel
theorem full_c : every (fun g => coversAll 3 g.1 g.2) rows3c = true := by decide +kernel
theorem full_d : every (fun g => coversAll 3 g.1 g.2) rows3d = true := by decide +kernel
theorem full_e : every (fun g => coversAll 3 g.1 g.2) rows3e = true := by decide +kernel
theorem full_f : every (fun g => coversAll 3 g.1 g.2) rows3f = true := by decide +kernel
theorem full_g : every (fun g => coversAll 3 g.1 g.2) rows3g = true := by decide +kernel
theorem full_h : every (fun g => coversAll 3 g.1 g.2) rows3h = true := by decide +kernel
theorem full_i : every (fun g => coversAll 3 g.1 g.2) rows3i = true := by decide +kernel
theorem full_j : every (fun g => coversAll 3 g.1 g.2) rows3j = true := by decide +kernel
theorem full_k : every (fun g => coversAll 3 g.1 g.2) rows3k = true := by decide +kernel
theorem full_l : every (fun g => coversAll 3 g.1 g.2) rows3l = true := by decide +kernel

theorem tidy_a : every (tidyAll 3) rows3a = true := by decide +kernel
theorem tidy_b : every (tidyAll 3) rows3b = true := by decide +kernel
theorem tidy_c : every (tidyAll 3) rows3c = true := by decide +kernel
theorem tidy_d : every (tidyAll 3) rows3d = true := by decide +kernel
theorem tidy_e : every (tidyAll 3) rows3e = true := by decide +kernel
theorem tidy_f : every (tidyAll 3) rows3f = true := by decide +kernel
theorem tidy_g : every (tidyAll 3) rows3g = true := by decide +kernel
theorem tidy_h : every (tidyAll 3) rows3h = true := by decide +kernel
theorem tidy_i : every (tidyAll 3) rows3i = true := by decide +kernel
theorem tidy_j : every (tidyAll 3) rows3j = true := by decide +kernel
theorem tidy_k : every (tidyAll 3) rows3k = true := by decide +kernel
theorem tidy_l : every (tidyAll 3) rows3l = true := by decide +kernel

lemma every_append {α : Type} {p : α → Bool} {l m : List α} (h : every p l = true)
    (k : every p m = true) : every p (l ++ m) = true :=
  (every_eq _ _).mpr fun a i => (List.mem_append.mp i).elim ((every_eq _ _).mp h a) ((every_eq _ _).mp k a)

theorem full_three : every (fun g => coversAll 3 g.1 g.2) rows3 = true :=
  every_append full_a (every_append full_b (every_append full_c (every_append full_d (every_append full_e (every_append full_f (every_append full_g (every_append full_h (every_append full_i (every_append full_j (every_append full_k full_l))))))))))

theorem tidy_three : every (tidyAll 3) rows3 = true :=
  every_append tidy_a (every_append tidy_b (every_append tidy_c (every_append tidy_d (every_append tidy_e (every_append tidy_f (every_append tidy_g (every_append tidy_h (every_append tidy_i (every_append tidy_j (every_append tidy_k tidy_l))))))))))

theorem falling_three : falling (rows3.map fun g => value g.1) = true := by decide +kernel

theorem full_one : every (fun g => coversAll 1 g.1 g.2) rows1 = true := by decide +kernel
theorem full_two : every (fun g => coversAll 2 g.1 g.2) rows2 = true := by decide +kernel
theorem tidy_one : every (tidyAll 1) rows1 = true := by decide +kernel
theorem tidy_two : every (tidyAll 2) rows2 = true := by decide +kernel
theorem falling_one : falling (rows1.map fun g => value g.1) = true := by decide +kernel
theorem falling_two : falling (rows2.map fun g => value g.1) = true := by decide +kernel

end PWS.LKStar.Hughes.Small
