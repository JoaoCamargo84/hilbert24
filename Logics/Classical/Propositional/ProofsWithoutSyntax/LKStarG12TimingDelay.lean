import ProofsWithoutSyntax.LKStarG12PathDecide
import ProofsWithoutSyntax.LKStarG12Timing
import ProofsWithoutSyntax.LKStarHughesDelay

/-!
# Kernel evaluation of the input test on delay
-/

noncomputable section


namespace PWS.LKStar.G12.Fibres.Delay

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

open Hughes.Examples

def letters : List Num := [.inl (),.inr false,.inr true]

theorem letters_all : ∀ i, i ∈ letters := by decide +kernel

abbrev prop₅ := disj (lit 0 false) (lit 0 true)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

theorem no_longer (full : Bool) : Exhausted T₀ letters result [4] prop₅ full 5 := by
  cases full <;> unfold Exhausted <;> decide +kernel

local instance : Decidable (Saturates T₀ result [4] prop₅) :=
  decideSaturation letters_all clear₅ (no_longer false) (no_longer true)

theorem test : ¬ Saturates T₀ result [4] prop₅ := by decide +kernel

theorem timing : ¬ Timing cut₅ P₅ Q₅ := by
  have fin : {z | Hughes.Examples.result z ≠ none}.Finite := by
    apply ((Set.finite_singleton ([3] : Addr)).insert [2]).subset
    intro z a
    simp only [Set.mem_ofPred_eq,Hughes.Examples.result] at a
    split_ifs at a with h k
    · exact .inl h
    · exact .inr k
    · exact (a rfl).elim
  exact mt (numbering fin clear₅ start_shows).mp test

end PWS.LKStar.G12.Fibres.Delay
