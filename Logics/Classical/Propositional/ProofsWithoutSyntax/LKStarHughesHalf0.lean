import ProofsWithoutSyntax.LKStarHughesTally

/-! # The verdicts of the 154 listed cuts -/

namespace PWS.LKStar.Hughes.Sample

lemma piece₀ : Tally (piece listed 0) 39 0 0 := Eval.tally_spec (by decide +kernel)

lemma piece₁ : Tally (piece listed 1) 36 3 0 := Eval.tally_spec (by decide +kernel)

lemma piece₂ : Tally (piece listed 2) 27 0 12 := Eval.tally_spec (by decide +kernel)

lemma piece₃ : Tally (piece listed 3) 30 3 4 := Eval.tally_spec (by decide +kernel)

theorem listed_tally : Tally listed 132 6 16 := by
  have h := tally_take 3 (tally_take 2 (tally_take 1 (tally_take 0 (tally_none _) piece₀) piece₁)
    piece₂) piece₃
  rwa [List.take_of_length_le (by decide +kernel)] at h

end PWS.LKStar.Hughes.Sample
