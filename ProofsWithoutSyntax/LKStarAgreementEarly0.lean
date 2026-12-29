import ProofsWithoutSyntax.LKStarAgreementCensus

/-! # Early collection at the 154 listed cuts -/

namespace PWS.LKStar.Hughes.Sample

open Eval

lemma listed_early₀ : census hub (piece listed 0) = some (39,0) := by decide +kernel

lemma listed_early₁ : census hub (piece listed 1) = some (45,6) := by decide +kernel

lemma listed_early₂ : census hub (piece listed 2) = some (39,0) := by decide +kernel

lemma listed_early₃ : census hub (piece listed 3) = some (43,6) := by decide +kernel

theorem listed_early : Census (fun k c => Trial.Early (k:=k) c) listed 166 12 := by
  have h := (((Census.none listed).take (early_census listed_early₀)).take
    (early_census listed_early₁)).take (early_census listed_early₂) |>.take (early_census listed_early₃)
  rwa [List.take_of_length_le (by decide +kernel)] at h

end PWS.LKStar.Hughes.Sample
