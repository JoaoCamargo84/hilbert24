import ProofsWithoutSyntax.LKStarAgreementCensus

/-! # Early collection at the 154 mirrored cuts -/

namespace PWS.LKStar.Hughes.Sample

open Eval

lemma mirrored_early₀ : census hub (piece mirrored 0) = some (39,0) := by decide +kernel

lemma mirrored_early₁ : census hub (piece mirrored 1) = some (45,6) := by decide +kernel

lemma mirrored_early₂ : census hub (piece mirrored 2) = some (39,0) := by decide +kernel

lemma mirrored_early₃ : census hub (piece mirrored 3) = some (43,6) := by decide +kernel

theorem mirrored_early : Census (fun k c => Trial.Early (k:=k) c) mirrored 166 12 := by
  have h := (((Census.none mirrored).take (early_census mirrored_early₀)).take
    (early_census mirrored_early₁)).take (early_census mirrored_early₂) |>.take (early_census mirrored_early₃)
  rwa [List.take_of_length_le (by decide +kernel)] at h

end PWS.LKStar.Hughes.Sample
