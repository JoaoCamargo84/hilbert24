import ProofsWithoutSyntax.LKStarAgreementLate0

/-! # Late collection at the mirrored cuts 0 to 74 -/

namespace PWS.LKStar.Hughes.Sample

open Eval

lemma mirrored_late₀ : census (fun _ T => T) ((mirrored.drop 0).take 25) = some (47,47) := by
  decide +kernel

lemma mirrored_late₁ : census (fun _ T => T) ((mirrored.drop 25).take 25) = some (48,48) := by
  decide +kernel

lemma mirrored_late₂ : census (fun _ T => T) ((mirrored.drop 50).take 25) = some (49,49) := by
  decide +kernel

lemma mirrored_lower : Census (fun k c => Trial.Late (k:=k) c) (mirrored.take 75) 144 144 :=
  (((Census.none mirrored).take (late_census mirrored_late₀)).take (late_census mirrored_late₁)).take
    (late_census mirrored_late₂)

end PWS.LKStar.Hughes.Sample
