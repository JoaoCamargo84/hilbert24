import ProofsWithoutSyntax.LKStarAgreementEarly0

/-! # Late collection at the listed cuts 0 to 74 -/

namespace PWS.LKStar.Hughes.Sample

open Eval

lemma listed_late₀ : census (fun _ T => T) ((listed.drop 0).take 25) = some (47,47) := by
  decide +kernel

lemma listed_late₁ : census (fun _ T => T) ((listed.drop 25).take 25) = some (48,48) := by
  decide +kernel

lemma listed_late₂ : census (fun _ T => T) ((listed.drop 50).take 25) = some (49,49) := by
  decide +kernel

lemma listed_lower : Census (fun k c => Trial.Late (k:=k) c) (listed.take 75) 144 144 :=
  (((Census.none listed).take (late_census listed_late₀)).take (late_census listed_late₁)).take
    (late_census listed_late₂)

end PWS.LKStar.Hughes.Sample
