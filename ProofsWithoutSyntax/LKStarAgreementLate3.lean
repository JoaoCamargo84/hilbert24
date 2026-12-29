import ProofsWithoutSyntax.LKStarAgreementLate1

/-! # Late collection at the mirrored cuts 75 to 149 -/

namespace PWS.LKStar.Hughes.Sample

open Eval

lemma mirrored_late₃ : census (fun _ T => T) ((mirrored.drop 75).take 25) = some (64,64) := by
  decide +kernel

lemma mirrored_late₄ : census (fun _ T => T) ((mirrored.drop 100).take 25) = some (60,60) := by
  decide +kernel

lemma mirrored_late₅ : census (fun _ T => T) ((mirrored.drop 125).take 25) = some (68,68) := by
  decide +kernel

lemma mirrored_upper : Census (fun k c => Trial.Late (k:=k) c) ((mirrored.drop 75).take 75) 192 192 := by
  have h := ((late_census mirrored_late₃).append (late_census mirrored_late₄)).append
    (late_census mirrored_late₅)
  have e : (mirrored.drop 75).take 75 = ((mirrored.drop 75).take 25 ++ (mirrored.drop 100).take 25) ++
      (mirrored.drop 125).take 25 := by
    rw [show 75 = 25 + 25 + 25 from rfl,List.take_add,List.take_add]
    simp only [List.drop_drop]
  rw [e]
  exact h

end PWS.LKStar.Hughes.Sample
