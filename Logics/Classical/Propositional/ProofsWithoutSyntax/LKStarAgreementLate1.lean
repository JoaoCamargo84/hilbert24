import ProofsWithoutSyntax.LKStarAgreementEarly1

/-! # Late collection at the listed cuts 75 to 149 -/

namespace PWS.LKStar.Hughes.Sample

open Eval

lemma listed_late₃ : census (fun _ T => T) ((listed.drop 75).take 25) = some (64,64) := by
  decide +kernel

lemma listed_late₄ : census (fun _ T => T) ((listed.drop 100).take 25) = some (60,60) := by
  decide +kernel

lemma listed_late₅ : census (fun _ T => T) ((listed.drop 125).take 25) = some (68,68) := by
  decide +kernel

lemma listed_upper : Census (fun k c => Trial.Late (k:=k) c) ((listed.drop 75).take 75) 192 192 := by
  have h := ((late_census listed_late₃).append (late_census listed_late₄)).append
    (late_census listed_late₅)
  have e : (listed.drop 75).take 75 = ((listed.drop 75).take 25 ++ (listed.drop 100).take 25) ++
      (listed.drop 125).take 25 := by
    rw [show 75 = 25 + 25 + 25 from rfl,List.take_add,List.take_add]
    simp only [List.drop_drop]
  rw [e]
  exact h

end PWS.LKStar.Hughes.Sample
