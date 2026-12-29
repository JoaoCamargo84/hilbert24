import ProofsWithoutSyntax.LKStarG11CutBlank

/-!
# The results at the cuts 0 to 77 of `listed`
-/

noncomputable section

namespace PWS.LKStar.Hughes.Sample

lemma listed_early0 : Classes (fun _ c => Trial.Early c) ((listed.drop 0).take 39) 39 0 :=
  Eval.census_early (by decide +kernel)

lemma listed_late0 : Classes (fun _ c => Trial.Late c) ((listed.drop 0).take 39) 75 75 :=
  Eval.census_late (by decide +kernel)

lemma listed_early1 : Classes (fun _ c => Trial.Early c) ((listed.drop 39).take 39) 45 6 :=
  Eval.census_early (by decide +kernel)

lemma listed_late1 : Classes (fun _ c => Trial.Late c) ((listed.drop 39).take 39) 81 81 :=
  Eval.census_late (by decide +kernel)

end PWS.LKStar.Hughes.Sample
