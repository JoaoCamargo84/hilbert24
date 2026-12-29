import ProofsWithoutSyntax.LKStarG11CutCensusL0

/-!
# The results at the cuts 0 to 77 of `mirrored`

The import of a census module is not used. It keeps `lake build` from running more than two of the
large evaluations at once, each of which needs about 5 GB.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Sample

lemma mirrored_early0 : Classes (fun _ c => Trial.Early c) ((mirrored.drop 0).take 39) 39 0 :=
  Eval.census_early (by decide +kernel)

lemma mirrored_late0 : Classes (fun _ c => Trial.Late c) ((mirrored.drop 0).take 39) 75 75 :=
  Eval.census_late (by decide +kernel)

lemma mirrored_early1 : Classes (fun _ c => Trial.Early c) ((mirrored.drop 39).take 39) 45 6 :=
  Eval.census_early (by decide +kernel)

lemma mirrored_late1 : Classes (fun _ c => Trial.Late c) ((mirrored.drop 39).take 39) 81 81 :=
  Eval.census_late (by decide +kernel)

end PWS.LKStar.Hughes.Sample
