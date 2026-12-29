import ProofsWithoutSyntax.LKStarG11CutBlank

/-!
# The results at the cuts 150 to 153 and 78 to 149 of `listed`
-/

noncomputable section

namespace PWS.LKStar.Hughes.Sample

lemma listed_early2 : Classes (fun _ c => Trial.Early c) ((listed.drop 78).take 39) 39 0 :=
  Eval.census_early (by decide +kernel)

lemma listed_late2 : Classes (fun _ c => Trial.Late c) ((listed.drop 78).take 39) 90 90 :=
  Eval.census_late (by decide +kernel)

lemma listed_early3 : Classes (fun _ c => Trial.Early c) ((listed.drop 117).take 39) 43 6 :=
  Eval.census_early (by decide +kernel)

lemma listed_late3 : Classes (fun _ c => Trial.Late c) ((listed.drop 117).take 33) 90 90 :=
  Eval.census_late (by decide +kernel)

lemma listed_long0 : Classes (fun _ c => Trial.Late c) ((listed.drop 150).take 1) 8 8 :=
  late_one (p:=4) (q:=32) (l:=[(8,7),(12,11),(24,23),(84,83),(48,47),(36,35),(192,191),(240,239)])
    (by decide +kernel)

lemma listed_long1 : Classes (fun _ c => Trial.Late c) ((listed.drop 151).take 1) 8 8 :=
  late_one (p:=4) (q:=32) (l:=[(24,23),(84,83),(48,47),(36,35),(192,191),(240,239),(8,7),(12,11)])
    (by decide +kernel)

lemma listed_long2 : Classes (fun _ c => Trial.Late c) ((listed.drop 152).take 1) 8 8 :=
  late_one (p:=32) (q:=4) (l:=[(24,23),(84,83),(48,47),(36,35),(192,191),(240,239),(8,7),(12,11)])
    (by decide +kernel)

lemma listed_long3 : Classes (fun _ c => Trial.Late c) ((listed.drop 153).take 1) 8 8 :=
  late_one (p:=4) (q:=32) (l:=[(8,7),(12,11),(24,23),(84,83),(48,47),(36,35),(192,191),(240,239)])
    (by decide +kernel)

end PWS.LKStar.Hughes.Sample
