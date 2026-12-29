import ProofsWithoutSyntax.LKStarAgreementProofs6

/-! # Mix-free proofs with three links, part 8 of 9

This file is written by `scripts/export_g8k.py`. -/

namespace PWS.LKStar.Hughes.Census

open PWS.LKStar.Formula Eval
open Perm (Addr PT)

def part32 : List Bunch := [
]

theorem walked32 : Walked 3 (((pools 3).drop 6400)) part32 :=
  walk_spec (by decide +kernel)

end PWS.LKStar.Hughes.Census
