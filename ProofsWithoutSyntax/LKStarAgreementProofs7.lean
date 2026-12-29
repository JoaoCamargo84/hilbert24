import ProofsWithoutSyntax.LKStarAgreementProofs5

/-! # Mix-free proofs with three links, part 7 of 9

This file is written by `scripts/export_g8k.py`. -/

namespace PWS.LKStar.Hughes.Census

open PWS.LKStar.Formula Eval
open Perm (Addr PT)

def part28 : List Bunch := [
]

theorem walked28 : Walked 3 (((pools 3).drop 5600).take 200) part28 :=
  walk_spec (by decide +kernel)

def part29 : List Bunch := [
  ([disj n (conj n n), disj p (conj p p)],[
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,1,1] [1,1,0]) (ax [1,1,1]
      [0,0])))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [1,1,1] [0,0])) (ax [0,1]
      [1,1,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,1,0])) (ax [0,1]
      [1,1,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1]
      [1,1,0]))))]),
  ([disj n (conj n p), disj n (conj p p)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [1,1,1] [0,1])) (ax [1,1,0]
      [0,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [1,1,1] [0,0])) (ax [1,1,0]
      [0,1]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [0,1,0])) (ax [1,1,0]
      [0,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,1,0])) (ax [1,1,0]
      [0,1])))]),
  ([disj n (conj n p), disj p (conj n p)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,1,0])) (ax [1,1,0]
      [0,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [1,1,0] [0,1,1]) (ax [1,1,1]
      [0,0]))))]),
  ([disj n (conj n p), disj p (conj p n)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [0,1] [1,1,1])) (ax [1,1,0]
      [0,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,0]
      [1,1,1]))))]),
  ([disj n (conj n p), p],[
    par [0] (con [1,0] (tens [2,1,0] (ax [1] [0,2,1,0]) (tens [3,1,0] (ax [1,2,1,0] [0,3,1,0])
      (ax [1,3,1,0] [0,0]))))]),
  ([disj n (conj p n), disj n (conj p p)],[
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1,1] [1,1,0]) (ax [1,1,1]
      [0,1])))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,1]) (tens [1,1] (ax [0,1,1] [1,1,0]) (ax [1,1,1]
      [0,0])))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1]
      [1,1,0])))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,1]) (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1]
      [1,1,0]))))]),
  ([disj n (conj p n), disj p (conj n p)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,0] [0,1,1]) (ax [1,1,1] [0,0])) (ax [0,1]
      [1,1,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1]
      [1,1,0]))))]),
  ([disj n (conj p n), disj p (conj p n)],[
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1,1] [1,1,0]) (ax [0,1]
      [1,1,1])))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [0,1,0] [1,1,1])) (ax [0,1]
      [1,1,0])))]),
  ([disj n (conj p n), p],[
    par [0] (con [1,0] (tens [2,1,0] (ax [0,2,1,0] [0,0]) (tens [3,1,0] (ax [0,3,1,0] [1,2,1,0])
      (ax [1] [1,3,1,0]))))]),
  ([disj n (conj p p), disj p (conj n n)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [0,1,0] [1,1,1])) (ax [1,1,0]
      [0,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,0] [0,1,1]) (ax [0,1] [1,1,1])) (ax [1,1,0]
      [0,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [1,1,0] [0,1,1]) (ax [0,1]
      [1,1,1])))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,0]
      [1,1,1]))))])]

theorem walked29 : Walked 3 (((pools 3).drop 5800).take 200) part29 :=
  walk_spec (by decide +kernel)

def part30 : List Bunch := [
]

theorem walked30 : Walked 3 (((pools 3).drop 6000).take 200) part30 :=
  walk_spec (by decide +kernel)

def part31 : List Bunch := [
  ([disj p (conj n n), disj p (conj n p)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,1,0])) (ax [0,0]
      [1,1,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [0,1,0])) (ax [0,1]
      [1,1,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,0] [0,1,0]) (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1]
      [1,1,0])))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1]
      [1,1,0]))))]),
  ([disj p (conj n n), disj p (conj p n)],[
    par [0] (par [1] (tens [1,0] (ax [0,0] [0,1,0]) (tens [1,1] (ax [0,1,1] [1,1,0]) (ax [0,1]
      [1,1,1])))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [0,1] [1,1,1])) (ax [0,0]
      [1,1,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,1,1] [1,1,0]) (ax [0,0]
      [1,1,1])))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [0,0] [1,1,1])) (ax [0,1]
      [1,1,0])))]),
  ([disj p (conj n p), n],[
    par [0] (con [1,0] (tens [2,1,0] (ax [0,0] [0,2,1,0]) (tens [3,1,0] (ax [1,2,1,0] [0,3,1,0])
      (ax [1,3,1,0] [1]))))]),
  ([disj p (conj p n), n],[
    par [0] (con [1,0] (tens [2,1,0] (ax [0,2,1,0] [1]) (tens [3,1,0] (ax [0,3,1,0] [1,2,1,0])
      (ax [0,0] [1,3,1,0]))))])]

theorem walked31 : Walked 3 (((pools 3).drop 6200).take 200) part31 :=
  walk_spec (by decide +kernel)

end PWS.LKStar.Hughes.Census
