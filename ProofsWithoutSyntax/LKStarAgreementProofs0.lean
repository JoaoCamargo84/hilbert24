import ProofsWithoutSyntax.LKStarAgreementProofs

/-! # Mix-free proofs with three links, part 0 of 9

This file is written by `scripts/export_g8k.py`. -/

namespace PWS.LKStar.Hughes.Census

open PWS.LKStar.Formula Eval
open Perm (Addr PT)

def part0 : List Bunch := [
  ([conj (conj n n) (disj n p), disj p p],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,1] [1,0,0])) (par [1,0] (ax [1,1,0]
      [0,1,0]))),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0])) (par [1,0] (ax [1,1,0]
      [0,1,0])))]),
  ([conj (conj n n) (disj n p), p, p],[
    tens [0] (tens [0,0] (ax [1] [0,0,0]) (ax [2] [1,0,0])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (conj n n) (disj n p), p],[
    con [1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [3,1] [1,0,0])) (par [1,0] (ax [1,1,0]
      [0,1,0])))]),
  ([conj (conj n n) (disj p n), disj p p],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,1] [1,0,0])) (par [1,0] (ax [0,1,0]
      [1,1,0]))),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0])) (par [1,0] (ax [0,1,0]
      [1,1,0])))]),
  ([conj (conj n n) (disj p n), p, p],[
    tens [0] (tens [0,0] (ax [1] [0,0,0]) (ax [2] [1,0,0])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (conj n n) (disj p n), p],[
    con [1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [3,1] [1,0,0])) (par [1,0] (ax [0,1,0]
      [1,1,0])))]),
  ([conj (conj n n) n, disj (disj p p) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,1] [1,0,0])) (ax [0,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,0,1] [1,0,0])) (ax [1,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,1] [1,0,0])) (ax [0,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,1] [1,0,0])) (ax [1,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [0,0,1] [1,0,0])) (ax [1,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,0,0])) (ax [1,1]
      [1,0])))]),
  ([conj (conj n n) n, disj p (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1,1] [1,0,0])) (ax [0,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [0,1,1] [1,0,0])) (ax [1,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [0,1] [1,0,0])) (ax [0,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [0,1] [1,0,0])) (ax [1,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [0,1,1] [1,0,0])) (ax [0,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [1,0,0])) (ax [0,1]
      [1,0])))]),
  ([conj (conj n n) n, disj p p, p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,1] [1,0,0])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [0,1] [1,0,0])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [2] [1,0,0])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [2] [1,0,0])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,1] [1,0,0])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0])) (ax [2] [1,0]))]),
  ([conj (conj n n) n, disj p p],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [2,1,1] [0,0,0]) (ax [3,1,1] [1,0,0])) (ax [0,1]
      [1,0]))),
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [2,0,1] [0,0,0]) (ax [3,0,1] [1,0,0])) (ax [1,1]
      [1,0]))),
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [2,0,1] [1,0,0])) (ax [3,0,1]
      [1,0]))),
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [2,1,1] [1,0,0])) (ax [3,1,1]
      [1,0]))),
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [2,1,1] [0,0,0]) (ax [0,1] [1,0,0])) (ax [3,1,1]
      [1,0]))),
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [2,0,1] [0,0,0]) (ax [1,1] [1,0,0])) (ax [3,0,1]
      [1,0])))])]

theorem walked0 : Walked 3 (((pools 3).drop 0).take 200) part0 :=
  walk_spec (by decide +kernel)

def part1 : List Bunch := [
  ([conj (conj n n) n, p, p, p],[
    tens [0] (tens [0,0] (ax [1] [0,0,0]) (ax [2] [1,0,0])) (ax [3] [1,0])]),
  ([conj (conj n n) n, p, p],[
    con [1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [3,1] [1,0,0])) (ax [2] [1,0])),
    con [2] (tens [0] (tens [0,0] (ax [1] [0,0,0]) (ax [2,2] [1,0,0])) (ax [3,2] [1,0])),
    con [1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [2] [1,0,0])) (ax [3,1] [1,0]))]),
  ([conj (conj n n) n, p],[
    con [1] (con [3,1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [2,3,1] [1,0,0])) (ax [3,3,1]
      [1,0])))]),
  ([conj (conj n n) p, disj (disj n p) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,1] [1,0,0])) (ax [1,0]
      [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,1] [1,0,0])) (ax [1,0]
      [0,0,1])))]),
  ([conj (conj n n) p, disj (disj p n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,0,1] [1,0,0])) (ax [1,0]
      [1,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,1] [1,0,0])) (ax [1,0]
      [1,0,1])))]),
  ([conj (conj n n) p, disj (disj p p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [0,0,1] [1,0,0])) (ax [1,0]
      [1,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,0,0])) (ax [1,0]
      [1,1])))]),
  ([conj (conj n n) p, disj n (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [0,1,1] [1,0,0])) (ax [1,0]
      [0,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [1,0,0])) (ax [1,0]
      [0,1])))]),
  ([conj (conj n n) p, disj n p, p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,1] [1,0,0])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [2] [1,0,0])) (ax [1,0] [0,1]))]),
  ([conj (conj n n) p, disj n p],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [2,1,1] [0,0,0]) (ax [3,1,1] [1,0,0])) (ax [1,0]
      [0,1])))]),
  ([conj (conj n n) p, disj p (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1,1] [1,0,0])) (ax [1,0]
      [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [0,1] [1,0,0])) (ax [1,0]
      [0,1,1])))]),
  ([conj (conj n n) p, disj p (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [0,1,1] [1,0,0])) (ax [1,0]
      [1,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [0,1] [1,0,0])) (ax [1,0]
      [1,1,1])))]),
  ([conj (conj n n) p, disj p n, p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [0,1] [1,0,0])) (ax [1,0] [1,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [2] [1,0,0])) (ax [1,0] [1,1]))]),
  ([conj (conj n n) p, disj p n],[
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [2,0,1] [0,0,0]) (ax [3,0,1] [1,0,0])) (ax [1,0]
      [1,1])))]),
  ([conj (conj n n) p, disj p p, n],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,1] [1,0,0])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0])) (ax [1,0] [2]))]),
  ([conj (conj n n) p, n, p, p],[
    tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [3] [1,0,0])) (ax [1,0] [1])]),
  ([conj (conj n n) p, n, p],[
    con [2] (tens [0] (tens [0,0] (ax [2,2] [0,0,0]) (ax [3,2] [1,0,0])) (ax [1,0] [1]))]),
  ([conj (conj n p) (disj n p), disj n p],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,1])) (par [1,0] (ax [1,1,0]
      [0,1,0])))]),
  ([conj (conj n p) (disj n p), disj p n],[
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1])) (par [1,0] (ax [1,1,0]
      [0,1,0])))]),
  ([conj (conj n p) (disj n p), n, p],[
    tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (conj n p) (disj p n), disj n p],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,1])) (par [1,0] (ax [0,1,0]
      [1,1,0])))]),
  ([conj (conj n p) (disj p n), disj p n],[
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1])) (par [1,0] (ax [0,1,0]
      [1,1,0])))])]

theorem walked1 : Walked 3 (((pools 3).drop 200).take 200) part1 :=
  walk_spec (by decide +kernel)

def part2 : List Bunch := [
  ([conj (conj n p) (disj p n), n, p],[
    tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (conj n p) n, disj (disj n p) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,0,1])) (ax [1,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,0,0] [0,0,1])) (ax [1,1]
      [1,0])))]),
  ([conj (conj n p) n, disj (disj p n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [1,0,1])) (ax [0,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,0,1])) (ax [1,1]
      [1,0])))]),
  ([conj (conj n p) n, disj (disj p p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,0,0] [1,1])) (ax [0,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,1])) (ax [1,0,1]
      [1,0])))]),
  ([conj (conj n p) n, disj n (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [1,0,0] [0,1])) (ax [0,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [0,1])) (ax [1,1,1]
      [1,0])))]),
  ([conj (conj n p) n, disj n p, p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [0,1])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,1])) (ax [2] [1,0]))]),
  ([conj (conj n p) n, disj n p],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [2,1,1] [0,0,0]) (ax [1,0,0] [0,1])) (ax [3,1,1]
      [1,0])))]),
  ([conj (conj n p) n, disj p (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [0,1,1])) (ax [1,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [1,0,0] [0,1,1])) (ax [0,1]
      [1,0])))]),
  ([conj (conj n p) n, disj p (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1,1])) (ax [0,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [1,1,1])) (ax [0,1]
      [1,0])))]),
  ([conj (conj n p) n, disj p n, p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1,1])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1])) (ax [2] [1,0]))]),
  ([conj (conj n p) n, disj p n],[
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [2,0,1] [0,0,0]) (ax [1,0,0] [1,1])) (ax [3,0,1]
      [1,0])))]),
  ([conj (conj n p) n, disj p p, n],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [2])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [2])) (ax [1,1] [1,0]))]),
  ([conj (conj n p) n, n, p, p],[
    tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1])) (ax [3] [1,0])]),
  ([conj (conj n p) n, n, p],[
    con [2] (tens [0] (tens [0,0] (ax [2,2] [0,0,0]) (ax [1,0,0] [1])) (ax [3,2] [1,0]))]),
  ([conj (conj n p) p, disj (disj n n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [1,0,1])) (ax [1,0]
      [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,0,1])) (ax [1,0]
      [1,0,1])))]),
  ([conj (conj n p) p, disj (disj n p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,0,0] [1,1])) (ax [1,0]
      [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,0,0] [0,0,1])) (ax [1,0]
      [1,1])))]),
  ([conj (conj n p) p, disj (disj p n) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,1])) (ax [1,0]
      [1,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,0,1])) (ax [1,0]
      [1,1])))]),
  ([conj (conj n p) p, disj n (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [1,0,0] [0,1])) (ax [1,0]
      [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [1,0,0] [0,1,1])) (ax [1,0]
      [0,1])))]),
  ([conj (conj n p) p, disj n (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [0,1])) (ax [1,0]
      [1,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [1,1,1])) (ax [1,0]
      [0,1])))]),
  ([conj (conj n p) p, disj n n, p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1,1])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [0,1])) (ax [1,0] [1,1]))]),
  ([conj (conj n p) p, disj n p, n],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [2])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,1])) (ax [1,0] [2]))]),
  ([conj (conj n p) p, disj n p],[
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [2,0,1])) (ax [1,0]
      [3,0,1])))]),
  ([conj (conj n p) p, disj p (disj n n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1,1])) (ax [1,0]
      [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [0,1,1])) (ax [1,0]
      [1,1,1])))]),
  ([conj (conj n p) p, disj p n, n],[
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [2])) (ax [1,0] [1,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1])) (ax [1,0] [2]))]),
  ([conj (conj n p) p, disj p n],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [2,1,1])) (ax [1,0]
      [3,1,1])))])]

theorem walked2 : Walked 3 (((pools 3).drop 400).take 200) part2 :=
  walk_spec (by decide +kernel)

def part3 : List Bunch := [
  ([conj (conj n p) p, n, n, p],[
    tens [0] (tens [0,0] (ax [3] [0,0,0]) (ax [1,0,0] [1])) (ax [1,0] [2])]),
  ([conj (conj n p) p, n, p],[
    con [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [2,1])) (ax [1,0] [3,1]))]),
  ([conj (conj p n) (disj n p), disj n p],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0])) (par [1,0] (ax [1,1,0]
      [0,1,0])))]),
  ([conj (conj p n) (disj n p), disj p n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [0,1] [1,0,0])) (par [1,0] (ax [1,1,0]
      [0,1,0])))]),
  ([conj (conj p n) (disj n p), n, p],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [2] [1,0,0])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (conj p n) (disj p n), disj n p],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0])) (par [1,0] (ax [0,1,0]
      [1,1,0])))]),
  ([conj (conj p n) (disj p n), disj p n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [0,1] [1,0,0])) (par [1,0] (ax [0,1,0]
      [1,1,0])))]),
  ([conj (conj p n) (disj p n), n, p],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [2] [1,0,0])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (conj p n) n, disj (disj n p) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,1] [1,0,0])) (ax [1,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,0,1] [1,0,0])) (ax [1,1]
      [1,0])))]),
  ([conj (conj p n) n, disj (disj p n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [1,1] [1,0,0])) (ax [0,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [0,0,1] [1,0,0])) (ax [1,1]
      [1,0])))]),
  ([conj (conj p n) n, disj (disj p p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,1] [1,0,0])) (ax [0,0,1]
      [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [0,0,1] [1,0,0])) (ax [1,0,1]
      [1,0])))]),
  ([conj (conj p n) n, disj n (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1,1] [1,0,0])) (ax [0,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [0,1,1] [1,0,0])) (ax [1,1,1]
      [1,0])))]),
  ([conj (conj p n) n, disj n p, p],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [2] [1,0,0])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0])) (ax [2] [1,0]))]),
  ([conj (conj p n) n, disj n p],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [2,1,1] [1,0,0])) (ax [3,1,1]
      [1,0])))]),
  ([conj (conj p n) n, disj p (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [0,1] [1,0,0])) (ax [1,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [1,1,1] [1,0,0])) (ax [0,1]
      [1,0])))]),
  ([conj (conj p n) n, disj p (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [0,1] [1,0,0])) (ax [0,1,1]
      [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [0,1,1] [1,0,0])) (ax [0,1]
      [1,0])))])]

theorem walked3 : Walked 3 (((pools 3).drop 600).take 200) part3 :=
  walk_spec (by decide +kernel)

end PWS.LKStar.Hughes.Census
