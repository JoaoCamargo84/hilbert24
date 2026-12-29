import ProofsWithoutSyntax.LKStarAgreementWalk

/-! # Mix-free proofs with one or two links

This file is written by `scripts/export_g8k.py`. -/

namespace PWS.LKStar.Hughes.Census

open PWS.LKStar.Formula Eval
open Perm (Addr PT)

abbrev p : Formula := lit 0 false
abbrev n : Formula := lit 0 true
abbrev ax (x y : Addr) : PT := .ax x y 0
abbrev par (x : Addr) (t : PT) : PT := .un .or₂ x t
abbrev inl (B : Formula) (x : Addr) (t : PT) : PT := .un (.or₀ B) x t
abbrev inr (A : Formula) (x : Addr) (t : PT) : PT := .un (.or₁ A) x t
abbrev con (x : Addr) (t : PT) : PT := .un .ctr x t
abbrev tens (x : Addr) (t u : PT) : PT := .and x t u

def ones : List Bunch := [
  ([disj n p],[
    par [0] (ax [1,0] [0,0])]),
  ([disj p n],[
    par [0] (ax [0,0] [1,0])]),
  ([n, p],[
    ax [1] [0]])]

def twos : List Bunch := [
  ([conj (disj n p) (disj n p)],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (disj n p) (disj p n)],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (disj n p) n, p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (ax [1] [1,0])]),
  ([conj (disj n p) p, n],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (ax [1,0] [1])]),
  ([conj (disj p n) (disj n p)],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (disj p n) (disj p n)],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (disj p n) n, p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (ax [1] [1,0])]),
  ([conj (disj p n) p, n],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (ax [1,0] [1])]),
  ([conj n (disj n p), p],[
    tens [0] (ax [1] [0,0]) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj n (disj p n), p],[
    tens [0] (ax [1] [0,0]) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj n n, disj p p],[
    par [1] (tens [0] (ax [0,1] [0,0]) (ax [1,1] [1,0])),
    par [1] (tens [0] (ax [1,1] [0,0]) (ax [0,1] [1,0]))]),
  ([conj n n, p, p],[
    tens [0] (ax [1] [0,0]) (ax [2] [1,0])]),
  ([conj n n, p],[
    con [1] (tens [0] (ax [2,1] [0,0]) (ax [3,1] [1,0]))]),
  ([conj n p, disj n p],[
    par [1] (tens [0] (ax [1,1] [0,0]) (ax [1,0] [0,1]))]),
  ([conj n p, disj p n],[
    par [1] (tens [0] (ax [0,1] [0,0]) (ax [1,0] [1,1]))]),
  ([conj n p, n, p],[
    tens [0] (ax [2] [0,0]) (ax [1,0] [1])]),
  ([conj p (disj n p), n],[
    tens [0] (ax [0,0] [1]) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj p (disj p n), n],[
    tens [0] (ax [0,0] [1]) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj p n, disj n p],[
    par [1] (tens [0] (ax [0,0] [0,1]) (ax [1,1] [1,0]))]),
  ([conj p n, disj p n],[
    par [1] (tens [0] (ax [0,0] [1,1]) (ax [0,1] [1,0]))]),
  ([conj p n, n, p],[
    tens [0] (ax [0,0] [1]) (ax [2] [1,0])]),
  ([conj p p, disj n n],[
    par [1] (tens [0] (ax [0,0] [0,1]) (ax [1,0] [1,1])),
    par [1] (tens [0] (ax [0,0] [1,1]) (ax [1,0] [0,1]))]),
  ([conj p p, n, n],[
    tens [0] (ax [0,0] [1]) (ax [1,0] [2])]),
  ([conj p p, n],[
    con [1] (tens [0] (ax [0,0] [2,1]) (ax [1,0] [3,1]))]),
  ([disj (conj n n) (disj p p)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [1,0,0]))),
    par [0] (par [1,0] (tens [0,0] (ax [1,1,0] [0,0,0]) (ax [0,1,0] [1,0,0])))]),
  ([disj (conj n n) p, p],[
    par [0] (tens [0,0] (ax [1] [0,0,0]) (ax [1,0] [1,0,0])),
    par [0] (tens [0,0] (ax [1,0] [0,0,0]) (ax [1] [1,0,0]))]),
  ([disj (conj n n) p],[
    par [0] (con [1,0] (tens [0,0] (ax [2,1,0] [0,0,0]) (ax [3,1,0] [1,0,0])))]),
  ([disj (conj n p) (disj n p)],[
    par [0] (par [1,0] (tens [0,0] (ax [1,1,0] [0,0,0]) (ax [1,0,0] [0,1,0])))]),
  ([disj (conj n p) (disj p n)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,1,0] [0,0,0]) (ax [1,0,0] [1,1,0])))]),
  ([disj (conj n p) n, p],[
    par [0] (tens [0,0] (ax [1] [0,0,0]) (ax [1,0,0] [1,0]))]),
  ([disj (conj n p) p, n],[
    par [0] (tens [0,0] (ax [1,0] [0,0,0]) (ax [1,0,0] [1]))]),
  ([disj (conj p n) (disj n p)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [1,0,0])))]),
  ([disj (conj p n) (disj p n)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,0,0] [1,1,0]) (ax [0,1,0] [1,0,0])))]),
  ([disj (conj p n) n, p],[
    par [0] (tens [0,0] (ax [0,0,0] [1,0]) (ax [1] [1,0,0]))]),
  ([disj (conj p n) p, n],[
    par [0] (tens [0,0] (ax [0,0,0] [1]) (ax [1,0] [1,0,0]))]),
  ([disj (conj p p) (disj n n)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,0,0] [0,1,0]) (ax [1,0,0] [1,1,0]))),
    par [0] (par [1,0] (tens [0,0] (ax [0,0,0] [1,1,0]) (ax [1,0,0] [0,1,0])))]),
  ([disj (conj p p) n, n],[
    par [0] (tens [0,0] (ax [0,0,0] [1]) (ax [1,0,0] [1,0])),
    par [0] (tens [0,0] (ax [0,0,0] [1,0]) (ax [1,0,0] [1]))]),
  ([disj (conj p p) n],[
    par [0] (con [1,0] (tens [0,0] (ax [0,0,0] [2,1,0]) (ax [1,0,0] [3,1,0])))]),
  ([disj (disj n n) (conj p p)],[
    par [0] (par [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [1,0,0]))),
    par [0] (par [0,0] (tens [1,0] (ax [0,1,0] [1,0,0]) (ax [1,1,0] [0,0,0])))]),
  ([disj (disj n p) (conj n p)],[
    par [0] (par [0,0] (tens [1,0] (ax [1,0,0] [0,1,0]) (ax [1,1,0] [0,0,0])))]),
  ([disj (disj n p) (conj p n)],[
    par [0] (par [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,0,0] [1,1,0])))]),
  ([disj (disj p n) (conj n p)],[
    par [0] (par [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [1,0,0])))]),
  ([disj (disj p n) (conj p n)],[
    par [0] (par [0,0] (tens [1,0] (ax [0,1,0] [1,0,0]) (ax [0,0,0] [1,1,0])))]),
  ([disj (disj p p) (conj n n)],[
    par [0] (par [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,0,0] [1,1,0]))),
    par [0] (par [0,0] (tens [1,0] (ax [1,0,0] [0,1,0]) (ax [0,0,0] [1,1,0])))]),
  ([disj n (conj n p), p],[
    par [0] (tens [1,0] (ax [1] [0,1,0]) (ax [1,1,0] [0,0]))]),
  ([disj n (conj p n), p],[
    par [0] (tens [1,0] (ax [0,1,0] [0,0]) (ax [1] [1,1,0]))]),
  ([disj n (conj p p), n],[
    par [0] (tens [1,0] (ax [0,1,0] [1]) (ax [1,1,0] [0,0])),
    par [0] (tens [1,0] (ax [0,1,0] [0,0]) (ax [1,1,0] [1]))]),
  ([disj n (conj p p)],[
    par [0] (con [0,0] (tens [1,0] (ax [0,1,0] [2,0,0]) (ax [1,1,0] [3,0,0])))]),
  ([disj p (conj n n), p],[
    par [0] (tens [1,0] (ax [1] [0,1,0]) (ax [0,0] [1,1,0])),
    par [0] (tens [1,0] (ax [0,0] [0,1,0]) (ax [1] [1,1,0]))]),
  ([disj p (conj n n)],[
    par [0] (con [0,0] (tens [1,0] (ax [2,0,0] [0,1,0]) (ax [3,0,0] [1,1,0])))]),
  ([disj p (conj n p), n],[
    par [0] (tens [1,0] (ax [0,0] [0,1,0]) (ax [1,1,0] [1]))]),
  ([disj p (conj p n), n],[
    par [0] (tens [1,0] (ax [0,1,0] [1]) (ax [0,0] [1,1,0]))])]

theorem walked_one : Walked 1 (pools 1) ones := walk_spec (by decide +kernel)

theorem walked_two : Walked 2 (pools 2) twos := walk_spec (by decide +kernel)

end PWS.LKStar.Hughes.Census
