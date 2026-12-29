import ProofsWithoutSyntax.LKStarHughesSample

/-!
# All Mix-free proofs with at most three links

This file is printed by `scripts/export_g11c.py`. It has a derivation for every Mix-free proof
over one atom with at most three links that uses every leaf and whose formulas have at most
two nested connectives, up to isomorphism and the order of the roots. Every row has the
formulas of the roots and the derivations. The root number k has the address [k].
-/

namespace PWS.LKStar.Hughes.Small

open PWS.LKStar.Formula
open Perm (Addr PT)
open Sample (p n ax par con tens)

abbrev inl (x : Addr) (B : Formula) (t : PT) : PT := .un (.or₀ B) x t
abbrev inr (x : Addr) (A : Formula) (t : PT) : PT := .un (.or₁ A) x t

abbrev Rows := List (List Formula × List PT)

def rows1a : Rows := [
  ([disj n p],[
    par [0] (ax [1,0] [0,0])]),
  ([disj p n],[
    par [0] (ax [0,0] [1,0])]),
  ([n,p],[
    ax [1] [0]])]

/-- The proofs with 1 link. -/
def rows1 : Rows := rows1a

def rows2a : Rows := [
  ([conj (disj n p) (disj n p)],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (disj n p) (disj p n)],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (disj n p) n,p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (ax [1] [1,0])]),
  ([conj (disj n p) p,n],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (ax [1,0] [1])]),
  ([conj (disj p n) (disj n p)],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (disj p n) (disj p n)],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (disj p n) n,p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (ax [1] [1,0])]),
  ([conj (disj p n) p,n],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (ax [1,0] [1])]),
  ([conj n (disj n p),p],[
    tens [0] (ax [1] [0,0]) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj n (disj p n),p],[
    tens [0] (ax [1] [0,0]) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj n n,disj p p],[
    par [1] (tens [0] (ax [0,1] [0,0]) (ax [1,1] [1,0])),
    par [1] (tens [0] (ax [1,1] [0,0]) (ax [0,1] [1,0]))]),
  ([conj n n,p,p],[
    tens [0] (ax [1] [0,0]) (ax [2] [1,0])]),
  ([conj n n,p],[
    con [1] (tens [0] (ax [2,1] [0,0]) (ax [3,1] [1,0]))]),
  ([conj n p,disj n p],[
    par [1] (tens [0] (ax [1,1] [0,0]) (ax [1,0] [0,1]))]),
  ([conj n p,disj p n],[
    par [1] (tens [0] (ax [0,1] [0,0]) (ax [1,0] [1,1]))]),
  ([conj n p,n,p],[
    tens [0] (ax [2] [0,0]) (ax [1,0] [1])]),
  ([conj p (disj n p),n],[
    tens [0] (ax [0,0] [1]) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj p (disj p n),n],[
    tens [0] (ax [0,0] [1]) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj p n,disj n p],[
    par [1] (tens [0] (ax [0,0] [0,1]) (ax [1,1] [1,0]))]),
  ([conj p n,disj p n],[
    par [1] (tens [0] (ax [0,0] [1,1]) (ax [0,1] [1,0]))]),
  ([conj p n,n,p],[
    tens [0] (ax [0,0] [1]) (ax [2] [1,0])]),
  ([conj p p,disj n n],[
    par [1] (tens [0] (ax [0,0] [0,1]) (ax [1,0] [1,1])),
    par [1] (tens [0] (ax [0,0] [1,1]) (ax [1,0] [0,1]))]),
  ([conj p p,n,n],[
    tens [0] (ax [0,0] [1]) (ax [1,0] [2])]),
  ([conj p p,n],[
    con [1] (tens [0] (ax [0,0] [2,1]) (ax [1,0] [3,1]))]),
  ([disj (conj n n) (disj p p)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [1,0,0]))),
    par [0] (par [1,0] (tens [0,0] (ax [1,1,0] [0,0,0]) (ax [0,1,0] [1,0,0])))]),
  ([disj (conj n n) p,p],[
    par [0] (tens [0,0] (ax [1] [0,0,0]) (ax [1,0] [1,0,0])),
    par [0] (tens [0,0] (ax [1,0] [0,0,0]) (ax [1] [1,0,0]))]),
  ([disj (conj n n) p],[
    par [0] (con [1,0] (tens [0,0] (ax [2,1,0] [0,0,0]) (ax [3,1,0] [1,0,0])))]),
  ([disj (conj n p) (disj n p)],[
    par [0] (par [1,0] (tens [0,0] (ax [1,1,0] [0,0,0]) (ax [1,0,0] [0,1,0])))]),
  ([disj (conj n p) (disj p n)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,1,0] [0,0,0]) (ax [1,0,0] [1,1,0])))]),
  ([disj (conj n p) n,p],[
    par [0] (tens [0,0] (ax [1] [0,0,0]) (ax [1,0,0] [1,0]))]),
  ([disj (conj n p) p,n],[
    par [0] (tens [0,0] (ax [1,0] [0,0,0]) (ax [1,0,0] [1]))]),
  ([disj (conj p n) (disj n p)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [1,0,0])))]),
  ([disj (conj p n) (disj p n)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,0,0] [1,1,0]) (ax [0,1,0] [1,0,0])))]),
  ([disj (conj p n) n,p],[
    par [0] (tens [0,0] (ax [0,0,0] [1,0]) (ax [1] [1,0,0]))]),
  ([disj (conj p n) p,n],[
    par [0] (tens [0,0] (ax [0,0,0] [1]) (ax [1,0] [1,0,0]))]),
  ([disj (conj p p) (disj n n)],[
    par [0] (par [1,0] (tens [0,0] (ax [0,0,0] [0,1,0]) (ax [1,0,0] [1,1,0]))),
    par [0] (par [1,0] (tens [0,0] (ax [0,0,0] [1,1,0]) (ax [1,0,0] [0,1,0])))]),
  ([disj (conj p p) n,n],[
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
  ([disj n (conj n p),p],[
    par [0] (tens [1,0] (ax [1] [0,1,0]) (ax [1,1,0] [0,0]))]),
  ([disj n (conj p n),p],[
    par [0] (tens [1,0] (ax [0,1,0] [0,0]) (ax [1] [1,1,0]))]),
  ([disj n (conj p p),n],[
    par [0] (tens [1,0] (ax [0,1,0] [1]) (ax [1,1,0] [0,0])),
    par [0] (tens [1,0] (ax [0,1,0] [0,0]) (ax [1,1,0] [1]))]),
  ([disj n (conj p p)],[
    par [0] (con [0,0] (tens [1,0] (ax [0,1,0] [2,0,0]) (ax [1,1,0] [3,0,0])))]),
  ([disj p (conj n n),p],[
    par [0] (tens [1,0] (ax [1] [0,1,0]) (ax [0,0] [1,1,0])),
    par [0] (tens [1,0] (ax [0,0] [0,1,0]) (ax [1] [1,1,0]))]),
  ([disj p (conj n n)],[
    par [0] (con [0,0] (tens [1,0] (ax [2,0,0] [0,1,0]) (ax [3,0,0] [1,1,0])))]),
  ([disj p (conj n p),n],[
    par [0] (tens [1,0] (ax [0,0] [0,1,0]) (ax [1,1,0] [1]))]),
  ([disj p (conj p n),n],[
    par [0] (tens [1,0] (ax [0,1,0] [1]) (ax [0,0] [1,1,0]))])]

/-- The proofs with 2 links. -/
def rows2 : Rows := rows2a

def rows3a : Rows := [
  ([conj (conj n n) (disj n p),disj p p],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,1] [1,0,0])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj (conj n n) (disj n p),p,p],[
    tens [0] (tens [0,0] (ax [1] [0,0,0]) (ax [2] [1,0,0])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (conj n n) (disj n p),p],[
    con [1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [3,1] [1,0,0])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj (conj n n) (disj p n),disj p p],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,1] [1,0,0])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj (conj n n) (disj p n),p,p],[
    tens [0] (tens [0,0] (ax [1] [0,0,0]) (ax [2] [1,0,0])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (conj n n) (disj p n),p],[
    con [1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [3,1] [1,0,0])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj (conj n n) n,disj (disj p p) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,1] [1,0,0]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,0,1] [1,0,0]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,1] [1,0,0]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,1] [1,0,0]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [0,0,1] [1,0,0]))
        (ax [1,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,0,0]))
        (ax [1,1] [1,0])))]),
  ([conj (conj n n) n,disj p (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1,1] [1,0,0]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [0,1,1] [1,0,0]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [0,1] [1,0,0]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [0,1] [1,0,0]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [0,1,1] [1,0,0]))
        (ax [0,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [1,0,0]))
        (ax [0,1] [1,0])))]),
  ([conj (conj n n) n,disj p p,p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,1] [1,0,0])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [0,1] [1,0,0])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [2] [1,0,0])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [2] [1,0,0])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,1] [1,0,0])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0])) (ax [2] [1,0]))]),
  ([conj (conj n n) n,disj p p],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [2,1,1] [0,0,0]) (ax [3,1,1] [1,0,0]))
        (ax [0,1] [1,0]))),
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [2,0,1] [0,0,0]) (ax [3,0,1] [1,0,0]))
        (ax [1,1] [1,0]))),
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [2,0,1] [1,0,0]))
        (ax [3,0,1] [1,0]))),
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [2,1,1] [1,0,0]))
        (ax [3,1,1] [1,0]))),
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [2,1,1] [0,0,0]) (ax [0,1] [1,0,0]))
        (ax [3,1,1] [1,0]))),
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [2,0,1] [0,0,0]) (ax [1,1] [1,0,0]))
        (ax [3,0,1] [1,0])))]),
  ([conj (conj n n) n,p,p,p],[
    tens [0] (tens [0,0] (ax [1] [0,0,0]) (ax [2] [1,0,0])) (ax [3] [1,0])]),
  ([conj (conj n n) n,p,p],[
    con [1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [3,1] [1,0,0])) (ax [2] [1,0])),
    con [2] (tens [0] (tens [0,0] (ax [1] [0,0,0]) (ax [2,2] [1,0,0])) (ax [3,2] [1,0])),
    con [1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [2] [1,0,0])) (ax [3,1] [1,0]))]),
  ([conj (conj n n) n,p],[
    con [1] (con [3,1] (tens [0] (tens [0,0] (ax [2,1] [0,0,0]) (ax [2,3,1] [1,0,0]))
        (ax [3,3,1] [1,0])))]),
  ([conj (conj n n) p,disj (disj n p) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,1] [1,0,0]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,1] [1,0,0]))
        (ax [1,0] [0,0,1])))]),
  ([conj (conj n n) p,disj (disj p n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,0,1] [1,0,0]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,1] [1,0,0]))
        (ax [1,0] [1,0,1])))]),
  ([conj (conj n n) p,disj (disj p p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [0,0,1] [1,0,0]))
        (ax [1,0] [1,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,0,0]))
        (ax [1,0] [1,1])))]),
  ([conj (conj n n) p,disj n (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [0,1,1] [1,0,0]))
        (ax [1,0] [0,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [1,0,0]))
        (ax [1,0] [0,1])))]),
  ([conj (conj n n) p,disj n p,p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,1] [1,0,0])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [2] [1,0,0])) (ax [1,0] [0,1]))]),
  ([conj (conj n n) p,disj n p],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [2,1,1] [0,0,0]) (ax [3,1,1] [1,0,0]))
        (ax [1,0] [0,1])))]),
  ([conj (conj n n) p,disj p (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1,1] [1,0,0]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [0,1] [1,0,0]))
        (ax [1,0] [0,1,1])))]),
  ([conj (conj n n) p,disj p (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [0,1,1] [1,0,0]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [0,1] [1,0,0]))
        (ax [1,0] [1,1,1])))]),
  ([conj (conj n n) p,disj p n,p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [0,1] [1,0,0])) (ax [1,0] [1,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [2] [1,0,0])) (ax [1,0] [1,1]))]),
  ([conj (conj n n) p,disj p n],[
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [2,0,1] [0,0,0]) (ax [3,0,1] [1,0,0]))
        (ax [1,0] [1,1])))]),
  ([conj (conj n n) p,disj p p,n],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [0,1] [1,0,0])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0])) (ax [1,0] [2]))]),
  ([conj (conj n n) p,n,p,p],[
    tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [3] [1,0,0])) (ax [1,0] [1])]),
  ([conj (conj n n) p,n,p],[
    con [2] (tens [0] (tens [0,0] (ax [2,2] [0,0,0]) (ax [3,2] [1,0,0])) (ax [1,0] [1]))]),
  ([conj (conj n p) (disj n p),disj n p],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,1])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj (conj n p) (disj n p),disj p n],[
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj (conj n p) (disj n p),n,p],[
    tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (conj n p) (disj p n),disj n p],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,1])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj (conj n p) (disj p n),disj p n],[
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj (conj n p) (disj p n),n,p],[
    tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (conj n p) n,disj (disj n p) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,0,1]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,0,0] [0,0,1]))
        (ax [1,1] [1,0])))]),
  ([conj (conj n p) n,disj (disj p n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [1,0,1]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,0,1]))
        (ax [1,1] [1,0])))]),
  ([conj (conj n p) n,disj (disj p p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,0,0] [1,1]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,1]))
        (ax [1,0,1] [1,0])))]),
  ([conj (conj n p) n,disj n (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [1,0,0] [0,1]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [0,1]))
        (ax [1,1,1] [1,0])))]),
  ([conj (conj n p) n,disj n p,p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [0,1])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,1])) (ax [2] [1,0]))]),
  ([conj (conj n p) n,disj n p],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [2,1,1] [0,0,0]) (ax [1,0,0] [0,1]))
        (ax [3,1,1] [1,0])))]),
  ([conj (conj n p) n,disj p (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [0,1,1]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [1,0,0] [0,1,1]))
        (ax [0,1] [1,0])))]),
  ([conj (conj n p) n,disj p (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1,1]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [1,1,1]))
        (ax [0,1] [1,0])))]),
  ([conj (conj n p) n,disj p n,p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1,1])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1])) (ax [2] [1,0]))]),
  ([conj (conj n p) n,disj p n],[
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [2,0,1] [0,0,0]) (ax [1,0,0] [1,1]))
        (ax [3,0,1] [1,0])))]),
  ([conj (conj n p) n,disj p p,n],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [2])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [2])) (ax [1,1] [1,0]))]),
  ([conj (conj n p) n,n,p,p],[
    tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1])) (ax [3] [1,0])]),
  ([conj (conj n p) n,n,p],[
    con [2] (tens [0] (tens [0,0] (ax [2,2] [0,0,0]) (ax [1,0,0] [1])) (ax [3,2] [1,0]))]),
  ([conj (conj n p) p,disj (disj n n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [1,0,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,0,1]))
        (ax [1,0] [1,0,1])))]),
  ([conj (conj n p) p,disj (disj n p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,0,0] [1,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [1,0,1] [0,0,0]) (ax [1,0,0] [0,0,1]))
        (ax [1,0] [1,1])))]),
  ([conj (conj n p) p,disj (disj p n) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,1]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,0,1]))
        (ax [1,0] [1,1])))]),
  ([conj (conj n p) p,disj n (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [1,0,0] [0,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [1,1,1] [0,0,0]) (ax [1,0,0] [0,1,1]))
        (ax [1,0] [0,1])))]),
  ([conj (conj n p) p,disj n (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [0,1]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [1,1,1]))
        (ax [1,0] [0,1])))]),
  ([conj (conj n p) p,disj n n,p],[
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [1,1])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [0,1])) (ax [1,0] [1,1]))]),
  ([conj (conj n p) p,disj n p,n],[
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [2])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [0,1])) (ax [1,0] [2]))]),
  ([conj (conj n p) p,disj n p],[
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [1,1] [0,0,0]) (ax [1,0,0] [2,0,1]))
        (ax [1,0] [3,0,1])))]),
  ([conj (conj n p) p,disj p (disj n n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [0,1,1]))
        (ax [1,0] [1,1,1])))]),
  ([conj (conj n p) p,disj p n,n],[
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [2])) (ax [1,0] [1,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1])) (ax [1,0] [2]))]),
  ([conj (conj n p) p,disj p n],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,1] [0,0,0]) (ax [1,0,0] [2,1,1]))
        (ax [1,0] [3,1,1])))]),
  ([conj (conj n p) p,n,n,p],[
    tens [0] (tens [0,0] (ax [3] [0,0,0]) (ax [1,0,0] [1])) (ax [1,0] [2])]),
  ([conj (conj n p) p,n,p],[
    con [1] (tens [0] (tens [0,0] (ax [2] [0,0,0]) (ax [1,0,0] [2,1])) (ax [1,0] [3,1]))]),
  ([conj (conj p n) (disj n p),disj n p],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj (conj p n) (disj n p),disj p n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [0,1] [1,0,0])) (par [1,0]
        (ax [1,1,0] [0,1,0])))])]

def rows3b : Rows := [
  ([conj (conj p n) (disj n p),n,p],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [2] [1,0,0])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (conj p n) (disj p n),disj n p],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj (conj p n) (disj p n),disj p n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [0,1] [1,0,0])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj (conj p n) (disj p n),n,p],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [2] [1,0,0])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (conj p n) n,disj (disj n p) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,1] [1,0,0]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,0,1] [1,0,0]))
        (ax [1,1] [1,0])))]),
  ([conj (conj p n) n,disj (disj p n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [1,1] [1,0,0]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [0,0,1] [1,0,0]))
        (ax [1,1] [1,0])))]),
  ([conj (conj p n) n,disj (disj p p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,1] [1,0,0]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [0,0,1] [1,0,0]))
        (ax [1,0,1] [1,0])))]),
  ([conj (conj p n) n,disj n (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1,1] [1,0,0]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [0,1,1] [1,0,0]))
        (ax [1,1,1] [1,0])))]),
  ([conj (conj p n) n,disj n p,p],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [2] [1,0,0])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0])) (ax [2] [1,0]))]),
  ([conj (conj p n) n,disj n p],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [2,1,1] [1,0,0]))
        (ax [3,1,1] [1,0])))]),
  ([conj (conj p n) n,disj p (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [0,1] [1,0,0]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [1,1,1] [1,0,0]))
        (ax [0,1] [1,0])))]),
  ([conj (conj p n) n,disj p (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [0,1] [1,0,0]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [0,1,1] [1,0,0]))
        (ax [0,1] [1,0])))]),
  ([conj (conj p n) n,disj p n,p],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [2] [1,0,0])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [0,1] [1,0,0])) (ax [2] [1,0]))]),
  ([conj (conj p n) n,disj p n],[
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [2,0,1] [1,0,0]))
        (ax [3,0,1] [1,0])))]),
  ([conj (conj p n) n,disj p p,n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [2]) (ax [1,1] [1,0,0])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [2]) (ax [0,1] [1,0,0])) (ax [1,1] [1,0]))]),
  ([conj (conj p n) n,n,p,p],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [2] [1,0,0])) (ax [3] [1,0])]),
  ([conj (conj p n) n,n,p],[
    con [2] (tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [2,2] [1,0,0])) (ax [3,2] [1,0]))]),
  ([conj (conj p n) p,disj (disj n n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [1,1] [1,0,0]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,1] [1,0,0]))
        (ax [1,0] [1,0,1])))]),
  ([conj (conj p n) p,disj (disj n p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,1] [1,0,0]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,0,1] [1,0,0]))
        (ax [1,0] [1,1])))]),
  ([conj (conj p n) p,disj (disj p n) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [0,0,1] [1,0,0]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [0,0,1] [1,0,0]))
        (ax [1,0] [1,1])))]),
  ([conj (conj p n) p,disj n (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1,1] [1,0,0]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [1,1,1] [1,0,0]))
        (ax [1,0] [0,1])))]),
  ([conj (conj p n) p,disj n (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [0,1,1] [1,0,0]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [0,1,1] [1,0,0]))
        (ax [1,0] [0,1])))]),
  ([conj (conj p n) p,disj n n,p],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [2] [1,0,0])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [2] [1,0,0])) (ax [1,0] [1,1]))]),
  ([conj (conj p n) p,disj n p,n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [2]) (ax [1,1] [1,0,0])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0])) (ax [1,0] [2]))]),
  ([conj (conj p n) p,disj n p],[
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [2,0,1]) (ax [1,1] [1,0,0]))
        (ax [1,0] [3,0,1])))]),
  ([conj (conj p n) p,disj p (disj n n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [0,1] [1,0,0]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [0,1] [1,0,0]))
        (ax [1,0] [1,1,1])))]),
  ([conj (conj p n) p,disj p n,n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [2]) (ax [0,1] [1,0,0])) (ax [1,0] [1,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [0,1] [1,0,0])) (ax [1,0] [2]))]),
  ([conj (conj p n) p,disj p n],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1,1]) (ax [0,1] [1,0,0]))
        (ax [1,0] [3,1,1])))]),
  ([conj (conj p n) p,n,n,p],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [3] [1,0,0])) (ax [1,0] [2])]),
  ([conj (conj p n) p,n,p],[
    con [1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1]) (ax [2] [1,0,0])) (ax [1,0] [3,1]))]),
  ([conj (conj p p) (disj n p),disj n n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [0,1])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj (conj p p) (disj n p),n,n],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [1,0,0] [2])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj (conj p p) (disj n p),n],[
    con [1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1]) (ax [1,0,0] [3,1])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj (conj p p) (disj p n),disj n n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [0,1])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj (conj p p) (disj p n),n,n],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [1,0,0] [2])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj (conj p p) (disj p n),n],[
    con [1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1]) (ax [1,0,0] [3,1])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj (conj p p) n,disj (disj n n) p],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [1,0,0] [0,0,1]))
        (ax [1,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,0,0] [1,0,1]))
        (ax [1,1] [1,0])))]),
  ([conj (conj p p) n,disj (disj n p) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [0,0,1]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,0,0] [1,1]))
        (ax [1,0,1] [1,0])))]),
  ([conj (conj p p) n,disj (disj p n) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [1,0,1]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [1,0,0] [1,1]))
        (ax [0,0,1] [1,0])))]),
  ([conj (conj p p) n,disj n (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [0,1,1]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [1,0,0] [0,1]))
        (ax [1,1,1] [1,0])))]),
  ([conj (conj p p) n,disj n (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1,1]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [1,0,0] [0,1]))
        (ax [0,1,1] [1,0])))]),
  ([conj (conj p p) n,disj n n,p],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [0,1])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1])) (ax [2] [1,0]))]),
  ([conj (conj p p) n,disj n p,n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [2]) (ax [1,0,0] [0,1])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [2])) (ax [1,1] [1,0]))]),
  ([conj (conj p p) n,disj n p],[
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [2,0,1]) (ax [1,0,0] [3,0,1]))
        (ax [1,1] [1,0])))]),
  ([conj (conj p p) n,disj p (disj n n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [1,0,0] [0,1,1]))
        (ax [0,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [1,0,0] [1,1,1]))
        (ax [0,1] [1,0])))]),
  ([conj (conj p p) n,disj p n,n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [2]) (ax [1,0,0] [1,1])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [2])) (ax [0,1] [1,0]))]),
  ([conj (conj p p) n,disj p n],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1,1]) (ax [1,0,0] [3,1,1]))
        (ax [0,1] [1,0])))]),
  ([conj (conj p p) n,n,n,p],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [1,0,0] [2])) (ax [3] [1,0])]),
  ([conj (conj p p) n,n,p],[
    con [1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1]) (ax [1,0,0] [3,1])) (ax [2] [1,0]))]),
  ([conj (conj p p) p,disj (disj n n) n],[
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [1,0,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [0,0,1]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [1,0,0] [1,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,0,0] [1,1]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,0,1]) (ax [1,0,0] [0,0,1]))
        (ax [1,0] [1,1]))),
    par [1] (par [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,0,1]) (ax [1,0,0] [1,0,1]))
        (ax [1,0] [1,1])))]),
  ([conj (conj p p) p,disj n (disj n n)],[
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [0,1,1]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [1,0,0] [0,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [1,0,0] [0,1]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1,1]) (ax [1,0,0] [0,1,1]))
        (ax [1,0] [0,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1,1]) (ax [1,0,0] [1,1,1]))
        (ax [1,0] [0,1])))]),
  ([conj (conj p p) p,disj n n,n],[
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [2]) (ax [1,0,0] [1,1])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [2]) (ax [1,0,0] [0,1])) (ax [1,0] [1,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [2])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [2])) (ax [1,0] [1,1])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [0,1])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1])) (ax [1,0] [2]))]),
  ([conj (conj p p) p,disj n n],[
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1,1]) (ax [1,0,0] [3,1,1]))
        (ax [1,0] [0,1]))),
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [2,0,1]) (ax [1,0,0] [3,0,1]))
        (ax [1,0] [1,1]))),
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [1,1]) (ax [1,0,0] [2,0,1]))
        (ax [1,0] [3,0,1]))),
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [0,1]) (ax [1,0,0] [2,1,1]))
        (ax [1,0] [3,1,1]))),
    par [1] (con [1,1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1,1]) (ax [1,0,0] [0,1]))
        (ax [1,0] [3,1,1]))),
    par [1] (con [0,1] (tens [0] (tens [0,0] (ax [0,0,0] [2,0,1]) (ax [1,0,0] [1,1]))
        (ax [1,0] [3,0,1])))]),
  ([conj (conj p p) p,n,n,n],[
    tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [1,0,0] [2])) (ax [1,0] [3])]),
  ([conj (conj p p) p,n,n],[
    con [1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1]) (ax [1,0,0] [3,1])) (ax [1,0] [2])),
    con [2] (tens [0] (tens [0,0] (ax [0,0,0] [1]) (ax [1,0,0] [2,2])) (ax [1,0] [3,2])),
    con [1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1]) (ax [1,0,0] [2])) (ax [1,0] [3,1]))]),
  ([conj (conj p p) p,n],[
    con [1] (con [3,1] (tens [0] (tens [0,0] (ax [0,0,0] [2,1]) (ax [1,0,0] [2,3,1]))
        (ax [1,0] [3,3,1])))]),
  ([conj (disj n n) (disj n p),conj p p],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [1,0,0]) (ax [1,1] [0,0,0]))) (par [1,0]
        (ax [1,1,0] [0,1,0])),
    tens [0] (par [0,0] (tens [1] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0]))) (par [1,0]
        (ax [1,1,0] [0,1,0]))]),
  ([conj (disj n n) (disj n p),disj p p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [0,1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [1,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [1,1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [0,1] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [1,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [0,1] [1,0,3,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,1] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,1] [1,0,3,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))]),
  ([conj (disj n n) (disj n p),p,p],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [2] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [2] [1,0,3,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))]),
  ([conj (disj n n) (disj n p),p],[
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (ax [2,1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [3,1] [0,1,3,0])))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [1,1,2,0] [0,0,3,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1] [1,0,2,0])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] n (ax [1,1,2,0] [0,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1] [1,0,2,0])) (inr [1,2,0] n (con [1,1,2,0]
        (tens [3,0] (inl [0,3,0] n (ax [2,1,1,2,0] [0,0,3,0])) (inl [1,3,0] p
        (ax [3,1,1,2,0] [0,1,3,0])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (ax [2,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [3,1] [0,1,3,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,1,2,0] [1,0,3,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] n (ax [1,1,2,0] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inr [1,2,0] n (con [1,1,2,0]
        (tens [3,0] (inr [0,3,0] n (ax [2,1,1,2,0] [1,0,3,0])) (inl [1,3,0] p
        (ax [3,1,1,2,0] [0,1,3,0])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (ax [2,1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [3,1] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (ax [2,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [3,1] [1,0,3,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))])]

def rows3c : Rows := [
  ([conj (disj n n) (disj p n),conj p p],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [1,0,0]) (ax [1,1] [0,0,0]))) (par [1,0]
        (ax [0,1,0] [1,1,0])),
    tens [0] (par [0,0] (tens [1] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0]))) (par [1,0]
        (ax [0,1,0] [1,1,0]))]),
  ([conj (disj n n) (disj p n),disj p p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [0,1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [0,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [1,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [0,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [1,1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [0,1] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [1,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [0,1] [1,0,3,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,1] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,1] [1,0,3,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj (disj n n) (disj p n),p,p],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [2] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [2] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [2] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [2] [1,0,3,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))]),
  ([conj (disj n n) (disj p n),p],[
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (ax [2,1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [3,1] [1,1,3,0])))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,1,2,0] [0,0,3,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1] [1,0,2,0])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] n (ax [0,1,2,0] [0,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1] [1,0,2,0])) (inl [1,2,0] n (con [0,1,2,0]
        (tens [3,0] (inl [0,3,0] n (ax [2,0,1,2,0] [0,0,3,0])) (inr [1,3,0] p
        (ax [3,0,1,2,0] [1,1,3,0])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (ax [2,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [3,1] [1,1,3,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [0,1,2,0] [1,0,3,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] n (ax [0,1,2,0] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [1] [0,0,2,0])) (inl [1,2,0] n (con [0,1,2,0]
        (tens [3,0] (inr [0,3,0] n (ax [2,0,1,2,0] [1,0,3,0])) (inr [1,3,0] p
        (ax [3,0,1,2,0] [1,1,3,0])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (ax [2,1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [3,1] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (ax [2,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [3,1] [1,0,3,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj (disj n n) (disj p p),disj n p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,1] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,1] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [1,1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [1,1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [0,1]))))))]),
  ([conj (disj n n) (disj p p),disj p n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [0,1] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [0,1] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1,1]))))))]),
  ([conj (disj n n) (disj p p),n,p],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [2] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [2] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [2] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [2] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1])))))]),
  ([conj (disj n n) n,conj p p,p],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [1,0,0]) (ax [1,1] [0,0,0]))) (ax [2] [1,0]),
    tens [0] (par [0,0] (tens [1] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0]))) (ax [2] [1,0])]),
  ([conj (disj n n) n,disj (conj p p) p],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,1] [1,0,0]) (ax [1,0,1] [0,0,0])))
        (ax [1,1] [1,0])),
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,0,0])))
        (ax [1,1] [1,0]))]),
  ([conj (disj n n) n,disj p (conj p p)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,1,1] [1,0,0]) (ax [1,1,1] [0,0,0])))
        (ax [0,1] [1,0])),
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [1,0,0])))
        (ax [0,1] [1,0]))]),
  ([conj (disj n n) p,conj p p,n],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [1,0,0]) (ax [1,1] [0,0,0]))) (ax [1,0] [2]),
    tens [0] (par [0,0] (tens [1] (ax [0,1] [0,0,0]) (ax [1,1] [1,0,0]))) (ax [1,0] [2])]),
  ([conj (disj n n) p,disj (conj p p) n],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,1] [1,0,0]) (ax [1,0,1] [0,0,0])))
        (ax [1,0] [1,1])),
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,0,0])))
        (ax [1,0] [1,1]))]),
  ([conj (disj n n) p,disj n (conj p p)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,1,1] [1,0,0]) (ax [1,1,1] [0,0,0])))
        (ax [1,0] [0,1])),
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [1,0,0])))
        (ax [1,0] [0,1]))]),
  ([conj (disj n n) p,disj n p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,1] [1,0,2,0])) (tens [3,0] (inl [0,3,0] n
        (ax [1,2,0] [0,0,3,0])) (ax [1,3,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [1,1] [0,0,2,0])) (tens [3,0] (inr [0,3,0] n
        (ax [1,2,0] [1,0,3,0])) (ax [1,3,0] [0,1]))))]),
  ([conj (disj n n) p,disj p n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [0,1] [1,0,2,0])) (tens [3,0] (inl [0,3,0] n
        (ax [1,2,0] [0,0,3,0])) (ax [1,3,0] [1,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,1] [0,0,2,0])) (tens [3,0] (inr [0,3,0] n
        (ax [1,2,0] [1,0,3,0])) (ax [1,3,0] [1,1]))))]),
  ([conj (disj n n) p,n,p],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [2] [1,0,2,0])) (tens [3,0] (inl [0,3,0] n
        (ax [1,2,0] [0,0,3,0])) (ax [1,3,0] [1]))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [2] [0,0,2,0])) (tens [3,0] (inr [0,3,0] n
        (ax [1,2,0] [1,0,3,0])) (ax [1,3,0] [1])))]),
  ([conj (disj n p) (conj n n),disj p p],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [0,1] [1,1,0]))),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1] [1,1,0])))]),
  ([conj (disj n p) (conj n n),p,p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [1] [0,1,0]) (ax [2] [1,1,0]))]),
  ([conj (disj n p) (conj n n),p],[
    con [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [2,1] [0,1,0])
        (ax [3,1] [1,1,0])))]),
  ([conj (disj n p) (conj n p),disj n p],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,1,0] [0,1])))]),
  ([conj (disj n p) (conj n p),disj p n],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,0] [1,1])))]),
  ([conj (disj n p) (conj n p),n,p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1,0] [1]))]),
  ([conj (disj n p) (conj p n),disj n p],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1] [1,1,0])))]),
  ([conj (disj n p) (conj p n),disj p n],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [0,1] [1,1,0])))]),
  ([conj (disj n p) (conj p n),n,p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [0,1,0] [1]) (ax [2] [1,1,0]))]),
  ([conj (disj n p) (conj p p),disj n n],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,1,0] [0,1]))),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,0] [1,1])))]),
  ([conj (disj n p) (conj p p),n,n],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [0,1,0] [1]) (ax [1,1,0] [2]))]),
  ([conj (disj n p) (conj p p),n],[
    con [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,0] (ax [0,1,0] [2,1])
        (ax [1,1,0] [3,1])))]),
  ([conj (disj n p) (disj n n),conj p p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (tens [1] (ax [0,1] [1,1,0])
        (ax [1,1] [0,1,0]))),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (tens [1] (ax [0,1] [0,1,0])
        (ax [1,1] [1,1,0])))]),
  ([conj (disj n p) (disj n n),disj p p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] n (ax [1,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [0,1] [1,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] n (ax [0,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [1,1] [0,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] n (ax [0,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [1,1] [1,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] n (ax [1,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [0,1] [0,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [1,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [1,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [0,1] [1,1,3,0]))))))]),
  ([conj (disj n p) (disj n n),p,p],[
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,3,0] n (ax [2] [0,1,3,0])))) (inr [1,2,0] n (ax [1] [1,1,2,0]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,3,0] n (ax [2] [1,1,3,0])))) (inl [1,2,0] n (ax [1] [0,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [2] [1,1,3,0])))))]),
  ([conj (disj n p) (disj n n),p],[
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,2,0] n (ax [1,0,3,0] [1,1,2,0])))) (inl [1,3,0] n (ax [1] [0,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [1] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (con [1,0,2,0] (tens [3,0] (inl [0,3,0] p
        (ax [2,1,0,2,0] [0,0,3,0])) (inr [1,3,0] n (ax [3,1,0,2,0] [1,1,3,0]))))) (inl [1,2,0] n
        (ax [1] [0,1,2,0]))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] n (ax [3,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [2,1] [1,1,2,0])))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] n (ax [3,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [2,1] [0,1,2,0])))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,2,0] n (ax [1,0,3,0] [0,1,2,0])))) (inr [1,3,0] n (ax [1] [1,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1] [1,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (con [1,0,2,0] (tens [3,0] (inl [0,3,0] p
        (ax [2,1,0,2,0] [0,0,3,0])) (inl [1,3,0] n (ax [3,1,0,2,0] [0,1,3,0]))))) (inr [1,2,0] n
        (ax [1] [1,1,2,0]))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] p (ax [2,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [3,1] [0,1,3,0])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] p (ax [2,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [3,1] [1,1,3,0]))))))]),
  ([conj (disj n p) (disj n p),conj n p],[
    tens [0] (par [0,0] (tens [1] (ax [1,0,0] [0,1]) (ax [1,1] [0,0,0]))) (par [1,0]
        (ax [1,1,0] [0,1,0])),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (tens [1] (ax [1,1,0] [0,1])
        (ax [1,1] [0,1,0])))]),
  ([conj (disj n p) (disj n p),conj p n],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1]))) (par [1,0]
        (ax [1,1,0] [0,1,0])),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (tens [1] (ax [0,1] [0,1,0])
        (ax [1,1,0] [1,1])))]),
  ([conj (disj n p) (disj n p),disj n p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,1])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [1,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [1,1,2,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1])))) (inl [1,2,0] p
        (ax [1,1] [0,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [1,1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [1,1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [1,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))]),
  ([conj (disj n p) (disj n p),disj p n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1,1])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [1,1,2,0] [1,1])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [1,1])))) (inl [1,2,0] p
        (ax [0,1] [0,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))]),
  ([conj (disj n p) (disj n p),n,p],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,3,0] p (ax [2] [0,1,3,0])))) (inr [1,2,0] n (ax [1,1,2,0] [1]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,3,0] n (ax [1,1,3,0] [1])))) (inl [1,2,0] p (ax [2] [0,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [2] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [1]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [2] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [2] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))]),
  ([conj (disj n p) (disj n p),n],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (inr [1,2,0] n (con [1,1,2,0]
        (tens [3,0] (inl [0,3,0] p (ax [2,1,1,2,0] [0,0,3,0])) (inl [1,3,0] p
        (ax [3,1,1,2,0] [0,1,3,0])))))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (par [1,3,0] (ax [1,1,3,0] [0,1,3,0])))) (inr [1,2,0] n (ax [1,1,2,0] [1]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,3,0] n (ax [1,1,3,0] [1])))) (par [1,2,0] (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,2,0] p (ax [1,0,3,0] [0,1,2,0])))) (inr [1,3,0] n (ax [1,1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [1]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (con [1,0,2,0] (tens [3,0] (inl [0,3,0] p
        (ax [2,1,0,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [3,1,0,2,0] [0,1,3,0]))))) (inr [1,2,0] n
        (ax [1,1,2,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))]),
  ([conj (disj n p) (disj n p),p],[
    con [0] (tens [3,0] (inl [0,3,0] p (con [0,0,3,0] (tens [2,0] (inr [0,2,0] n
        (ax [1,0,2,0] [2,0,0,3,0])) (inr [1,2,0] n (ax [1,1,2,0] [3,0,0,3,0]))))) (inl [1,3,0] p
        (ax [1] [0,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [1] [0,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,3,0] n (ax [1,1,3,0] [0,0,2,0])))) (inl [1,2,0] p (ax [1] [0,1,2,0]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,3,0] p (ax [1] [0,1,3,0])))) (par [1,2,0] (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (par [1,3,0] (ax [1,1,3,0] [0,1,3,0])))) (inl [1,2,0] p (ax [1] [0,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inl [1,2,0] p (con [0,1,2,0]
        (tens [3,0] (inr [0,3,0] n (ax [1,0,3,0] [2,0,1,2,0])) (inr [1,3,0] n
        (ax [1,1,3,0] [3,0,1,2,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (par [0,3,0] (ax [1,0,3,0] [0,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (par [0,3,0] (ax [1,0,3,0] [0,0,3,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))]),
  ([conj (disj n p) (disj n p)],[
    con [0] (tens [3,0] (inl [0,3,0] p (con [0,0,3,0] (tens [2,0] (inr [0,2,0] n
        (ax [1,0,2,0] [2,0,0,3,0])) (inr [1,2,0] n (ax [1,1,2,0] [3,0,0,3,0]))))) (par [1,3,0]
        (ax [1,1,3,0] [0,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,3,0] n (ax [1,1,3,0] [0,0,2,0])))) (par [1,2,0] (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] n (con [1,1,2,0]
        (tens [3,0] (inl [0,3,0] p (ax [2,1,1,2,0] [0,0,3,0])) (inl [1,3,0] p
        (ax [3,1,1,2,0] [0,1,3,0])))))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (par [1,3,0] (ax [1,1,3,0] [0,1,3,0])))) (par [1,2,0] (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,2,0] p (ax [1,0,3,0] [0,1,2,0])))) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (con [1,0,2,0] (tens [3,0] (inl [0,3,0] p
        (ax [2,1,0,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [3,1,0,2,0] [0,1,3,0]))))) (par [1,2,0]
        (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] p (con [0,1,2,0]
        (tens [3,0] (inr [0,3,0] n (ax [1,0,3,0] [2,0,1,2,0])) (inr [1,3,0] n
        (ax [1,1,3,0] [3,0,1,2,0])))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1,2,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (par [0,3,0] (ax [1,0,3,0] [0,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))]),
  ([conj (disj n p) (disj p n),conj n p],[
    tens [0] (par [0,0] (tens [1] (ax [1,0,0] [0,1]) (ax [1,1] [0,0,0]))) (par [1,0]
        (ax [0,1,0] [1,1,0])),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (tens [1] (ax [0,1,0] [0,1])
        (ax [1,1] [1,1,0])))]),
  ([conj (disj n p) (disj p n),conj p n],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1]))) (par [1,0]
        (ax [0,1,0] [1,1,0])),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (tens [1] (ax [0,1] [1,1,0])
        (ax [0,1,0] [1,1])))]),
  ([conj (disj n p) (disj p n),disj n p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,1])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [0,1,2,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [0,1])))) (inr [1,2,0] p
        (ax [1,1] [1,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [1,1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [1,1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [1,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [0,1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj (disj n p) (disj p n),disj p n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1,1])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [0,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [0,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [0,1,2,0] [1,1])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1])))) (inr [1,2,0] p
        (ax [0,1] [1,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj (disj n p) (disj p n),n,p],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [2] [1,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,3,0] p (ax [2] [1,1,3,0])))) (inl [1,2,0] n (ax [0,1,2,0] [1]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,3,0] n (ax [0,1,3,0] [1])))) (inr [1,2,0] p (ax [2] [1,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [2] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [1]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [2] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [2] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))]),
  ([conj (disj n p) (disj p n),n],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (inl [1,2,0] n (con [0,1,2,0]
        (tens [3,0] (inl [0,3,0] p (ax [2,0,1,2,0] [0,0,3,0])) (inr [1,3,0] p
        (ax [3,0,1,2,0] [1,1,3,0])))))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (par [1,3,0] (ax [0,1,3,0] [1,1,3,0])))) (inl [1,2,0] n (ax [0,1,2,0] [1]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,3,0] n (ax [0,1,3,0] [1])))) (par [1,2,0] (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,2,0] p (ax [1,0,3,0] [1,1,2,0])))) (inl [1,3,0] n (ax [0,1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [1]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (con [1,0,2,0] (tens [3,0] (inl [0,3,0] p
        (ax [2,1,0,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [3,1,0,2,0] [1,1,3,0]))))) (inl [1,2,0] n
        (ax [0,1,2,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))]),
  ([conj (disj n p) (disj p n),p],[
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,3,0] p (ax [1] [1,1,3,0])))) (par [1,2,0] (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (par [1,3,0] (ax [0,1,3,0] [1,1,3,0])))) (inr [1,2,0] p (ax [1] [1,1,2,0]))),
    con [0] (tens [3,0] (inl [0,3,0] p (con [0,0,3,0] (tens [2,0] (inr [0,2,0] n
        (ax [1,0,2,0] [2,0,0,3,0])) (inl [1,2,0] n (ax [0,1,2,0] [3,0,0,3,0]))))) (inr [1,3,0] p
        (ax [1] [1,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1] [1,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,3,0] n (ax [0,1,3,0] [0,0,2,0])))) (inr [1,2,0] p (ax [1] [1,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inr [1,2,0] p (con [1,1,2,0]
        (tens [3,0] (inr [0,3,0] n (ax [1,0,3,0] [2,1,1,2,0])) (inl [1,3,0] n
        (ax [0,1,3,0] [3,1,1,2,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (par [0,3,0] (ax [1,0,3,0] [0,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (par [0,3,0] (ax [1,0,3,0] [0,0,3,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))]),
  ([conj (disj n p) (disj p n)],[
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (par [1,3,0] (ax [0,1,3,0] [1,1,3,0])))) (par [1,2,0] (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [3,0] (inl [0,3,0] p (con [0,0,3,0] (tens [2,0] (inr [0,2,0] n
        (ax [1,0,2,0] [2,0,0,3,0])) (inl [1,2,0] n (ax [0,1,2,0] [3,0,0,3,0]))))) (par [1,3,0]
        (ax [0,1,3,0] [1,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,3,0] n (ax [0,1,3,0] [0,0,2,0])))) (par [1,2,0] (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] n (con [0,1,2,0]
        (tens [3,0] (inl [0,3,0] p (ax [2,0,1,2,0] [0,0,3,0])) (inr [1,3,0] p
        (ax [3,0,1,2,0] [1,1,3,0])))))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,2,0] p (ax [1,0,3,0] [1,1,2,0])))) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (con [1,0,2,0] (tens [3,0] (inl [0,3,0] p
        (ax [2,1,0,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [3,1,0,2,0] [1,1,3,0]))))) (par [1,2,0]
        (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] p (con [1,1,2,0]
        (tens [3,0] (inr [0,3,0] n (ax [1,0,3,0] [2,1,1,2,0])) (inl [1,3,0] n
        (ax [0,1,3,0] [3,1,1,2,0])))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] n (ax [1,0,3,0] [1,1,2,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (par [0,3,0] (ax [1,0,3,0] [0,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))]),
  ([conj (disj n p) (disj p p),conj n n],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (tens [1] (ax [1,1,0] [0,1])
        (ax [0,1,0] [1,1]))),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (par [1,0] (tens [1] (ax [0,1,0] [0,1])
        (ax [1,1,0] [1,1])))]),
  ([conj (disj n p) (disj p p),disj n n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1,1])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,1])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1,1])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,1])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [0,1])))) (inr [1,2,0] p
        (ax [1,1,2,0] [1,1])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1,1])))) (inl [1,2,0] p
        (ax [0,1,2,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1,1])))) (inr [1,2,0] p
        (ax [1,1,2,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [0,1])))) (inl [1,2,0] p
        (ax [0,1,2,0] [1,1]))))]),
  ([conj (disj n p) (disj p p),n,n],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [2]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [2]))))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,3,0] p (ax [0,1,3,0] [2])))) (inr [1,2,0] p (ax [1,1,2,0] [1]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,3,0] p (ax [1,1,3,0] [2])))) (inl [1,2,0] p (ax [0,1,2,0] [1])))]),
  ([conj (disj n p) (disj p p),n],[
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [2,1])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [3,1])))))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [2,1])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [3,1])))))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [3,1])))) (inr [1,2,0] p
        (ax [1,1,2,0] [2,1])))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [3,1])))) (inl [1,2,0] p
        (ax [0,1,2,0] [2,1])))),
    con [0] (tens [3,0] (inl [0,3,0] p (con [0,0,3,0] (tens [2,0] (inr [0,2,0] n
        (ax [1,0,2,0] [2,0,0,3,0])) (inr [1,2,0] p (ax [1,1,2,0] [3,0,0,3,0]))))) (inl [1,3,0] p
        (ax [0,1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [1,1,2,0] [0,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inr [1,3,0] p (ax [1,1,3,0] [0,0,2,0])))) (inl [1,2,0] p (ax [0,1,2,0] [1]))),
    con [0] (tens [3,0] (inl [0,3,0] p (con [0,0,3,0] (tens [2,0] (inr [0,2,0] n
        (ax [1,0,2,0] [2,0,0,3,0])) (inl [1,2,0] p (ax [0,1,2,0] [3,0,0,3,0]))))) (inr [1,3,0] p
        (ax [1,1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,1,2,0] [0,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (inl [1,3,0] p (ax [0,1,3,0] [0,0,2,0])))) (inr [1,2,0] p (ax [1,1,2,0] [1])))]),
  ([conj (disj n p) n,conj (disj n p) p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (par [0,1] (ax [1,0,1] [0,0,1]))
        (ax [1,1] [1,0]))]),
  ([conj (disj n p) n,conj (disj p n) p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (par [0,1] (ax [0,0,1] [1,0,1]))
        (ax [1,1] [1,0]))]),
  ([conj (disj n p) n,conj n p,p],[
    tens [0] (par [0,0] (tens [1] (ax [1,0,0] [0,1]) (ax [1,1] [0,0,0]))) (ax [2] [1,0]),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [2] [0,1]) (ax [1,1] [1,0]))]),
  ([conj (disj n p) n,conj p (disj n p)],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [0,1] [1,0]) (par [1,1]
        (ax [1,1,1] [0,1,1])))]),
  ([conj (disj n p) n,conj p (disj p n)],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [0,1] [1,0]) (par [1,1]
        (ax [0,1,1] [1,1,1])))]),
  ([conj (disj n p) n,conj p n,p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [0,1] [1,0]) (ax [2] [1,1])),
    tens [0] (par [0,0] (tens [1] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1]))) (ax [2] [1,0])]),
  ([conj (disj n p) n,conj p p,n],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [0,1] [1,0]) (ax [1,1] [2])),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [0,1] [2]) (ax [1,1] [1,0]))]),
  ([conj (disj n p) n,conj p p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (con [1,0] (tens [1] (ax [0,1] [2,1,0])
        (ax [1,1] [3,1,0])))])]

def rows3d : Rows := [
  ([conj (disj n p) n,disj (conj n p) p],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [1,0,0] [0,0,1]) (ax [1,0,1] [0,0,0])))
        (ax [1,1] [1,0])),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [0,1] (ax [1,1] [0,0,1])
        (ax [1,0,1] [1,0])))]),
  ([conj (disj n p) n,disj (conj p n) p],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,1] [1,0,1]))),
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,0,1])))
        (ax [1,1] [1,0]))]),
  ([conj (disj n p) n,disj (conj p p) n],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,1] [1,1]))),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [0,1] (ax [0,0,1] [1,1])
        (ax [1,0,1] [1,0])))]),
  ([conj (disj n p) n,disj n (conj p p)],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,1,1] [0,1]))),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,1] (ax [0,1,1] [0,1])
        (ax [1,1,1] [1,0])))]),
  ([conj (disj n p) n,disj p (conj n p)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [1,0,0] [0,1,1]) (ax [1,1,1] [0,0,0])))
        (ax [0,1] [1,0])),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,1,1] [1,0])))]),
  ([conj (disj n p) n,disj p (conj p n)],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [0,1] [1,1,1]))),
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [1,1,1])))
        (ax [0,1] [1,0]))]),
  ([conj (disj n p) n,disj p p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (ax [0,1] [1,3,0]))) (ax [1,1] [1,2,0]))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (ax [1,1] [1,3,0]))) (ax [0,1] [1,2,0]))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,1] [0,0,2,0])) (tens [3,0] (inr [0,3,0] n
        (ax [1,0,3,0] [1,2,0])) (ax [1,1] [1,3,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [1,1] [0,0,2,0])) (tens [3,0] (inr [0,3,0] n
        (ax [1,0,3,0] [1,2,0])) (ax [0,1] [1,3,0]))))]),
  ([conj (disj n p) n,p,p],[
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (ax [2] [1,3,0]))) (ax [1] [1,2,0])),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [1] [0,0,2,0])) (tens [3,0] (inr [0,3,0] n
        (ax [1,0,3,0] [1,2,0])) (ax [2] [1,3,0])))]),
  ([conj (disj n p) n,p],[
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (ax [3,1] [1,3,0]))) (ax [2,1] [1,2,0]))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,0,3,0]))
        (ax [1,0,3,0] [1,2,0]))) (ax [1] [1,3,0])),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (tens [3,0] (inr [0,3,0] n
        (ax [1,0,3,0] [1,2,0])) (ax [1] [1,3,0]))),
    con [0] (tens [2,0] (inr [0,2,0] n (con [1,0,2,0] (tens [3,0] (inl [0,3,0] p
        (ax [2,1,0,2,0] [0,0,3,0])) (ax [3,1,0,2,0] [1,3,0])))) (ax [1] [1,2,0])),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] p (ax [2,1] [0,0,2,0])) (tens [3,0] (inr [0,3,0] n
        (ax [1,0,3,0] [1,2,0])) (ax [3,1] [1,3,0]))))]),
  ([conj (disj n p) p,conj (disj p n) n],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (par [0,1] (ax [0,0,1] [1,0,1]))
        (ax [1,0] [1,1]))]),
  ([conj (disj n p) p,conj n (disj n p)],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [1,0] [0,1]) (par [1,1]
        (ax [1,1,1] [0,1,1])))]),
  ([conj (disj n p) p,conj n (disj p n)],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [1,0] [0,1]) (par [1,1]
        (ax [0,1,1] [1,1,1])))]),
  ([conj (disj n p) p,conj n n,p],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [1,0] [0,1]) (ax [2] [1,1])),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [2] [0,1]) (ax [1,0] [1,1]))]),
  ([conj (disj n p) p,conj n n],[
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (con [1,0] (tens [1] (ax [2,1,0] [0,1])
        (ax [3,1,0] [1,1])))]),
  ([conj (disj n p) p,conj n p,n],[
    tens [0] (par [0,0] (tens [1] (ax [1,0,0] [0,1]) (ax [1,1] [0,0,0]))) (ax [1,0] [2]),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [1,0] [0,1]) (ax [1,1] [2]))]),
  ([conj (disj n p) p,conj p n,n],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [0,0,0]) (ax [1,0,0] [1,1]))) (ax [1,0] [2]),
    tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1] (ax [0,1] [2]) (ax [1,0] [1,1]))]),
  ([conj (disj n p) p,disj (conj n n) p],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,1] [1,0,1]))),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [0,1] (ax [1,1] [0,0,1])
        (ax [1,0] [1,0,1])))]),
  ([conj (disj n p) p,disj (conj n p) n],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [1,0,0] [0,0,1]) (ax [1,0,1] [0,0,0])))
        (ax [1,0] [1,1])),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,0,1] [1,1])))]),
  ([conj (disj n p) p,disj (conj p n) n],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0,0] [1,0,1])))
        (ax [1,0] [1,1])),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [0,1] (ax [0,0,1] [1,1])
        (ax [1,0] [1,0,1])))]),
  ([conj (disj n p) p,disj n (conj n p)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [1,0,0] [0,1,1]) (ax [1,1,1] [0,0,0])))
        (ax [1,0] [0,1])),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,1,1] [0,1])))]),
  ([conj (disj n p) p,disj n (conj p n)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,0,0] [1,1,1])))
        (ax [1,0] [0,1])),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,1] (ax [0,1,1] [0,1])
        (ax [1,0] [1,1,1])))]),
  ([conj (disj n p) p,disj n n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1,1])) (tens [3,0] (inl [0,3,0] p
        (ax [1,2,0] [0,0,3,0])) (ax [1,3,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [0,1])) (tens [3,0] (inl [0,3,0] p
        (ax [1,2,0] [0,0,3,0])) (ax [1,3,0] [1,1])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (ax [1,3,0] [0,1]))) (ax [1,2,0] [1,1]))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (ax [1,3,0] [1,1]))) (ax [1,2,0] [0,1])))]),
  ([conj (disj n p) p,disj p (conj n n)],[
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [0,1] [1,1,1]))),
    par [1] (tens [0] (par [0,0] (ax [1,0,0] [0,0,0])) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,0] [1,1,1])))]),
  ([conj (disj n p) p,n,n],[
    con [0] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [1])) (tens [3,0] (inl [0,3,0] p
        (ax [1,2,0] [0,0,3,0])) (ax [1,3,0] [2]))),
    con [0] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (ax [1,3,0] [2]))) (ax [1,2,0] [1]))]),
  ([conj (disj n p) p,n],[
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (ax [1,0,2,0] [2,1])) (tens [3,0] (inl [0,3,0] p
        (ax [1,2,0] [0,0,3,0])) (ax [1,3,0] [3,1])))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] n (tens [3,0] (inl [0,3,0] p
        (ax [1,0,2,0] [0,0,3,0])) (ax [1,3,0] [3,1]))) (ax [1,2,0] [2,1]))),
    con [0] (tens [3,0] (inl [0,3,0] p (con [0,0,3,0] (tens [2,0] (inr [0,2,0] n
        (ax [1,0,2,0] [2,0,0,3,0])) (ax [1,2,0] [3,0,0,3,0])))) (ax [1,3,0] [1])),
    con [0] (tens [2,0] (par [0,2,0] (ax [1,0,2,0] [0,0,2,0])) (tens [3,0] (inl [0,3,0] p
        (ax [1,2,0] [0,0,3,0])) (ax [1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inl [0,3,0] p (ax [1,0,2,0] [0,0,3,0]))
        (ax [1,3,0] [0,0,2,0]))) (ax [1,2,0] [1]))]),
  ([conj (disj p n) (conj n n),disj p p],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [0,1] [1,1,0]))),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1] [1,1,0])))]),
  ([conj (disj p n) (conj n n),p,p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [1] [0,1,0]) (ax [2] [1,1,0]))]),
  ([conj (disj p n) (conj n n),p],[
    con [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [2,1] [0,1,0])
        (ax [3,1] [1,1,0])))]),
  ([conj (disj p n) (conj n p),disj n p],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,1,0] [0,1])))]),
  ([conj (disj p n) (conj n p),disj p n],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,0] [1,1])))]),
  ([conj (disj p n) (conj n p),n,p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1,0] [1]))]),
  ([conj (disj p n) (conj p n),disj n p],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1] [1,1,0])))]),
  ([conj (disj p n) (conj p n),disj p n],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [0,1] [1,1,0])))]),
  ([conj (disj p n) (conj p n),n,p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [0,1,0] [1]) (ax [2] [1,1,0]))]),
  ([conj (disj p n) (conj p p),disj n n],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,1,0] [0,1]))),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,0] [1,1])))]),
  ([conj (disj p n) (conj p p),n,n],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [0,1,0] [1]) (ax [1,1,0] [2]))]),
  ([conj (disj p n) (conj p p),n],[
    con [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (ax [0,1,0] [2,1])
        (ax [1,1,0] [3,1])))]),
  ([conj (disj p n) (disj n n),conj p p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (tens [1] (ax [0,1] [1,1,0])
        (ax [1,1] [0,1,0]))),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (tens [1] (ax [0,1] [0,1,0])
        (ax [1,1] [1,1,0])))]),
  ([conj (disj p n) (disj n n),disj p p],[
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] n (ax [1,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [0,1] [1,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] n (ax [0,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [1,1] [0,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] n (ax [0,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [1,1] [1,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] n (ax [1,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [0,1] [0,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [0,1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [0,1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [0,1] [1,1,3,0]))))))]),
  ([conj (disj p n) (disj n n),p,p],[
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,3,0] n (ax [2] [0,1,3,0])))) (inr [1,2,0] n (ax [1] [1,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,3,0] n (ax [2] [1,1,3,0])))) (inl [1,2,0] n (ax [1] [0,1,2,0]))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [2] [1,1,3,0])))))]),
  ([conj (disj p n) (disj n n),p],[
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,2,0] n (ax [0,0,3,0] [1,1,2,0])))) (inl [1,3,0] n (ax [1] [0,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [1] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (con [0,0,2,0] (tens [3,0] (inr [0,3,0] p
        (ax [2,0,0,2,0] [1,0,3,0])) (inr [1,3,0] n (ax [3,0,0,2,0] [1,1,3,0]))))) (inl [1,2,0] n
        (ax [1] [0,1,2,0]))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] n (ax [3,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [2,1] [1,1,2,0])))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] n (ax [3,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [2,1] [0,1,2,0])))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,2,0] n (ax [0,0,3,0] [0,1,2,0])))) (inr [1,3,0] n (ax [1] [1,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (con [0,0,2,0] (tens [3,0] (inr [0,3,0] p
        (ax [2,0,0,2,0] [1,0,3,0])) (inl [1,3,0] n (ax [3,0,0,2,0] [0,1,3,0]))))) (inr [1,2,0] n
        (ax [1] [1,1,2,0]))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] p (ax [2,1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [3,1] [0,1,3,0])))))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] p (ax [2,1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [3,1] [1,1,3,0]))))))]),
  ([conj (disj p n) (disj n p),conj n p],[
    tens [0] (par [0,0] (tens [1] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0]))) (par [1,0]
        (ax [1,1,0] [0,1,0])),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (tens [1] (ax [1,1,0] [0,1])
        (ax [1,1] [0,1,0])))]),
  ([conj (disj p n) (disj n p),conj p n],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [1,0,0]) (ax [0,0,0] [1,1]))) (par [1,0]
        (ax [1,1,0] [0,1,0])),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (tens [1] (ax [0,1] [0,1,0])
        (ax [1,1,0] [1,1])))]),
  ([conj (disj p n) (disj n p),disj n p],[
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [0,1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [1,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [1,1,2,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1])))) (inl [1,2,0] p
        (ax [1,1] [0,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,1] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,1] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))]),
  ([conj (disj p n) (disj n p),disj p n],[
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1] [0,1,3,0])))) (inr [1,2,0] n
        (ax [1,1,2,0] [1,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [1,1])))) (inl [1,2,0] p
        (ax [0,1] [0,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [0,1] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [0,1] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [0,1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))]),
  ([conj (disj p n) (disj n p),n,p],[
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,3,0] p (ax [2] [0,1,3,0])))) (inr [1,2,0] n (ax [1,1,2,0] [1]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,3,0] n (ax [1,1,3,0] [1])))) (inl [1,2,0] p (ax [2] [0,1,2,0]))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [2] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [1]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [2] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [2] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))]),
  ([conj (disj p n) (disj n p),n],[
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (inr [1,2,0] n (con [1,1,2,0]
        (tens [3,0] (inr [0,3,0] p (ax [2,1,1,2,0] [1,0,3,0])) (inl [1,3,0] p
        (ax [3,1,1,2,0] [0,1,3,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (par [1,3,0] (ax [1,1,3,0] [0,1,3,0])))) (inr [1,2,0] n (ax [1,1,2,0] [1]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,3,0] n (ax [1,1,3,0] [1])))) (par [1,2,0] (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,2,0] p (ax [0,0,3,0] [0,1,2,0])))) (inr [1,3,0] n (ax [1,1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [1]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (con [0,0,2,0] (tens [3,0] (inr [0,3,0] p
        (ax [2,0,0,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [3,0,0,2,0] [0,1,3,0]))))) (inr [1,2,0] n
        (ax [1,1,2,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))]),
  ([conj (disj p n) (disj n p),p],[
    con [0] (tens [3,0] (inr [0,3,0] p (con [1,0,3,0] (tens [2,0] (inl [0,2,0] n
        (ax [0,0,2,0] [2,1,0,3,0])) (inr [1,2,0] n (ax [1,1,2,0] [3,1,0,3,0]))))) (inl [1,3,0] p
        (ax [1] [0,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [1] [0,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,3,0] n (ax [1,1,3,0] [1,0,2,0])))) (inl [1,2,0] p (ax [1] [0,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,3,0] p (ax [1] [0,1,3,0])))) (par [1,2,0] (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (par [1,3,0] (ax [1,1,3,0] [0,1,3,0])))) (inl [1,2,0] p (ax [1] [0,1,2,0]))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inl [1,2,0] p (con [0,1,2,0]
        (tens [3,0] (inl [0,3,0] n (ax [0,0,3,0] [2,0,1,2,0])) (inr [1,3,0] n
        (ax [1,1,3,0] [3,0,1,2,0])))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (par [0,3,0] (ax [0,0,3,0] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (par [0,3,0] (ax [0,0,3,0] [1,0,3,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))]),
  ([conj (disj p n) (disj n p)],[
    con [0] (tens [3,0] (inr [0,3,0] p (con [1,0,3,0] (tens [2,0] (inl [0,2,0] n
        (ax [0,0,2,0] [2,1,0,3,0])) (inr [1,2,0] n (ax [1,1,2,0] [3,1,0,3,0]))))) (par [1,3,0]
        (ax [1,1,3,0] [0,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,3,0] n (ax [1,1,3,0] [1,0,2,0])))) (par [1,2,0] (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] n (con [1,1,2,0]
        (tens [3,0] (inr [0,3,0] p (ax [2,1,1,2,0] [1,0,3,0])) (inl [1,3,0] p
        (ax [3,1,1,2,0] [0,1,3,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (par [1,3,0] (ax [1,1,3,0] [0,1,3,0])))) (par [1,2,0] (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,2,0] p (ax [0,0,3,0] [0,1,2,0])))) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (con [0,0,2,0] (tens [3,0] (inr [0,3,0] p
        (ax [2,0,0,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [3,0,0,2,0] [0,1,3,0]))))) (par [1,2,0]
        (ax [1,1,2,0] [0,1,2,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] p (con [0,1,2,0]
        (tens [3,0] (inl [0,3,0] n (ax [0,0,3,0] [2,0,1,2,0])) (inr [1,3,0] n
        (ax [1,1,3,0] [3,0,1,2,0])))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1,2,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (par [0,3,0] (ax [0,0,3,0] [1,0,3,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))]),
  ([conj (disj p n) (disj p n),conj n p],[
    tens [0] (par [0,0] (tens [1] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0]))) (par [1,0]
        (ax [0,1,0] [1,1,0])),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (tens [1] (ax [0,1,0] [0,1])
        (ax [1,1] [1,1,0])))]),
  ([conj (disj p n) (disj p n),conj p n],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [1,0,0]) (ax [0,0,0] [1,1]))) (par [1,0]
        (ax [0,1,0] [1,1,0])),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (tens [1] (ax [0,1] [1,1,0])
        (ax [0,1,0] [1,1])))]),
  ([conj (disj p n) (disj p n),disj n p],[
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [0,1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [0,1,2,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [0,1])))) (inr [1,2,0] p
        (ax [1,1] [1,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,1] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,1] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [0,1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj (disj p n) (disj p n),disj p n],[
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [0,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [0,1] [1,1,3,0])))) (inl [1,2,0] n
        (ax [0,1,2,0] [1,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1])))) (inr [1,2,0] p
        (ax [0,1] [1,1,2,0])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [0,1] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [0,1] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [0,1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj (disj p n) (disj p n),n,p],[
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [2] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,3,0] p (ax [2] [1,1,3,0])))) (inl [1,2,0] n (ax [0,1,2,0] [1]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,3,0] n (ax [0,1,3,0] [1])))) (inr [1,2,0] p (ax [2] [1,1,2,0]))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [2] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [1]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [2] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [2] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))]),
  ([conj (disj p n) (disj p n),n],[
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (inl [1,2,0] n (con [0,1,2,0]
        (tens [3,0] (inr [0,3,0] p (ax [2,0,1,2,0] [1,0,3,0])) (inr [1,3,0] p
        (ax [3,0,1,2,0] [1,1,3,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (par [1,3,0] (ax [0,1,3,0] [1,1,3,0])))) (inl [1,2,0] n (ax [0,1,2,0] [1]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,3,0] n (ax [0,1,3,0] [1])))) (par [1,2,0] (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,2,0] p (ax [0,0,3,0] [1,1,2,0])))) (inl [1,3,0] n (ax [0,1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [1]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (con [0,0,2,0] (tens [3,0] (inr [0,3,0] p
        (ax [2,0,0,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [3,0,0,2,0] [1,1,3,0]))))) (inl [1,2,0] n
        (ax [0,1,2,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))]),
  ([conj (disj p n) (disj p n),p],[
    con [0] (tens [3,0] (inr [0,3,0] p (con [1,0,3,0] (tens [2,0] (inl [0,2,0] n
        (ax [0,0,2,0] [2,1,0,3,0])) (inl [1,2,0] n (ax [0,1,2,0] [3,1,0,3,0]))))) (inr [1,3,0] p
        (ax [1] [1,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1] [1,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,3,0] n (ax [0,1,3,0] [1,0,2,0])))) (inr [1,2,0] p (ax [1] [1,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,3,0] p (ax [1] [1,1,3,0])))) (par [1,2,0] (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (par [1,3,0] (ax [0,1,3,0] [1,1,3,0])))) (inr [1,2,0] p (ax [1] [1,1,2,0]))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inr [1,2,0] p (con [1,1,2,0]
        (tens [3,0] (inl [0,3,0] n (ax [0,0,3,0] [2,1,1,2,0])) (inl [1,3,0] n
        (ax [0,1,3,0] [3,1,1,2,0])))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (par [0,3,0] (ax [0,0,3,0] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (par [0,3,0] (ax [0,0,3,0] [1,0,3,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))]),
  ([conj (disj p n) (disj p n)],[
    con [0] (tens [3,0] (inr [0,3,0] p (con [1,0,3,0] (tens [2,0] (inl [0,2,0] n
        (ax [0,0,2,0] [2,1,0,3,0])) (inl [1,2,0] n (ax [0,1,2,0] [3,1,0,3,0]))))) (par [1,3,0]
        (ax [0,1,3,0] [1,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,3,0] n (ax [0,1,3,0] [1,0,2,0])))) (par [1,2,0] (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] n (con [0,1,2,0]
        (tens [3,0] (inr [0,3,0] p (ax [2,0,1,2,0] [1,0,3,0])) (inr [1,3,0] p
        (ax [3,0,1,2,0] [1,1,3,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (par [1,3,0] (ax [0,1,3,0] [1,1,3,0])))) (par [1,2,0] (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,2,0] p (ax [0,0,3,0] [1,1,2,0])))) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (con [0,0,2,0] (tens [3,0] (inr [0,3,0] p
        (ax [2,0,0,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [3,0,0,2,0] [1,1,3,0]))))) (par [1,2,0]
        (ax [0,1,2,0] [1,1,2,0]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] p (con [1,1,2,0]
        (tens [3,0] (inl [0,3,0] n (ax [0,0,3,0] [2,1,1,2,0])) (inl [1,3,0] n
        (ax [0,1,3,0] [3,1,1,2,0])))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] n (ax [0,0,3,0] [1,1,2,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (par [0,3,0] (ax [0,0,3,0] [1,0,3,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))]),
  ([conj (disj p n) (disj p p),conj n n],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (tens [1] (ax [1,1,0] [0,1])
        (ax [0,1,0] [1,1]))),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (par [1,0] (tens [1] (ax [0,1,0] [0,1])
        (ax [1,1,0] [1,1])))]),
  ([conj (disj p n) (disj p p),disj n n],[
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [0,1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [0,1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [0,1])))) (inr [1,2,0] p
        (ax [1,1,2,0] [1,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1,1])))) (inl [1,2,0] p
        (ax [0,1,2,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1,1])))) (inr [1,2,0] p
        (ax [1,1,2,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [0,1])))) (inl [1,2,0] p
        (ax [0,1,2,0] [1,1]))))]),
  ([conj (disj p n) (disj p p),n,n],[
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [2]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [2]))))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,3,0] p (ax [0,1,3,0] [2])))) (inr [1,2,0] p (ax [1,1,2,0] [1]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,3,0] p (ax [1,1,3,0] [2])))) (inl [1,2,0] p (ax [0,1,2,0] [1])))])]

def rows3e : Rows := [
  ([conj (disj p n) (disj p p),n],[
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [2,1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [3,1])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [2,1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [3,1])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [3,1])))) (inr [1,2,0] p
        (ax [1,1,2,0] [2,1])))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [3,1])))) (inl [1,2,0] p
        (ax [0,1,2,0] [2,1])))),
    con [0] (tens [3,0] (inr [0,3,0] p (con [1,0,3,0] (tens [2,0] (inl [0,2,0] n
        (ax [0,0,2,0] [2,1,0,3,0])) (inr [1,2,0] p (ax [1,1,2,0] [3,1,0,3,0]))))) (inl [1,3,0] p
        (ax [0,1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,1,2,0] [1,0,3,0])) (inl [1,3,0] p (ax [0,1,3,0] [1]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inr [1,3,0] p (ax [1,1,3,0] [1,0,2,0])))) (inl [1,2,0] p (ax [0,1,2,0] [1]))),
    con [0] (tens [3,0] (inr [0,3,0] p (con [1,0,3,0] (tens [2,0] (inl [0,2,0] n
        (ax [0,0,2,0] [2,1,0,3,0])) (inl [1,2,0] p (ax [0,1,2,0] [3,1,0,3,0]))))) (inr [1,3,0] p
        (ax [1,1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [0,1,2,0] [1,0,3,0])) (inr [1,3,0] p (ax [1,1,3,0] [1]))))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (inl [1,3,0] p (ax [0,1,3,0] [1,0,2,0])))) (inr [1,2,0] p (ax [1,1,2,0] [1])))]),
  ([conj (disj p n) n,conj (disj p n) p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (par [0,1] (ax [0,0,1] [1,0,1]))
        (ax [1,1] [1,0]))]),
  ([conj (disj p n) n,conj n p,p],[
    tens [0] (par [0,0] (tens [1] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0]))) (ax [2] [1,0]),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [2] [0,1]) (ax [1,1] [1,0]))]),
  ([conj (disj p n) n,conj p (disj n p)],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [0,1] [1,0]) (par [1,1]
        (ax [1,1,1] [0,1,1])))]),
  ([conj (disj p n) n,conj p (disj p n)],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [0,1] [1,0]) (par [1,1]
        (ax [0,1,1] [1,1,1])))]),
  ([conj (disj p n) n,conj p n,p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [0,1] [1,0]) (ax [2] [1,1])),
    tens [0] (par [0,0] (tens [1] (ax [0,1] [1,0,0]) (ax [0,0,0] [1,1]))) (ax [2] [1,0])]),
  ([conj (disj p n) n,conj p p,n],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [0,1] [1,0]) (ax [1,1] [2])),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [0,1] [2]) (ax [1,1] [1,0]))]),
  ([conj (disj p n) n,conj p p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (con [1,0] (tens [1] (ax [0,1] [2,1,0])
        (ax [1,1] [3,1,0])))]),
  ([conj (disj p n) n,disj (conj n p) p],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,0] [0,0,1]) (ax [1,0,1] [1,0,0])))
        (ax [1,1] [1,0])),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [0,1] (ax [1,1] [0,0,1])
        (ax [1,0,1] [1,0])))]),
  ([conj (disj p n) n,disj (conj p n) p],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,1] [1,0,1]))),
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,1] [1,0,0]) (ax [0,0,0] [1,0,1])))
        (ax [1,1] [1,0]))]),
  ([conj (disj p n) n,disj (conj p p) n],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,1] [1,1]))),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [0,1] (ax [0,0,1] [1,1])
        (ax [1,0,1] [1,0])))]),
  ([conj (disj p n) n,disj n (conj p p)],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,1,1] [0,1]))),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,1] (ax [0,1,1] [0,1])
        (ax [1,1,1] [1,0])))]),
  ([conj (disj p n) n,disj p (conj n p)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,1,1] [1,0,0])))
        (ax [0,1] [1,0])),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,1,1] [1,0])))]),
  ([conj (disj p n) n,disj p (conj p n)],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [0,1] [1,1,1]))),
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,1,1] [1,0,0]) (ax [0,0,0] [1,1,1])))
        (ax [0,1] [1,0]))]),
  ([conj (disj p n) n,disj p p],[
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (ax [0,1] [1,3,0]))) (ax [1,1] [1,2,0]))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (ax [1,1] [1,3,0]))) (ax [0,1] [1,2,0]))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [0,1] [1,0,2,0])) (tens [3,0] (inl [0,3,0] n
        (ax [0,0,3,0] [1,2,0])) (ax [1,1] [1,3,0])))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,1] [1,0,2,0])) (tens [3,0] (inl [0,3,0] n
        (ax [0,0,3,0] [1,2,0])) (ax [0,1] [1,3,0]))))]),
  ([conj (disj p n) n,p,p],[
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (ax [2] [1,3,0]))) (ax [1] [1,2,0])),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1] [1,0,2,0])) (tens [3,0] (inl [0,3,0] n
        (ax [0,0,3,0] [1,2,0])) (ax [2] [1,3,0])))]),
  ([conj (disj p n) n,p],[
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (ax [3,1] [1,3,0]))) (ax [2,1] [1,2,0]))),
    con [0] (tens [3,0] (par [0,3,0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,0,3,0]))
        (ax [0,0,3,0] [1,2,0]))) (ax [1] [1,3,0])),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (tens [3,0] (inl [0,3,0] n
        (ax [0,0,3,0] [1,2,0])) (ax [1] [1,3,0]))),
    con [0] (tens [2,0] (inl [0,2,0] n (con [0,0,2,0] (tens [3,0] (inr [0,3,0] p
        (ax [2,0,0,2,0] [1,0,3,0])) (ax [3,0,0,2,0] [1,3,0])))) (ax [1] [1,2,0])),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] p (ax [2,1] [1,0,2,0])) (tens [3,0] (inl [0,3,0] n
        (ax [0,0,3,0] [1,2,0])) (ax [3,1] [1,3,0]))))]),
  ([conj (disj p n) p,conj n (disj n p)],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [1,0] [0,1]) (par [1,1]
        (ax [1,1,1] [0,1,1])))]),
  ([conj (disj p n) p,conj n (disj p n)],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [1,0] [0,1]) (par [1,1]
        (ax [0,1,1] [1,1,1])))]),
  ([conj (disj p n) p,conj n n,p],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [1,0] [0,1]) (ax [2] [1,1])),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [2] [0,1]) (ax [1,0] [1,1]))]),
  ([conj (disj p n) p,conj n n],[
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (con [1,0] (tens [1] (ax [2,1,0] [0,1])
        (ax [3,1,0] [1,1])))]),
  ([conj (disj p n) p,conj n p,n],[
    tens [0] (par [0,0] (tens [1] (ax [0,0,0] [0,1]) (ax [1,1] [1,0,0]))) (ax [1,0] [2]),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [1,0] [0,1]) (ax [1,1] [2]))]),
  ([conj (disj p n) p,conj p n,n],[
    tens [0] (par [0,0] (tens [1] (ax [0,1] [1,0,0]) (ax [0,0,0] [1,1]))) (ax [1,0] [2]),
    tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1] (ax [0,1] [2]) (ax [1,0] [1,1]))]),
  ([conj (disj p n) p,disj (conj n n) p],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,1] [1,0,1]))),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [0,1] (ax [1,1] [0,0,1])
        (ax [1,0] [1,0,1])))]),
  ([conj (disj p n) p,disj (conj n p) n],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,0] [0,0,1]) (ax [1,0,1] [1,0,0])))
        (ax [1,0] [1,1])),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,0,1] [1,1])))]),
  ([conj (disj p n) p,disj (conj p n) n],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,1] [1,0,0]) (ax [0,0,0] [1,0,1])))
        (ax [1,0] [1,1])),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [0,1] (ax [0,0,1] [1,1])
        (ax [1,0] [1,0,1])))]),
  ([conj (disj p n) p,disj n (conj n p)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,1,1] [1,0,0])))
        (ax [1,0] [0,1])),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,1,1] [0,1])))]),
  ([conj (disj p n) p,disj n (conj p n)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,1,1] [1,0,0]) (ax [0,0,0] [1,1,1])))
        (ax [1,0] [0,1])),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,1] (ax [0,1,1] [0,1])
        (ax [1,0] [1,1,1])))]),
  ([conj (disj p n) p,disj n n],[
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1,1])) (tens [3,0] (inr [0,3,0] p
        (ax [1,2,0] [1,0,3,0])) (ax [1,3,0] [0,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [0,1])) (tens [3,0] (inr [0,3,0] p
        (ax [1,2,0] [1,0,3,0])) (ax [1,3,0] [1,1])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (ax [1,3,0] [0,1]))) (ax [1,2,0] [1,1]))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (ax [1,3,0] [1,1]))) (ax [1,2,0] [0,1])))]),
  ([conj (disj p n) p,disj p (conj n n)],[
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [0,1] [1,1,1]))),
    par [1] (tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,0] [1,1,1])))]),
  ([conj (disj p n) p,n,n],[
    con [0] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [1])) (tens [3,0] (inr [0,3,0] p
        (ax [1,2,0] [1,0,3,0])) (ax [1,3,0] [2]))),
    con [0] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (ax [1,3,0] [2]))) (ax [1,2,0] [1]))]),
  ([conj (disj p n) p,n],[
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (ax [0,0,2,0] [2,1])) (tens [3,0] (inr [0,3,0] p
        (ax [1,2,0] [1,0,3,0])) (ax [1,3,0] [3,1])))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] n (tens [3,0] (inr [0,3,0] p
        (ax [0,0,2,0] [1,0,3,0])) (ax [1,3,0] [3,1]))) (ax [1,2,0] [2,1]))),
    con [0] (tens [3,0] (inr [0,3,0] p (con [1,0,3,0] (tens [2,0] (inl [0,2,0] n
        (ax [0,0,2,0] [2,1,0,3,0])) (ax [1,2,0] [3,1,0,3,0])))) (ax [1,3,0] [1])),
    con [0] (tens [2,0] (par [0,2,0] (ax [0,0,2,0] [1,0,2,0])) (tens [3,0] (inr [0,3,0] p
        (ax [1,2,0] [1,0,3,0])) (ax [1,3,0] [1]))),
    con [0] (tens [2,0] (par [0,2,0] (tens [3,0] (inr [0,3,0] p (ax [0,0,2,0] [1,0,3,0]))
        (ax [1,3,0] [1,0,2,0]))) (ax [1,2,0] [1]))]),
  ([conj (disj p p) (disj n n),disj n p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [0,1])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [0,1])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [0,1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [0,1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1] [1,1,3,0]))))))]),
  ([conj (disj p p) (disj n n),disj p n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1,1])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1,1])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [0,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1,1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1,1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [0,1] [1,1,3,0]))))))]),
  ([conj (disj p p) (disj n n),n,p],[
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (inr [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (inl [1,2,0] n (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [2] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [2] [1,1,3,0])))))]),
  ([conj (disj p p) (disj n p),conj n n],[
    tens [0] (par [0,0] (tens [1] (ax [1,0,0] [0,1]) (ax [0,0,0] [1,1]))) (par [1,0]
        (ax [1,1,0] [0,1,0])),
    tens [0] (par [0,0] (tens [1] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1]))) (par [1,0]
        (ax [1,1,0] [0,1,0]))]),
  ([conj (disj p p) (disj n p),disj n n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1,1])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [0,1])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1,1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [0,1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [0,1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [0,1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1,1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1,1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))]),
  ([conj (disj p p) (disj n p),n,n],[
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [2]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [2]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [2])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [2])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0])))))]),
  ([conj (disj p p) (disj n p),n],[
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [0,1,2,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (inl [1,2,0] p (con [0,1,2,0]
        (tens [3,0] (inl [0,3,0] p (ax [0,0,3,0] [2,0,1,2,0])) (inr [1,3,0] n
        (ax [1,1,3,0] [3,0,1,2,0])))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [0,1,2,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [2,1])) (inl [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [3,1])))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1,2,0])) (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inl [1,2,0] p (con [0,1,2,0]
        (tens [3,0] (inr [0,3,0] p (ax [1,0,3,0] [2,0,1,2,0])) (inr [1,3,0] n
        (ax [1,1,3,0] [3,0,1,2,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1,2,0])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [2,1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1,2,0])) (inr [1,3,0] n (ax [1,1,3,0] [3,1])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [2,1])) (inl [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [3,1])) (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [2,1])) (inr [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [3,1])) (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))]),
  ([conj (disj p p) (disj p n),conj n n],[
    tens [0] (par [0,0] (tens [1] (ax [1,0,0] [0,1]) (ax [0,0,0] [1,1]))) (par [1,0]
        (ax [0,1,0] [1,1,0])),
    tens [0] (par [0,0] (tens [1] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1]))) (par [1,0]
        (ax [0,1,0] [1,1,0]))]),
  ([conj (disj p p) (disj p n),disj n n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1,1])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [0,1])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1,1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [0,1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [0,1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [0,1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1,1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1,1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [0,1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj (disj p p) (disj p n),n,n],[
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [2]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [2]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [2])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [2])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0])))))]),
  ([conj (disj p p) (disj p n),n],[
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [1,1,2,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (inr [1,2,0] p (con [1,1,2,0]
        (tens [3,0] (inl [0,3,0] p (ax [0,0,3,0] [2,1,1,2,0])) (inl [1,3,0] n
        (ax [0,1,3,0] [3,1,1,2,0])))))),
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (par [1,2,0] (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [1,1,2,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))),
    con [0] (con [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [2,1])) (inr [1,2,0] p (tens [3,0]
        (inl [0,3,0] p (ax [0,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [3,1])))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1,2,0])) (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (inr [1,2,0] p (con [1,1,2,0]
        (tens [3,0] (inr [0,3,0] p (ax [1,0,3,0] [2,1,1,2,0])) (inl [1,3,0] n
        (ax [0,1,3,0] [3,1,1,2,0])))))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (par [1,2,0] (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1,2,0])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [2,1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [1,1,2,0])) (inl [1,3,0] n (ax [0,1,3,0] [3,1])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [2,1])) (inr [1,2,0] p (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [3,1])) (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (con [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [2,1])) (inl [1,2,0] n (tens [3,0]
        (inr [0,3,0] p (ax [1,0,3,0] [3,1])) (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj (disj p p) n,conj n n,p],[
    tens [0] (par [0,0] (tens [1] (ax [1,0,0] [0,1]) (ax [0,0,0] [1,1]))) (ax [2] [1,0]),
    tens [0] (par [0,0] (tens [1] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1]))) (ax [2] [1,0])]),
  ([conj (disj p p) n,disj (conj n n) p],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [1,0,0] [0,0,1]) (ax [0,0,0] [1,0,1])))
        (ax [1,1] [1,0])),
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,0] [0,0,1]) (ax [1,0,0] [1,0,1])))
        (ax [1,1] [1,0]))]),
  ([conj (disj p p) n,disj n p],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [0,1])) (tens [3,0] (inl [0,3,0] p
        (ax [0,0,3,0] [1,2,0])) (ax [1,1] [1,3,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [0,1])) (tens [3,0] (inr [0,3,0] p
        (ax [1,0,3,0] [1,2,0])) (ax [1,1] [1,3,0]))))]),
  ([conj (disj p p) n,disj p (conj n n)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [1,0,0] [0,1,1]) (ax [0,0,0] [1,1,1])))
        (ax [0,1] [1,0])),
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,0,0] [1,1,1])))
        (ax [0,1] [1,0]))]),
  ([conj (disj p p) n,disj p n],[
    con [0] (par [1] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1,1])) (tens [3,0] (inl [0,3,0] p
        (ax [0,0,3,0] [1,2,0])) (ax [0,1] [1,3,0])))),
    con [0] (par [1] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1,1])) (tens [3,0] (inr [0,3,0] p
        (ax [1,0,3,0] [1,2,0])) (ax [0,1] [1,3,0]))))]),
  ([conj (disj p p) n,n,p],[
    con [0] (tens [2,0] (inr [0,2,0] p (ax [1,0,2,0] [1])) (tens [3,0] (inl [0,3,0] p
        (ax [0,0,3,0] [1,2,0])) (ax [2] [1,3,0]))),
    con [0] (tens [2,0] (inl [0,2,0] p (ax [0,0,2,0] [1])) (tens [3,0] (inr [0,3,0] p
        (ax [1,0,3,0] [1,2,0])) (ax [2] [1,3,0])))]),
  ([conj (disj p p) p,conj n n,n],[
    tens [0] (par [0,0] (tens [1] (ax [1,0,0] [0,1]) (ax [0,0,0] [1,1]))) (ax [1,0] [2]),
    tens [0] (par [0,0] (tens [1] (ax [0,0,0] [0,1]) (ax [1,0,0] [1,1]))) (ax [1,0] [2])]),
  ([conj (disj p p) p,disj (conj n n) n],[
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [1,0,0] [0,0,1]) (ax [0,0,0] [1,0,1])))
        (ax [1,0] [1,1])),
    par [1] (tens [0] (par [0,0] (tens [0,1] (ax [0,0,0] [0,0,1]) (ax [1,0,0] [1,0,1])))
        (ax [1,0] [1,1]))]),
  ([conj (disj p p) p,disj n (conj n n)],[
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [1,0,0] [0,1,1]) (ax [0,0,0] [1,1,1])))
        (ax [1,0] [0,1])),
    par [1] (tens [0] (par [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,0,0] [1,1,1])))
        (ax [1,0] [0,1]))]),
  ([conj n (conj n n),disj (disj p p) p],[
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,0,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,0] (ax [1,0,1] [0,1,0])
        (ax [1,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [0,0,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,0] (ax [0,0,1] [0,1,0])
        (ax [1,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [1,0,1] [0,1,0])
        (ax [0,0,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,0,1] [0,1,0])
        (ax [1,0,1] [1,1,0]))))]),
  ([conj n (conj n n),disj p (disj p p)],[
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [1,0] (ax [1,1,1] [0,1,0])
        (ax [0,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [0,1,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [1,0] (ax [0,1,1] [0,1,0])
        (ax [0,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [1,1,1] [0,1,0])
        (ax [0,1,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,1] [0,1,0])
        (ax [1,1,1] [1,1,0]))))]),
  ([conj n (conj n n),disj p p,p],[
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1] [1,1,0]))),
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [1,1] [0,1,0]) (ax [2] [1,1,0]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [2] [0,1,0]) (ax [0,1] [1,1,0]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1] [0,1,0]) (ax [2] [1,1,0]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,0] (ax [1,1] [0,1,0]) (ax [0,1] [1,1,0]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,0] (ax [0,1] [0,1,0]) (ax [1,1] [1,1,0])))]),
  ([conj n (conj n n),disj p p],[
    par [1] (con [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [2,1,1] [0,1,0])
        (ax [3,1,1] [1,1,0])))),
    par [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [3,0,1] [1,1,0])))),
    par [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (tens [1,0] (ax [3,0,1] [0,1,0])
        (ax [1,1] [1,1,0])))),
    par [1] (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (tens [1,0] (ax [3,1,1] [0,1,0])
        (ax [0,1] [1,1,0])))),
    par [1] (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [3,1,1] [1,1,0])))),
    par [1] (con [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [2,0,1] [0,1,0])
        (ax [3,0,1] [1,1,0]))))]),
  ([conj n (conj n n),p,p,p],[
    tens [0] (ax [1] [0,0]) (tens [1,0] (ax [2] [0,1,0]) (ax [3] [1,1,0]))]),
  ([conj n (conj n n),p,p],[
    con [2] (tens [0] (ax [1] [0,0]) (tens [1,0] (ax [2,2] [0,1,0]) (ax [3,2] [1,1,0]))),
    con [1] (tens [0] (ax [2,1] [0,0]) (tens [1,0] (ax [2] [0,1,0]) (ax [3,1] [1,1,0]))),
    con [1] (tens [0] (ax [2,1] [0,0]) (tens [1,0] (ax [3,1] [0,1,0]) (ax [2] [1,1,0])))]),
  ([conj n (conj n n),p],[
    con [1] (con [3,1] (tens [0] (ax [2,1] [0,0]) (tens [1,0] (ax [2,3,1] [0,1,0])
        (ax [3,3,1] [1,1,0]))))]),
  ([conj n (conj n p),disj (disj n p) p],[
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,1,0] [0,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [1,0,1] [0,1,0])
        (ax [1,1,0] [0,0,1]))))])]

def rows3f : Rows := [
  ([conj n (conj n p),disj (disj p n) p],[
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,1,0] [1,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,0,1] [0,1,0])
        (ax [1,1,0] [1,0,1]))))]),
  ([conj n (conj n p),disj (disj p p) n],[
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,0] (ax [1,0,1] [0,1,0])
        (ax [1,1,0] [1,1])))),
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,0] (ax [0,0,1] [0,1,0])
        (ax [1,1,0] [1,1]))))]),
  ([conj n (conj n p),disj n (disj p p)],[
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [1,0] (ax [1,1,1] [0,1,0])
        (ax [1,1,0] [0,1])))),
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [1,0] (ax [0,1,1] [0,1,0])
        (ax [1,1,0] [0,1]))))]),
  ([conj n (conj n p),disj n p,p],[
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1,0] [0,1]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,0] (ax [1,1] [0,1,0]) (ax [1,1,0] [0,1])))]),
  ([conj n (conj n p),disj n p],[
    par [1] (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (tens [1,0] (ax [3,1,1] [0,1,0])
        (ax [1,1,0] [0,1]))))]),
  ([conj n (conj n p),disj p (disj n p)],[
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,0] [0,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [1,1,1] [0,1,0])
        (ax [1,1,0] [0,1,1]))))]),
  ([conj n (conj n p),disj p (disj p n)],[
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,0] [1,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,1] [0,1,0])
        (ax [1,1,0] [1,1,1]))))]),
  ([conj n (conj n p),disj p n,p],[
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1,0] [1,1]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,0] (ax [0,1] [0,1,0]) (ax [1,1,0] [1,1])))]),
  ([conj n (conj n p),disj p n],[
    par [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (tens [1,0] (ax [3,0,1] [0,1,0])
        (ax [1,1,0] [1,1]))))]),
  ([conj n (conj n p),disj p p,n],[
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [1,1] [0,1,0]) (ax [1,1,0] [2]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1] [0,1,0]) (ax [1,1,0] [2])))]),
  ([conj n (conj n p),n,p,p],[
    tens [0] (ax [2] [0,0]) (tens [1,0] (ax [3] [0,1,0]) (ax [1,1,0] [1]))]),
  ([conj n (conj n p),n,p],[
    con [2] (tens [0] (ax [2,2] [0,0]) (tens [1,0] (ax [3,2] [0,1,0]) (ax [1,1,0] [1])))]),
  ([conj n (conj p n),disj (disj n p) p],[
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,0,1])
        (ax [1,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,0,1])
        (ax [1,0,1] [1,1,0]))))]),
  ([conj n (conj p n),disj (disj p n) p],[
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,0,1])
        (ax [1,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,0,1])
        (ax [0,0,1] [1,1,0]))))]),
  ([conj n (conj p n),disj (disj p p) n],[
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,0,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [0,0,1] [1,1,0]))))]),
  ([conj n (conj p n),disj n (disj p p)],[
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [0,1,1] [1,1,0]))))]),
  ([conj n (conj p n),disj n p,p],[
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1]) (ax [2] [1,1,0]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,0] (ax [0,1,0] [0,1]) (ax [1,1] [1,1,0])))]),
  ([conj n (conj p n),disj n p],[
    par [1] (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [3,1,1] [1,1,0]))))]),
  ([conj n (conj p n),disj p (disj n p)],[
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1,1])
        (ax [0,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1,1])
        (ax [1,1,1] [1,1,0]))))]),
  ([conj n (conj p n),disj p (disj p n)],[
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1,1])
        (ax [0,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1,1])
        (ax [0,1,1] [1,1,0]))))]),
  ([conj n (conj p n),disj p n,p],[
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1]) (ax [2] [1,1,0]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,0] (ax [0,1,0] [1,1]) (ax [0,1] [1,1,0])))]),
  ([conj n (conj p n),disj p n],[
    par [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [3,0,1] [1,1,0]))))]),
  ([conj n (conj p n),disj p p,n],[
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,0] [2]) (ax [1,1] [1,1,0]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1,0] [2]) (ax [0,1] [1,1,0])))]),
  ([conj n (conj p n),n,p,p],[
    tens [0] (ax [2] [0,0]) (tens [1,0] (ax [0,1,0] [1]) (ax [3] [1,1,0]))]),
  ([conj n (conj p n),n,p],[
    con [2] (tens [0] (ax [2,2] [0,0]) (tens [1,0] (ax [0,1,0] [1]) (ax [3,2] [1,1,0])))]),
  ([conj n (conj p p),disj (disj n n) p],[
    par [1] (par [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,0,1])
        (ax [1,1,0] [0,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,0,1])
        (ax [1,1,0] [1,0,1]))))]),
  ([conj n (conj p p),disj (disj n p) n],[
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,1,0] [0,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,0,1])
        (ax [1,1,0] [1,1]))))]),
  ([conj n (conj p p),disj (disj p n) n],[
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,1,0] [1,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,0,1])
        (ax [1,1,0] [1,1]))))]),
  ([conj n (conj p p),disj n (disj n p)],[
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,0] [0,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1,1])
        (ax [1,1,0] [0,1]))))]),
  ([conj n (conj p p),disj n (disj p n)],[
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,0] [1,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1,1])
        (ax [1,1,0] [0,1]))))]),
  ([conj n (conj p p),disj n n,p],[
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,0] (ax [0,1,0] [1,1]) (ax [1,1,0] [0,1]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,0] (ax [0,1,0] [0,1]) (ax [1,1,0] [1,1])))]),
  ([conj n (conj p p),disj n p,n],[
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1,0] [2]) (ax [1,1,0] [0,1]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1]) (ax [1,1,0] [2])))]),
  ([conj n (conj p p),disj n p],[
    par [1] (con [0,1] (tens [0] (ax [1,1] [0,0]) (tens [1,0] (ax [0,1,0] [2,0,1])
        (ax [1,1,0] [3,0,1]))))]),
  ([conj n (conj p p),disj p (disj n n)],[
    par [1] (par [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1,1])
        (ax [1,1,0] [0,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,0] [0,1,1])
        (ax [1,1,0] [1,1,1]))))]),
  ([conj n (conj p p),disj p n,n],[
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,0] [2]) (ax [1,1,0] [1,1]))),
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,0] [1,1]) (ax [1,1,0] [2])))]),
  ([conj n (conj p p),disj p n],[
    par [1] (con [1,1] (tens [0] (ax [0,1] [0,0]) (tens [1,0] (ax [0,1,0] [2,1,1])
        (ax [1,1,0] [3,1,1]))))]),
  ([conj n (conj p p),n,n,p],[
    tens [0] (ax [3] [0,0]) (tens [1,0] (ax [0,1,0] [1]) (ax [1,1,0] [2]))]),
  ([conj n (conj p p),n,p],[
    con [1] (tens [0] (ax [2] [0,0]) (tens [1,0] (ax [0,1,0] [2,1]) (ax [1,1,0] [3,1])))]),
  ([conj n (disj n n),conj p p,p],[
    tens [0] (ax [2] [0,0]) (par [1,0] (tens [1] (ax [0,1] [1,1,0]) (ax [1,1] [0,1,0]))),
    tens [0] (ax [2] [0,0]) (par [1,0] (tens [1] (ax [0,1] [0,1,0]) (ax [1,1] [1,1,0])))]),
  ([conj n (disj n n),disj (conj p p) p],[
    par [1] (tens [0] (ax [1,1] [0,0]) (par [1,0] (tens [0,1] (ax [0,0,1] [1,1,0])
        (ax [1,0,1] [0,1,0])))),
    par [1] (tens [0] (ax [1,1] [0,0]) (par [1,0] (tens [0,1] (ax [0,0,1] [0,1,0])
        (ax [1,0,1] [1,1,0]))))]),
  ([conj n (disj n n),disj p (conj p p)],[
    par [1] (tens [0] (ax [0,1] [0,0]) (par [1,0] (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [1,1,1] [0,1,0])))),
    par [1] (tens [0] (ax [0,1] [0,0]) (par [1,0] (tens [1,1] (ax [0,1,1] [0,1,0])
        (ax [1,1,1] [1,1,0]))))]),
  ([conj n (disj n p),conj n p,p],[
    tens [0] (tens [1] (ax [2] [0,1]) (ax [1,1] [0,0])) (par [1,0] (ax [1,1,0] [0,1,0])),
    tens [0] (ax [2] [0,0]) (par [1,0] (tens [1] (ax [1,1,0] [0,1]) (ax [1,1] [0,1,0])))]),
  ([conj n (disj n p),conj p (disj n p)],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (par [1,1] (ax [1,1,1] [0,1,1]))) (par [1,0]
        (ax [1,1,0] [0,1,0]))]),
  ([conj n (disj n p),conj p (disj p n)],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (par [1,1] (ax [0,1,1] [1,1,1]))) (par [1,0]
        (ax [1,1,0] [0,1,0]))]),
  ([conj n (disj n p),conj p n,p],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (ax [2] [1,1])) (par [1,0] (ax [1,1,0] [0,1,0])),
    tens [0] (ax [2] [0,0]) (par [1,0] (tens [1] (ax [0,1] [0,1,0]) (ax [1,1,0] [1,1])))]),
  ([conj n (disj n p),conj p p,n],[
    tens [0] (tens [1] (ax [0,1] [2]) (ax [1,1] [0,0])) (par [1,0] (ax [1,1,0] [0,1,0])),
    tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,1] [2])) (par [1,0] (ax [1,1,0] [0,1,0]))]),
  ([conj n (disj n p),conj p p],[
    tens [0] (con [0,0] (tens [1] (ax [0,1] [2,0,0]) (ax [1,1] [3,0,0]))) (par [1,0]
        (ax [1,1,0] [0,1,0]))]),
  ([conj n (disj n p),disj (conj n p) p],[
    par [1] (tens [0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0,1] [0,0])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (par [1,0] (tens [0,1] (ax [1,1,0] [0,0,1])
        (ax [1,0,1] [0,1,0]))))]),
  ([conj n (disj n p),disj (conj p n) p],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,1] [1,0,1])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (par [1,0] (tens [0,1] (ax [0,0,1] [0,1,0])
        (ax [1,1,0] [1,0,1]))))]),
  ([conj n (disj n p),disj (conj p p) n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0,1] [0,0])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [1,1])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj n (disj n p),disj n (conj p p)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [0,0])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,1])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj n (disj n p),disj p (conj n p)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,0])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (ax [0,1] [0,0]) (par [1,0] (tens [1,1] (ax [1,1,0] [0,1,1])
        (ax [1,1,1] [0,1,0]))))]),
  ([conj n (disj n p),disj p (conj p n)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [0,1] [1,1,1])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (ax [0,1] [0,0]) (par [1,0] (tens [1,1] (ax [0,1,1] [0,1,0])
        (ax [1,1,0] [1,1,1]))))]),
  ([conj n (disj n p),disj p p],[
    con [0] (par [1] (tens [2,0] (ax [1,1] [0,2,0]) (inr [1,2,0] n (tens [3,0]
        (ax [1,1,2,0] [0,3,0]) (inl [1,3,0] p (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,1] [0,2,0]) (inr [1,2,0] n (tens [3,0]
        (ax [1,1,2,0] [0,3,0]) (inl [1,3,0] p (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,1] [0,2,0]) (inl [1,2,0] p (tens [3,0] (ax [1,1] [0,3,0])
        (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,1] [0,2,0]) (inr [1,2,0] n (tens [3,0] (ax [1,1] [0,3,0])
        (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))]),
  ([conj n (disj n p),p,p],[
    con [0] (tens [2,0] (ax [1] [0,2,0]) (inr [1,2,0] n (tens [3,0] (ax [1,1,2,0] [0,3,0])
        (inl [1,3,0] p (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (ax [1] [0,2,0]) (inl [1,2,0] p (tens [3,0] (ax [2] [0,3,0])
        (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))]),
  ([conj n (disj n p),p],[
    con [0] (con [1] (tens [2,0] (ax [2,1] [0,2,0]) (inr [1,2,0] n (tens [3,0]
        (ax [1,1,2,0] [0,3,0]) (inl [1,3,0] p (ax [3,1] [0,1,3,0])))))),
    con [0] (tens [2,0] (ax [1] [0,2,0]) (inr [1,2,0] n (tens [3,0] (ax [1,1,2,0] [0,3,0])
        (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (ax [1] [0,2,0]) (par [1,2,0] (tens [3,0] (ax [1,1,2,0] [0,3,0])
        (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))),
    con [0] (tens [2,0] (ax [1] [0,2,0]) (inr [1,2,0] n (con [1,1,2,0] (tens [3,0]
        (ax [2,1,1,2,0] [0,3,0]) (inl [1,3,0] p (ax [3,1,1,2,0] [0,1,3,0])))))),
    con [0] (con [1] (tens [2,0] (ax [2,1] [0,2,0]) (inl [1,2,0] p (tens [3,0] (ax [3,1] [0,3,0])
        (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))))]),
  ([conj n (disj p n),conj n p,p],[
    tens [0] (tens [1] (ax [2] [0,1]) (ax [1,1] [0,0])) (par [1,0] (ax [0,1,0] [1,1,0])),
    tens [0] (ax [2] [0,0]) (par [1,0] (tens [1] (ax [0,1,0] [0,1]) (ax [1,1] [1,1,0])))]),
  ([conj n (disj p n),conj p (disj n p)],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (par [1,1] (ax [1,1,1] [0,1,1]))) (par [1,0]
        (ax [0,1,0] [1,1,0]))]),
  ([conj n (disj p n),conj p (disj p n)],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (par [1,1] (ax [0,1,1] [1,1,1]))) (par [1,0]
        (ax [0,1,0] [1,1,0]))]),
  ([conj n (disj p n),conj p n,p],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (ax [2] [1,1])) (par [1,0] (ax [0,1,0] [1,1,0])),
    tens [0] (ax [2] [0,0]) (par [1,0] (tens [1] (ax [0,1] [1,1,0]) (ax [0,1,0] [1,1])))])]

def rows3g : Rows := [
  ([conj n (disj p n),conj p p,n],[
    tens [0] (tens [1] (ax [0,1] [2]) (ax [1,1] [0,0])) (par [1,0] (ax [0,1,0] [1,1,0])),
    tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,1] [2])) (par [1,0] (ax [0,1,0] [1,1,0]))]),
  ([conj n (disj p n),conj p p],[
    tens [0] (con [0,0] (tens [1] (ax [0,1] [2,0,0]) (ax [1,1] [3,0,0]))) (par [1,0]
        (ax [0,1,0] [1,1,0]))]),
  ([conj n (disj p n),disj (conj n p) p],[
    par [1] (tens [0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0,1] [0,0])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (par [1,0] (tens [0,1] (ax [0,1,0] [0,0,1])
        (ax [1,0,1] [1,1,0]))))]),
  ([conj n (disj p n),disj (conj p n) p],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,1] [1,0,1])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (par [1,0] (tens [0,1] (ax [0,0,1] [1,1,0])
        (ax [0,1,0] [1,0,1]))))]),
  ([conj n (disj p n),disj (conj p p) n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0,1] [0,0])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [1,1])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj n (disj p n),disj n (conj p p)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [0,0])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,1])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj n (disj p n),disj p (conj n p)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,0])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (ax [0,1] [0,0]) (par [1,0] (tens [1,1] (ax [0,1,0] [0,1,1])
        (ax [1,1,1] [1,1,0]))))]),
  ([conj n (disj p n),disj p (conj p n)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [0,1] [1,1,1])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (ax [0,1] [0,0]) (par [1,0] (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [0,1,0] [1,1,1]))))]),
  ([conj n (disj p n),disj p p],[
    con [0] (par [1] (tens [2,0] (ax [1,1] [0,2,0]) (inl [1,2,0] n (tens [3,0]
        (ax [0,1,2,0] [0,3,0]) (inr [1,3,0] p (ax [0,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,1] [0,2,0]) (inl [1,2,0] n (tens [3,0]
        (ax [0,1,2,0] [0,3,0]) (inr [1,3,0] p (ax [1,1] [1,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,1] [0,2,0]) (inr [1,2,0] p (tens [3,0] (ax [1,1] [0,3,0])
        (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,1] [0,2,0]) (inl [1,2,0] n (tens [3,0] (ax [1,1] [0,3,0])
        (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj n (disj p n),p,p],[
    con [0] (tens [2,0] (ax [1] [0,2,0]) (inl [1,2,0] n (tens [3,0] (ax [0,1,2,0] [0,3,0])
        (inr [1,3,0] p (ax [2] [1,1,3,0]))))),
    con [0] (tens [2,0] (ax [1] [0,2,0]) (inr [1,2,0] p (tens [3,0] (ax [2] [0,3,0])
        (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))]),
  ([conj n (disj p n),p],[
    con [0] (con [1] (tens [2,0] (ax [2,1] [0,2,0]) (inl [1,2,0] n (tens [3,0]
        (ax [0,1,2,0] [0,3,0]) (inr [1,3,0] p (ax [3,1] [1,1,3,0])))))),
    con [0] (tens [2,0] (ax [1] [0,2,0]) (inl [1,2,0] n (tens [3,0] (ax [0,1,2,0] [0,3,0])
        (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (ax [1] [0,2,0]) (par [1,2,0] (tens [3,0] (ax [0,1,2,0] [0,3,0])
        (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))),
    con [0] (tens [2,0] (ax [1] [0,2,0]) (inl [1,2,0] n (con [0,1,2,0] (tens [3,0]
        (ax [2,0,1,2,0] [0,3,0]) (inr [1,3,0] p (ax [3,0,1,2,0] [1,1,3,0])))))),
    con [0] (con [1] (tens [2,0] (ax [2,1] [0,2,0]) (inr [1,2,0] p (tens [3,0] (ax [3,1] [0,3,0])
        (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))))]),
  ([conj n (disj p p),conj n n,p],[
    tens [0] (ax [2] [0,0]) (par [1,0] (tens [1] (ax [1,1,0] [0,1]) (ax [0,1,0] [1,1]))),
    tens [0] (ax [2] [0,0]) (par [1,0] (tens [1] (ax [0,1,0] [0,1]) (ax [1,1,0] [1,1])))]),
  ([conj n (disj p p),disj (conj n n) p],[
    par [1] (tens [0] (ax [1,1] [0,0]) (par [1,0] (tens [0,1] (ax [1,1,0] [0,0,1])
        (ax [0,1,0] [1,0,1])))),
    par [1] (tens [0] (ax [1,1] [0,0]) (par [1,0] (tens [0,1] (ax [0,1,0] [0,0,1])
        (ax [1,1,0] [1,0,1]))))]),
  ([conj n (disj p p),disj n p],[
    con [0] (par [1] (tens [2,0] (ax [1,1] [0,2,0]) (inr [1,2,0] p (tens [3,0]
        (ax [1,1,2,0] [0,3,0]) (inl [1,3,0] p (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (ax [1,1] [0,2,0]) (inl [1,2,0] p (tens [3,0]
        (ax [0,1,2,0] [0,3,0]) (inr [1,3,0] p (ax [1,1,3,0] [0,1]))))))]),
  ([conj n (disj p p),disj p (conj n n)],[
    par [1] (tens [0] (ax [0,1] [0,0]) (par [1,0] (tens [1,1] (ax [1,1,0] [0,1,1])
        (ax [0,1,0] [1,1,1])))),
    par [1] (tens [0] (ax [0,1] [0,0]) (par [1,0] (tens [1,1] (ax [0,1,0] [0,1,1])
        (ax [1,1,0] [1,1,1]))))]),
  ([conj n (disj p p),disj p n],[
    con [0] (par [1] (tens [2,0] (ax [0,1] [0,2,0]) (inr [1,2,0] p (tens [3,0]
        (ax [1,1,2,0] [0,3,0]) (inl [1,3,0] p (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (ax [0,1] [0,2,0]) (inl [1,2,0] p (tens [3,0]
        (ax [0,1,2,0] [0,3,0]) (inr [1,3,0] p (ax [1,1,3,0] [1,1]))))))]),
  ([conj n (disj p p),n,p],[
    con [0] (tens [2,0] (ax [2] [0,2,0]) (inr [1,2,0] p (tens [3,0] (ax [1,1,2,0] [0,3,0])
        (inl [1,3,0] p (ax [0,1,3,0] [1]))))),
    con [0] (tens [2,0] (ax [2] [0,2,0]) (inl [1,2,0] p (tens [3,0] (ax [0,1,2,0] [0,3,0])
        (inr [1,3,0] p (ax [1,1,3,0] [1])))))]),
  ([conj n n,conj n p,disj p p],[
    par [2] (tens [0] (tens [1] (ax [1,2] [0,1]) (ax [1,1] [0,0])) (ax [0,2] [1,0])),
    par [2] (tens [0] (tens [1] (ax [0,2] [0,1]) (ax [1,1] [0,0])) (ax [1,2] [1,0])),
    par [2] (tens [0] (ax [1,2] [0,0]) (tens [1] (ax [0,2] [0,1]) (ax [1,1] [1,0]))),
    par [2] (tens [0] (ax [0,2] [0,0]) (tens [1] (ax [1,2] [0,1]) (ax [1,1] [1,0])))]),
  ([conj n n,conj n p,p,p],[
    tens [0] (tens [1] (ax [2] [0,1]) (ax [1,1] [0,0])) (ax [3] [1,0]),
    tens [0] (ax [3] [0,0]) (tens [1] (ax [2] [0,1]) (ax [1,1] [1,0]))]),
  ([conj n n,conj n p,p],[
    con [2] (tens [0] (tens [1] (ax [2,2] [0,1]) (ax [1,1] [0,0])) (ax [3,2] [1,0])),
    tens [1] (ax [2] [0,1]) (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (ax [3,1,1] [1,0]))),
    con [2] (tens [0] (ax [3,2] [0,0]) (tens [1] (ax [2,2] [0,1]) (ax [1,1] [1,0])))]),
  ([conj n n,conj p (disj n p),p],[
    tens [0] (ax [2] [0,0]) (tens [1] (ax [0,1] [1,0]) (par [1,1] (ax [1,1,1] [0,1,1]))),
    tens [0] (tens [1] (ax [0,1] [0,0]) (par [1,1] (ax [1,1,1] [0,1,1]))) (ax [2] [1,0])]),
  ([conj n n,conj p (disj n p)],[
    tens [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (ax [3,0,1] [1,0]))) (par [1,1]
        (ax [1,1,1] [0,1,1]))]),
  ([conj n n,conj p (disj p n),p],[
    tens [0] (ax [2] [0,0]) (tens [1] (ax [0,1] [1,0]) (par [1,1] (ax [0,1,1] [1,1,1]))),
    tens [0] (tens [1] (ax [0,1] [0,0]) (par [1,1] (ax [0,1,1] [1,1,1]))) (ax [2] [1,0])]),
  ([conj n n,conj p (disj p n)],[
    tens [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (ax [3,0,1] [1,0]))) (par [1,1]
        (ax [0,1,1] [1,1,1]))]),
  ([conj n n,conj p (disj p p),n],[
    tens [1] (ax [0,1] [2]) (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (ax [0,1,1] [1,0]))),
    tens [1] (ax [0,1] [2]) (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (ax [1,1,1] [1,0])))]),
  ([conj n n,conj p n,disj p p],[
    par [2] (tens [0] (ax [1,2] [0,0]) (tens [1] (ax [0,1] [1,0]) (ax [0,2] [1,1]))),
    par [2] (tens [0] (ax [0,2] [0,0]) (tens [1] (ax [0,1] [1,0]) (ax [1,2] [1,1]))),
    par [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [0,2] [1,1])) (ax [1,2] [1,0])),
    par [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,2] [1,1])) (ax [0,2] [1,0]))]),
  ([conj n n,conj p n,p,p],[
    tens [0] (ax [2] [0,0]) (tens [1] (ax [0,1] [1,0]) (ax [3] [1,1])),
    tens [0] (tens [1] (ax [0,1] [0,0]) (ax [3] [1,1])) (ax [2] [1,0])]),
  ([conj n n,conj p n,p],[
    tens [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (ax [3,0,1] [1,0]))) (ax [2] [1,1]),
    con [2] (tens [0] (ax [2,2] [0,0]) (tens [1] (ax [0,1] [1,0]) (ax [3,2] [1,1]))),
    con [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [3,2] [1,1])) (ax [2,2] [1,0]))]),
  ([conj n n,conj p p,disj n p],[
    par [2] (tens [0] (ax [1,2] [0,0]) (tens [1] (ax [0,1] [1,0]) (ax [1,1] [0,2]))),
    par [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,1] [0,2])) (ax [1,2] [1,0])),
    par [2] (tens [0] (tens [1] (ax [0,1] [0,2]) (ax [1,1] [0,0])) (ax [1,2] [1,0])),
    par [2] (tens [0] (ax [1,2] [0,0]) (tens [1] (ax [0,1] [0,2]) (ax [1,1] [1,0])))]),
  ([conj n n,conj p p,disj p n],[
    par [2] (tens [0] (ax [0,2] [0,0]) (tens [1] (ax [0,1] [1,0]) (ax [1,1] [1,2]))),
    par [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,1] [1,2])) (ax [0,2] [1,0])),
    par [2] (tens [0] (tens [1] (ax [0,1] [1,2]) (ax [1,1] [0,0])) (ax [0,2] [1,0])),
    par [2] (tens [0] (ax [0,2] [0,0]) (tens [1] (ax [0,1] [1,2]) (ax [1,1] [1,0])))]),
  ([conj n n,conj p p,n,p],[
    tens [0] (ax [3] [0,0]) (tens [1] (ax [0,1] [1,0]) (ax [1,1] [2])),
    tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,1] [2])) (ax [3] [1,0]),
    tens [0] (tens [1] (ax [0,1] [2]) (ax [1,1] [0,0])) (ax [3] [1,0]),
    tens [0] (ax [3] [0,0]) (tens [1] (ax [0,1] [2]) (ax [1,1] [1,0]))]),
  ([conj n n,conj p p,n],[
    tens [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (ax [3,0,1] [1,0]))) (ax [1,1] [2]),
    tens [1] (ax [0,1] [2]) (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (ax [3,1,1] [1,0])))]),
  ([conj n n,conj p p,p],[
    tens [0] (con [0,0] (tens [1] (ax [0,1] [2,0,0]) (ax [1,1] [3,0,0]))) (ax [2] [1,0]),
    tens [0] (ax [2] [0,0]) (con [1,0] (tens [1] (ax [0,1] [2,1,0]) (ax [1,1] [3,1,0])))]),
  ([conj n n,disj (conj n p) (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [1,1,1] [0,0,1]) (ax [1,0,1] [0,0]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,1,1] [0,0,1]) (ax [1,0,1] [0,0]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [0,1] (ax [0,1,1] [0,0,1])
        (ax [1,0,1] [1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [0,1] (ax [1,1,1] [0,0,1])
        (ax [1,0,1] [1,0]))))]),
  ([conj n n,disj (conj n p) p,p],[
    par [1] (tens [0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0,1] [0,0])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [0,1] (ax [2] [0,0,1]) (ax [1,0,1] [0,0])) (ax [1,1] [1,0])),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [0,1] (ax [2] [0,0,1]) (ax [1,0,1] [1,0]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0,1] [1,0])))]),
  ([conj n n,disj (conj n p) p],[
    par [1] (con [1,1] (tens [0] (tens [0,1] (ax [2,1,1] [0,0,1]) (ax [1,0,1] [0,0]))
        (ax [3,1,1] [1,0]))),
    par [1] (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (tens [0,1] (ax [3,1,1] [0,0,1])
        (ax [1,0,1] [1,0])))),
    par [1] (tens [0,1] (ax [1,1] [0,0,1]) (con [1,0,1] (tens [0] (ax [2,1,0,1] [0,0])
        (ax [3,1,0,1] [1,0]))))]),
  ([conj n n,disj (conj p n) (disj p p)],[
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [0,1,1] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,1,1] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [0,1,1] [1,0,1]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,1,1] [1,0,1]))
        (ax [0,1,1] [1,0])))]),
  ([conj n n,disj (conj p n) p,p],[
    par [1] (tens [0] (ax [2] [0,0]) (tens [0,1] (ax [0,0,1] [1,0]) (ax [1,1] [1,0,1]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [0,1] (ax [0,0,1] [1,0]) (ax [2] [1,0,1]))),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,1] [1,0,1])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [2] [1,0,1])) (ax [1,1] [1,0]))]),
  ([conj n n,disj (conj p n) p],[
    par [1] (tens [0,1] (con [0,0,1] (tens [0] (ax [2,0,0,1] [0,0]) (ax [3,0,0,1] [1,0])))
        (ax [1,1] [1,0,1])),
    par [1] (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [3,1,1] [1,0,1])))),
    par [1] (con [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [3,1,1] [1,0,1]))
        (ax [2,1,1] [1,0])))]),
  ([conj n n,disj (conj p p) (disj n p)],[
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,1] [0,1,1])))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [0,1,1]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,1,1]) (ax [1,0,1] [0,0]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [0,1] (ax [0,0,1] [0,1,1])
        (ax [1,0,1] [1,0]))))]),
  ([conj n n,disj (conj p p) (disj p n)],[
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,1] [1,1,1])))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [1,1,1]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1,1]) (ax [1,0,1] [0,0]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [0,1] (ax [0,0,1] [1,1,1])
        (ax [1,0,1] [1,0]))))]),
  ([conj n n,disj (conj p p) n,p],[
    par [1] (tens [0] (ax [2] [0,0]) (tens [0,1] (ax [0,0,1] [1,0]) (ax [1,0,1] [1,1]))),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [1,1])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0,1] [0,0])) (ax [2] [1,0])),
    par [1] (tens [0] (ax [2] [0,0]) (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0,1] [1,0])))]),
  ([conj n n,disj (conj p p) n],[
    par [1] (tens [0,1] (con [0,0,1] (tens [0] (ax [2,0,0,1] [0,0]) (ax [3,0,0,1] [1,0])))
        (ax [1,0,1] [1,1])),
    par [1] (tens [0,1] (ax [0,0,1] [1,1]) (con [1,0,1] (tens [0] (ax [2,1,0,1] [0,0])
        (ax [3,1,0,1] [1,0]))))]),
  ([conj n n,disj (conj p p) p,n],[
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [0,1] (ax [0,0,1] [1,0]) (ax [1,0,1] [2]))),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [2])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [2]) (ax [1,0,1] [0,0])) (ax [1,1] [1,0])),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [0,1] (ax [0,0,1] [2]) (ax [1,0,1] [1,0])))]),
  ([conj n n,disj (conj p p) p],[
    par [1] (tens [0] (con [0,0] (tens [0,1] (ax [0,0,1] [2,0,0]) (ax [1,0,1] [3,0,0])))
        (ax [1,1] [1,0])),
    par [1] (tens [0] (ax [1,1] [0,0]) (con [1,0] (tens [0,1] (ax [0,0,1] [2,1,0])
        (ax [1,0,1] [3,1,0]))))]),
  ([conj n n,disj (disj n p) (conj p p)],[
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,1,1] [0,0,1])))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,0,1]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0,1]) (ax [1,1,1] [0,0]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,1] (ax [0,1,1] [0,0,1])
        (ax [1,1,1] [1,0]))))]),
  ([conj n n,disj (disj p n) (conj p p)],[
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,1,1] [1,0,1])))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [1,0,1]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [1,0,1]) (ax [1,1,1] [0,0]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,1] (ax [0,1,1] [1,0,1])
        (ax [1,1,1] [1,0]))))]),
  ([conj n n,disj (disj p p) (conj n p)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [1,0,1] [0,1,1]) (ax [1,1,1] [0,0]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0,1] [0,1,1]) (ax [1,1,1] [0,0]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,1] (ax [0,0,1] [0,1,1])
        (ax [1,1,1] [1,0])))),
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,1] (ax [1,0,1] [0,1,1])
        (ax [1,1,1] [1,0]))))]),
  ([conj n n,disj (disj p p) (conj p n)],[
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [0,0,1] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,0,1] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [0,0,1] [1,1,1]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,0,1] [1,1,1]))
        (ax [0,0,1] [1,0])))]),
  ([conj n n,disj n (conj p p),p],[
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,1] (ax [0,1,1] [1,0]) (ax [1,1,1] [0,1]))),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,1])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [0,0])) (ax [2] [1,0])),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [1,0])))]),
  ([conj n n,disj n (conj p p)],[
    par [1] (tens [1,1] (con [0,1,1] (tens [0] (ax [2,0,1,1] [0,0]) (ax [3,0,1,1] [1,0])))
        (ax [1,1,1] [0,1])),
    par [1] (tens [1,1] (ax [0,1,1] [0,1]) (con [1,1,1] (tens [0] (ax [2,1,1,1] [0,0])
        (ax [3,1,1,1] [1,0]))))]),
  ([conj n n,disj p (conj n p),p],[
    par [1] (tens [0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,0])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [1,1] (ax [2] [0,1,1]) (ax [1,1,1] [0,0])) (ax [0,1] [1,0])),
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,1] (ax [2] [0,1,1]) (ax [1,1,1] [1,0]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [1,0])))]),
  ([conj n n,disj p (conj n p)],[
    par [1] (con [0,1] (tens [0] (tens [1,1] (ax [2,0,1] [0,1,1]) (ax [1,1,1] [0,0]))
        (ax [3,0,1] [1,0]))),
    par [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (tens [1,1] (ax [3,0,1] [0,1,1])
        (ax [1,1,1] [1,0])))),
    par [1] (tens [1,1] (ax [0,1] [0,1,1]) (con [1,1,1] (tens [0] (ax [2,1,1,1] [0,0])
        (ax [3,1,1,1] [1,0]))))]),
  ([conj n n,disj p (conj p n),p],[
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,1] (ax [0,1,1] [1,0]) (ax [0,1] [1,1,1]))),
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,1] (ax [0,1,1] [1,0]) (ax [2] [1,1,1]))),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [0,1] [1,1,1])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [2] [1,1,1])) (ax [0,1] [1,0]))]),
  ([conj n n,disj p (conj p n)],[
    par [1] (tens [1,1] (con [0,1,1] (tens [0] (ax [2,0,1,1] [0,0]) (ax [3,0,1,1] [1,0])))
        (ax [0,1] [1,1,1])),
    par [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [3,0,1] [1,1,1])))),
    par [1] (con [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [3,0,1] [1,1,1]))
        (ax [2,0,1] [1,0])))]),
  ([conj n n,disj p (conj p p),n],[
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,1] (ax [0,1,1] [1,0]) (ax [1,1,1] [2]))),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [2])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [2]) (ax [1,1,1] [0,0])) (ax [0,1] [1,0])),
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,1] (ax [0,1,1] [2]) (ax [1,1,1] [1,0])))]),
  ([conj n n,disj p (conj p p)],[
    par [1] (tens [0] (con [0,0] (tens [1,1] (ax [0,1,1] [2,0,0]) (ax [1,1,1] [3,0,0])))
        (ax [0,1] [1,0])),
    par [1] (tens [0] (ax [0,1] [0,0]) (con [1,0] (tens [1,1] (ax [0,1,1] [2,1,0])
        (ax [1,1,1] [3,1,0]))))]),
  ([conj n p,conj n p,disj n p],[
    par [2] (tens [0] (ax [1,2] [0,0]) (tens [1] (ax [1,0] [0,1]) (ax [1,1] [0,2])))]),
  ([conj n p,conj n p,disj p n],[
    par [2] (tens [0] (ax [0,2] [0,0]) (tens [1] (ax [1,0] [0,1]) (ax [1,1] [1,2])))]),
  ([conj n p,conj n p,n,p],[
    tens [0] (ax [3] [0,0]) (tens [1] (ax [1,0] [0,1]) (ax [1,1] [2]))])]

def rows3h : Rows := [
  ([conj n p,conj p (disj n p),n],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (par [1,1] (ax [1,1,1] [0,1,1]))) (ax [1,0] [2]),
    tens [1] (ax [0,1] [2]) (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (ax [1,0] [0,1,1])))]),
  ([conj n p,conj p (disj p n),n],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (par [1,1] (ax [0,1,1] [1,1,1]))) (ax [1,0] [2]),
    tens [1] (ax [0,1] [2]) (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (ax [1,0] [1,1,1])))]),
  ([conj n p,conj p n,disj n p],[
    par [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,2] [1,1])) (ax [1,0] [0,2])),
    par [2] (tens [0] (ax [1,2] [0,0]) (tens [1] (ax [0,1] [0,2]) (ax [1,0] [1,1])))]),
  ([conj n p,conj p n,disj p n],[
    par [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [0,2] [1,1])) (ax [1,0] [1,2])),
    par [2] (tens [0] (ax [0,2] [0,0]) (tens [1] (ax [0,1] [1,2]) (ax [1,0] [1,1])))]),
  ([conj n p,conj p n,n,p],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (ax [3] [1,1])) (ax [1,0] [2]),
    tens [0] (ax [3] [0,0]) (tens [1] (ax [0,1] [2]) (ax [1,0] [1,1]))]),
  ([conj n p,conj p p,disj n n],[
    par [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,1] [0,2])) (ax [1,0] [1,2])),
    par [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,1] [1,2])) (ax [1,0] [0,2])),
    par [2] (tens [0] (tens [1] (ax [0,1] [1,2]) (ax [1,1] [0,0])) (ax [1,0] [0,2])),
    par [2] (tens [0] (tens [1] (ax [0,1] [0,2]) (ax [1,1] [0,0])) (ax [1,0] [1,2]))]),
  ([conj n p,conj p p,n,n],[
    tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,1] [3])) (ax [1,0] [2]),
    tens [0] (tens [1] (ax [0,1] [2]) (ax [1,1] [0,0])) (ax [1,0] [3])]),
  ([conj n p,conj p p,n],[
    con [2] (tens [0] (tens [1] (ax [0,1] [0,0]) (ax [1,1] [3,2])) (ax [1,0] [2,2])),
    tens [0] (con [0,0] (tens [1] (ax [0,1] [2,0,0]) (ax [1,1] [3,0,0]))) (ax [1,0] [2]),
    con [2] (tens [0] (tens [1] (ax [0,1] [2,2]) (ax [1,1] [0,0])) (ax [1,0] [3,2]))]),
  ([conj n p,disj (conj n n) (disj p p)],[
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [0,1,1] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,1,1] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [0,1] (ax [1,1,1] [0,0,1])
        (ax [1,0] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [0,1] (ax [0,1,1] [0,0,1])
        (ax [1,0] [1,0,1]))))]),
  ([conj n p,disj (conj n n) p,p],[
    par [1] (tens [0] (ax [2] [0,0]) (tens [0,1] (ax [1,0] [0,0,1]) (ax [1,1] [1,0,1]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [0,1] (ax [1,0] [0,0,1]) (ax [2] [1,0,1]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0] [1,0,1]))),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [0,1] (ax [2] [0,0,1]) (ax [1,0] [1,0,1])))]),
  ([conj n p,disj (conj n n) p],[
    par [1] (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [3,1,1] [1,0,1])))),
    par [1] (con [1,1] (tens [0] (ax [2,1,1] [0,0]) (tens [0,1] (ax [3,1,1] [0,0,1])
        (ax [1,0] [1,0,1])))),
    par [1] (tens [0] (ax [1,1] [0,0]) (con [1,0] (tens [0,1] (ax [2,1,0] [0,0,1])
        (ax [3,1,0] [1,0,1]))))]),
  ([conj n p,disj (conj n p) (disj n p)],[
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,0,1] [0,1,1])))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [1,1,1] [0,0,1]) (ax [1,0,1] [0,0]))
        (ax [1,0] [0,1,1])))]),
  ([conj n p,disj (conj n p) (disj p n)],[
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,0,1] [1,1,1])))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,1,1] [0,0,1]) (ax [1,0,1] [0,0]))
        (ax [1,0] [1,1,1])))]),
  ([conj n p,disj (conj n p) n,p],[
    par [1] (tens [0] (ax [2] [0,0]) (tens [0,1] (ax [1,0] [0,0,1]) (ax [1,0,1] [1,1]))),
    par [1] (tens [0] (tens [0,1] (ax [2] [0,0,1]) (ax [1,0,1] [0,0])) (ax [1,0] [1,1]))]),
  ([conj n p,disj (conj n p) p,n],[
    par [1] (tens [0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0,1] [0,0])) (ax [1,0] [2])),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [0,1] (ax [1,0] [0,0,1]) (ax [1,0,1] [2])))]),
  ([conj n p,disj (conj p n) (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,1,1] [1,0,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (ax [1,1,1] [0,0]) (tens [0,1] (ax [0,0,1] [0,1,1])
        (ax [1,0] [1,0,1]))))]),
  ([conj n p,disj (conj p n) (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [0,1,1] [1,0,1]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (ax [0,1,1] [0,0]) (tens [0,1] (ax [0,0,1] [1,1,1])
        (ax [1,0] [1,0,1]))))]),
  ([conj n p,disj (conj p n) n,p],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [2] [1,0,1])) (ax [1,0] [1,1])),
    par [1] (tens [0] (ax [2] [0,0]) (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0] [1,0,1])))]),
  ([conj n p,disj (conj p n) p,n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,1] [1,0,1])) (ax [1,0] [2])),
    par [1] (tens [0] (ax [1,1] [0,0]) (tens [0,1] (ax [0,0,1] [2]) (ax [1,0] [1,0,1])))]),
  ([conj n p,disj (conj p p) (disj n n)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [0,1,1]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [1,1,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1,1]) (ax [1,0,1] [0,0]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,1,1]) (ax [1,0,1] [0,0]))
        (ax [1,0] [1,1,1])))]),
  ([conj n p,disj (conj p p) n,n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [1,1])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [2])) (ax [1,0] [1,1])),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0,1] [0,0])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [2]) (ax [1,0,1] [0,0])) (ax [1,0] [1,1]))]),
  ([conj n p,disj (conj p p) n],[
    par [1] (con [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,0]) (ax [1,0,1] [3,1,1]))
        (ax [1,0] [2,1,1]))),
    par [1] (con [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [2,1,1]) (ax [1,0,1] [0,0]))
        (ax [1,0] [3,1,1]))),
    par [1] (tens [0] (con [0,0] (tens [0,1] (ax [0,0,1] [2,0,0]) (ax [1,0,1] [3,0,0])))
        (ax [1,0] [1,1]))]),
  ([conj n p,disj (disj n n) (conj p p)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,0,1]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [1,0,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [1,0,1]) (ax [1,1,1] [0,0]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0,1]) (ax [1,1,1] [0,0]))
        (ax [1,0] [1,0,1])))]),
  ([conj n p,disj (disj n p) (conj n p)],[
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,1,1] [0,0,1])))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [1,0,1] [0,1,1]) (ax [1,1,1] [0,0]))
        (ax [1,0] [0,0,1])))]),
  ([conj n p,disj (disj n p) (conj p n)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,0,1] [1,1,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,1] (ax [0,1,1] [0,0,1])
        (ax [1,0] [1,1,1]))))]),
  ([conj n p,disj (disj p n) (conj n p)],[
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,1,1] [1,0,1])))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0,1] [0,1,1]) (ax [1,1,1] [0,0]))
        (ax [1,0] [1,0,1])))]),
  ([conj n p,disj (disj p n) (conj p n)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [0,0,1] [1,1,1]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,1] (ax [0,1,1] [1,0,1])
        (ax [1,0] [1,1,1]))))]),
  ([conj n p,disj (disj p p) (conj n n)],[
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [0,0,1] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,0,1] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0,1] [0,0]) (tens [1,1] (ax [1,0,1] [0,1,1])
        (ax [1,0] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (ax [1,0,1] [0,0]) (tens [1,1] (ax [0,0,1] [0,1,1])
        (ax [1,0] [1,1,1]))))]),
  ([conj n p,disj n (conj n p),p],[
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,1] (ax [1,0] [0,1,1]) (ax [1,1,1] [0,1]))),
    par [1] (tens [0] (tens [1,1] (ax [2] [0,1,1]) (ax [1,1,1] [0,0])) (ax [1,0] [0,1]))]),
  ([conj n p,disj n (conj p n),p],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [2] [1,1,1])) (ax [1,0] [0,1])),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,0] [1,1,1])))]),
  ([conj n p,disj n (conj p p),n],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,1])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [2])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [0,0])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [2]) (ax [1,1,1] [0,0])) (ax [1,0] [0,1]))]),
  ([conj n p,disj n (conj p p)],[
    par [1] (con [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [3,0,1]))
        (ax [1,0] [2,0,1]))),
    par [1] (con [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [2,0,1]) (ax [1,1,1] [0,0]))
        (ax [1,0] [3,0,1]))),
    par [1] (tens [0] (con [0,0] (tens [1,1] (ax [0,1,1] [2,0,0]) (ax [1,1,1] [3,0,0])))
        (ax [1,0] [0,1]))]),
  ([conj n p,disj n p],[
    con [0] (par [1] (tens [2,0] (ax [1,1] [0,2,0]) (tens [3,0] (ax [1,2,0] [0,3,0])
        (ax [1,3,0] [0,1]))))]),
  ([conj n p,disj p (conj n n),p],[
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,1] (ax [1,0] [0,1,1]) (ax [0,1] [1,1,1]))),
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,1] (ax [1,0] [0,1,1]) (ax [2] [1,1,1]))),
    par [1] (tens [0] (ax [2] [0,0]) (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,0] [1,1,1]))),
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,1] (ax [2] [0,1,1]) (ax [1,0] [1,1,1])))]),
  ([conj n p,disj p (conj n n)],[
    par [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [3,0,1] [1,1,1])))),
    par [1] (con [0,1] (tens [0] (ax [2,0,1] [0,0]) (tens [1,1] (ax [3,0,1] [0,1,1])
        (ax [1,0] [1,1,1])))),
    par [1] (tens [0] (ax [0,1] [0,0]) (con [1,0] (tens [1,1] (ax [2,1,0] [0,1,1])
        (ax [3,1,0] [1,1,1]))))]),
  ([conj n p,disj p (conj n p),n],[
    par [1] (tens [0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,0])) (ax [1,0] [2])),
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,1] (ax [1,0] [0,1,1]) (ax [1,1,1] [2])))]),
  ([conj n p,disj p (conj p n),n],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [0,1] [1,1,1])) (ax [1,0] [2])),
    par [1] (tens [0] (ax [0,1] [0,0]) (tens [1,1] (ax [0,1,1] [2]) (ax [1,0] [1,1,1])))]),
  ([conj n p,disj p n],[
    con [0] (par [1] (tens [2,0] (ax [0,1] [0,2,0]) (tens [3,0] (ax [1,2,0] [0,3,0])
        (ax [1,3,0] [1,1]))))]),
  ([conj n p,n,p],[
    con [0] (tens [2,0] (ax [2] [0,2,0]) (tens [3,0] (ax [1,2,0] [0,3,0]) (ax [1,3,0] [1])))]),
  ([conj p (conj n n),disj (disj n p) p],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,0,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,0] (ax [1,0,1] [0,1,0])
        (ax [1,1] [1,1,0]))))]),
  ([conj p (conj n n),disj (disj p n) p],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [0,0,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,0] (ax [0,0,1] [0,1,0])
        (ax [1,1] [1,1,0]))))]),
  ([conj p (conj n n),disj (disj p p) n],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [1,0,1] [0,1,0])
        (ax [0,0,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,0,1] [0,1,0])
        (ax [1,0,1] [1,1,0]))))]),
  ([conj p (conj n n),disj n (disj p p)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [1,1,1] [0,1,0])
        (ax [0,1,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,1] [0,1,0])
        (ax [1,1,1] [1,1,0]))))]),
  ([conj p (conj n n),disj n p,p],[
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [1,1] [0,1,0]) (ax [2] [1,1,0])))]),
  ([conj p (conj n n),disj n p],[
    par [1] (con [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [2,1,1] [0,1,0])
        (ax [3,1,1] [1,1,0]))))]),
  ([conj p (conj n n),disj p (disj n p)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [1,0] (ax [1,1,1] [0,1,0])
        (ax [0,1] [1,1,0]))))]),
  ([conj p (conj n n),disj p (disj p n)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [0,1,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [1,0] (ax [0,1,1] [0,1,0])
        (ax [0,1] [1,1,0]))))]),
  ([conj p (conj n n),disj p n,p],[
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [2] [0,1,0]) (ax [0,1] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1] [0,1,0]) (ax [2] [1,1,0])))]),
  ([conj p (conj n n),disj p n],[
    par [1] (con [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [2,0,1] [0,1,0])
        (ax [3,0,1] [1,1,0]))))]),
  ([conj p (conj n n),disj p p,n],[
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,0] (ax [1,1] [0,1,0]) (ax [0,1] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,0] (ax [0,1] [0,1,0]) (ax [1,1] [1,1,0])))]),
  ([conj p (conj n n),n,p,p],[
    tens [0] (ax [0,0] [1]) (tens [1,0] (ax [2] [0,1,0]) (ax [3] [1,1,0]))]),
  ([conj p (conj n n),n,p],[
    con [2] (tens [0] (ax [0,0] [1]) (tens [1,0] (ax [2,2] [0,1,0]) (ax [3,2] [1,1,0])))]),
  ([conj p (conj n p),disj (disj n n) p],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,1,0] [1,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,1,0] [0,0,1]))))]),
  ([conj p (conj n p),disj (disj n p) n],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,0] (ax [1,0,1] [0,1,0])
        (ax [1,1,0] [1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [1,0,1] [0,1,0])
        (ax [1,1,0] [0,0,1]))))]),
  ([conj p (conj n p),disj (disj p n) n],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,0] (ax [0,0,1] [0,1,0])
        (ax [1,1,0] [1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,0,1] [0,1,0])
        (ax [1,1,0] [1,0,1]))))]),
  ([conj p (conj n p),disj n (disj n p)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [1,0] (ax [1,1,1] [0,1,0])
        (ax [1,1,0] [0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [1,1,1] [0,1,0])
        (ax [1,1,0] [0,1,1]))))]),
  ([conj p (conj n p),disj n (disj p n)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [1,0] (ax [0,1,1] [0,1,0])
        (ax [1,1,0] [0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,1] [0,1,0])
        (ax [1,1,0] [1,1,1]))))]),
  ([conj p (conj n p),disj n n,p],[
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1,0] [1,1]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1,0] [0,1])))]),
  ([conj p (conj n p),disj n p,n],[
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [1,1] [0,1,0]) (ax [1,1,0] [2]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,0] (ax [1,1] [0,1,0]) (ax [1,1,0] [0,1])))]),
  ([conj p (conj n p),disj n p],[
    par [1] (con [0,1] (tens [0] (ax [0,0] [2,0,1]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,1,0] [3,0,1]))))])]

def rows3i : Rows := [
  ([conj p (conj n p),disj p (disj n n)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,0] [1,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,0] [0,1,1]))))]),
  ([conj p (conj n p),disj p n,n],[
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1] [0,1,0]) (ax [1,1,0] [2]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,0] (ax [0,1] [0,1,0]) (ax [1,1,0] [1,1])))]),
  ([conj p (conj n p),disj p n],[
    par [1] (con [1,1] (tens [0] (ax [0,0] [2,1,1]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,0] [3,1,1]))))]),
  ([conj p (conj n p),n,n,p],[
    tens [0] (ax [0,0] [1]) (tens [1,0] (ax [3] [0,1,0]) (ax [1,1,0] [2]))]),
  ([conj p (conj n p),n,p],[
    con [1] (tens [0] (ax [0,0] [2,1]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1,0] [3,1])))]),
  ([conj p (conj p n),disj (disj n n) p],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,0] (ax [0,1,0] [1,0,1])
        (ax [1,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,0] (ax [0,1,0] [0,0,1])
        (ax [1,1] [1,1,0]))))]),
  ([conj p (conj p n),disj (disj n p) n],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,0,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1,0] [0,0,1])
        (ax [1,0,1] [1,1,0]))))]),
  ([conj p (conj p n),disj (disj p n) n],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [0,0,1] [1,1,0])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1,0] [1,0,1])
        (ax [0,0,1] [1,1,0]))))]),
  ([conj p (conj p n),disj n (disj n p)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,0] [0,1,1])
        (ax [1,1,1] [1,1,0]))))]),
  ([conj p (conj p n),disj n (disj p n)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [0,1,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,0] [1,1,1])
        (ax [0,1,1] [1,1,0]))))]),
  ([conj p (conj p n),disj n n,p],[
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,0] [1,1]) (ax [2] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1,0] [0,1]) (ax [2] [1,1,0])))]),
  ([conj p (conj p n),disj n p,n],[
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,0] [2]) (ax [1,1] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,0] (ax [0,1,0] [0,1]) (ax [1,1] [1,1,0])))]),
  ([conj p (conj p n),disj n p],[
    par [1] (con [0,1] (tens [0] (ax [0,0] [2,0,1]) (tens [1,0] (ax [0,1,0] [3,0,1])
        (ax [1,1] [1,1,0]))))]),
  ([conj p (conj p n),disj p (disj n n)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [1,0] (ax [0,1,0] [1,1,1])
        (ax [0,1] [1,1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [1,0] (ax [0,1,0] [0,1,1])
        (ax [0,1] [1,1,0]))))]),
  ([conj p (conj p n),disj p n,n],[
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1,0] [2]) (ax [0,1] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,0] (ax [0,1,0] [1,1]) (ax [0,1] [1,1,0])))]),
  ([conj p (conj p n),disj p n],[
    par [1] (con [1,1] (tens [0] (ax [0,0] [2,1,1]) (tens [1,0] (ax [0,1,0] [3,1,1])
        (ax [0,1] [1,1,0]))))]),
  ([conj p (conj p n),n,n,p],[
    tens [0] (ax [0,0] [1]) (tens [1,0] (ax [0,1,0] [2]) (ax [3] [1,1,0]))]),
  ([conj p (conj p n),n,p],[
    con [1] (tens [0] (ax [0,0] [2,1]) (tens [1,0] (ax [0,1,0] [3,1]) (ax [2] [1,1,0])))]),
  ([conj p (conj p p),disj (disj n n) n],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,1,0] [1,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,0] (ax [0,1,0] [1,0,1])
        (ax [1,1,0] [1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,1,0] [0,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,0] (ax [0,1,0] [0,0,1])
        (ax [1,1,0] [1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1,0] [1,0,1])
        (ax [1,1,0] [0,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1,0] [0,0,1])
        (ax [1,1,0] [1,0,1]))))]),
  ([conj p (conj p p),disj n (disj n n)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,0] [1,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [1,0] (ax [0,1,0] [1,1,1])
        (ax [1,1,0] [0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,0] [0,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [1,0] (ax [0,1,0] [0,1,1])
        (ax [1,1,0] [0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,0] [1,1,1])
        (ax [1,1,0] [0,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,0] [0,1,1])
        (ax [1,1,0] [1,1,1]))))]),
  ([conj p (conj p p),disj n n,n],[
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,0] [2]) (ax [1,1,0] [1,1]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,0] [1,1]) (ax [1,1,0] [2]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1,0] [2]) (ax [1,1,0] [0,1]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1,0] [0,1]) (ax [1,1,0] [2]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,0] (ax [0,1,0] [1,1]) (ax [1,1,0] [0,1]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,0] (ax [0,1,0] [0,1]) (ax [1,1,0] [1,1])))]),
  ([conj p (conj p p),disj n n],[
    par [1] (con [1,1] (tens [0] (ax [0,0] [0,1]) (tens [1,0] (ax [0,1,0] [2,1,1])
        (ax [1,1,0] [3,1,1])))),
    par [1] (con [0,1] (tens [0] (ax [0,0] [2,0,1]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,1,0] [3,0,1])))),
    par [1] (con [0,1] (tens [0] (ax [0,0] [2,0,1]) (tens [1,0] (ax [0,1,0] [3,0,1])
        (ax [1,1,0] [1,1])))),
    par [1] (con [1,1] (tens [0] (ax [0,0] [2,1,1]) (tens [1,0] (ax [0,1,0] [3,1,1])
        (ax [1,1,0] [0,1])))),
    par [1] (con [1,1] (tens [0] (ax [0,0] [2,1,1]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,0] [3,1,1])))),
    par [1] (con [0,1] (tens [0] (ax [0,0] [1,1]) (tens [1,0] (ax [0,1,0] [2,0,1])
        (ax [1,1,0] [3,0,1]))))]),
  ([conj p (conj p p),n,n,n],[
    tens [0] (ax [0,0] [1]) (tens [1,0] (ax [0,1,0] [2]) (ax [1,1,0] [3]))]),
  ([conj p (conj p p),n,n],[
    con [2] (tens [0] (ax [0,0] [1]) (tens [1,0] (ax [0,1,0] [2,2]) (ax [1,1,0] [3,2]))),
    con [1] (tens [0] (ax [0,0] [2,1]) (tens [1,0] (ax [0,1,0] [2]) (ax [1,1,0] [3,1]))),
    con [1] (tens [0] (ax [0,0] [2,1]) (tens [1,0] (ax [0,1,0] [3,1]) (ax [1,1,0] [2])))]),
  ([conj p (conj p p),n],[
    con [1] (con [3,1] (tens [0] (ax [0,0] [2,1]) (tens [1,0] (ax [0,1,0] [2,3,1])
        (ax [1,1,0] [3,3,1]))))]),
  ([conj p (disj n n),conj p p,n],[
    tens [0] (ax [0,0] [2]) (par [1,0] (tens [1] (ax [0,1] [1,1,0]) (ax [1,1] [0,1,0]))),
    tens [0] (ax [0,0] [2]) (par [1,0] (tens [1] (ax [0,1] [0,1,0]) (ax [1,1] [1,1,0])))]),
  ([conj p (disj n n),disj (conj p p) n],[
    par [1] (tens [0] (ax [0,0] [1,1]) (par [1,0] (tens [0,1] (ax [0,0,1] [1,1,0])
        (ax [1,0,1] [0,1,0])))),
    par [1] (tens [0] (ax [0,0] [1,1]) (par [1,0] (tens [0,1] (ax [0,0,1] [0,1,0])
        (ax [1,0,1] [1,1,0]))))]),
  ([conj p (disj n n),disj n (conj p p)],[
    par [1] (tens [0] (ax [0,0] [0,1]) (par [1,0] (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [1,1,1] [0,1,0])))),
    par [1] (tens [0] (ax [0,0] [0,1]) (par [1,0] (tens [1,1] (ax [0,1,1] [0,1,0])
        (ax [1,1,1] [1,1,0]))))]),
  ([conj p (disj n n),disj n p],[
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [0,1]) (inr [1,2,0] n (tens [3,0]
        (ax [0,3,0] [1,1,2,0]) (inl [1,3,0] n (ax [1,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [0,1]) (inl [1,2,0] n (tens [3,0]
        (ax [0,3,0] [0,1,2,0]) (inr [1,3,0] n (ax [1,1] [1,1,3,0]))))))]),
  ([conj p (disj n n),disj p n],[
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [1,1]) (inr [1,2,0] n (tens [3,0]
        (ax [0,3,0] [1,1,2,0]) (inl [1,3,0] n (ax [0,1] [0,1,3,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [1,1]) (inl [1,2,0] n (tens [3,0]
        (ax [0,3,0] [0,1,2,0]) (inr [1,3,0] n (ax [0,1] [1,1,3,0]))))))]),
  ([conj p (disj n n),n,p],[
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inr [1,2,0] n (tens [3,0] (ax [0,3,0] [1,1,2,0])
        (inl [1,3,0] n (ax [2] [0,1,3,0]))))),
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inl [1,2,0] n (tens [3,0] (ax [0,3,0] [0,1,2,0])
        (inr [1,3,0] n (ax [2] [1,1,3,0])))))]),
  ([conj p (disj n p),conj p n,n],[
    tens [0] (tens [1] (ax [0,1] [2]) (ax [0,0] [1,1])) (par [1,0] (ax [1,1,0] [0,1,0])),
    tens [0] (ax [0,0] [2]) (par [1,0] (tens [1] (ax [0,1] [0,1,0]) (ax [1,1,0] [1,1])))]),
  ([conj p (disj n p),disj (conj n n) p],[
    par [1] (tens [0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [0,0] [1,0,1])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,1] [1,0,1])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj p (disj n p),disj (conj n p) n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [1,1])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (par [1,0] (tens [0,1] (ax [1,1,0] [0,0,1])
        (ax [1,0,1] [0,1,0]))))]),
  ([conj p (disj n p),disj (conj p n) n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [0,0] [1,0,1])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (par [1,0] (tens [0,1] (ax [0,0,1] [0,1,0])
        (ax [1,1,0] [1,0,1]))))]),
  ([conj p (disj n p),disj n (conj n p)],[
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [0,1])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (par [1,0] (tens [1,1] (ax [1,1,0] [0,1,1])
        (ax [1,1,1] [0,1,0]))))]),
  ([conj p (disj n p),disj n (conj p n)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [0,0] [1,1,1])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (par [1,0] (tens [1,1] (ax [0,1,1] [0,1,0])
        (ax [1,1,0] [1,1,1]))))]),
  ([conj p (disj n p),disj n n],[
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [1,1]) (inl [1,2,0] p (tens [3,0]
        (ax [0,3,0] [0,1,2,0]) (inr [1,3,0] n (ax [1,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [0,1]) (inl [1,2,0] p (tens [3,0]
        (ax [0,3,0] [0,1,2,0]) (inr [1,3,0] n (ax [1,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [0,1]) (inl [1,2,0] p (tens [3,0] (ax [0,3,0] [1,1])
        (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [0,1]) (inr [1,2,0] n (tens [3,0] (ax [0,3,0] [1,1])
        (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))))]),
  ([conj p (disj n p),disj p (conj n n)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [0,0] [1,1,1])) (par [1,0]
        (ax [1,1,0] [0,1,0]))),
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [0,1] [1,1,1])) (par [1,0]
        (ax [1,1,0] [0,1,0])))]),
  ([conj p (disj n p),n,n],[
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inl [1,2,0] p (tens [3,0] (ax [0,3,0] [0,1,2,0])
        (inr [1,3,0] n (ax [1,1,3,0] [2]))))),
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inl [1,2,0] p (tens [3,0] (ax [0,3,0] [2])
        (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0])))))]),
  ([conj p (disj n p),n],[
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inl [1,2,0] p (tens [3,0] (ax [0,3,0] [0,1,2,0])
        (par [1,3,0] (ax [1,1,3,0] [0,1,3,0]))))),
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inl [1,2,0] p (con [0,1,2,0] (tens [3,0]
        (ax [0,3,0] [2,0,1,2,0]) (inr [1,3,0] n (ax [1,1,3,0] [3,0,1,2,0])))))),
    con [0] (tens [2,0] (ax [0,2,0] [1]) (par [1,2,0] (tens [3,0] (ax [0,3,0] [0,1,2,0])
        (inl [1,3,0] p (ax [1,1,2,0] [0,1,3,0]))))),
    con [0] (con [1] (tens [2,0] (ax [0,2,0] [2,1]) (inl [1,2,0] p (tens [3,0]
        (ax [0,3,0] [0,1,2,0]) (inr [1,3,0] n (ax [1,1,3,0] [3,1])))))),
    con [0] (con [1] (tens [2,0] (ax [0,2,0] [2,1]) (inl [1,2,0] p (tens [3,0] (ax [0,3,0] [3,1])
        (inr [1,3,0] n (ax [1,1,3,0] [0,1,2,0]))))))]),
  ([conj p (disj p n),conj p n,n],[
    tens [0] (tens [1] (ax [0,1] [2]) (ax [0,0] [1,1])) (par [1,0] (ax [0,1,0] [1,1,0])),
    tens [0] (ax [0,0] [2]) (par [1,0] (tens [1] (ax [0,1] [1,1,0]) (ax [0,1,0] [1,1])))]),
  ([conj p (disj p n),disj (conj n n) p],[
    par [1] (tens [0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [0,0] [1,0,1])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,1] [1,0,1])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj p (disj p n),disj (conj n p) n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [1,1])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (par [1,0] (tens [0,1] (ax [0,1,0] [0,0,1])
        (ax [1,0,1] [1,1,0]))))]),
  ([conj p (disj p n),disj (conj p n) n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [0,0] [1,0,1])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (par [1,0] (tens [0,1] (ax [0,0,1] [1,1,0])
        (ax [0,1,0] [1,0,1]))))]),
  ([conj p (disj p n),disj n (conj n p)],[
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [0,1])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (par [1,0] (tens [1,1] (ax [0,1,0] [0,1,1])
        (ax [1,1,1] [1,1,0]))))]),
  ([conj p (disj p n),disj n (conj p n)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [0,0] [1,1,1])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (par [1,0] (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [0,1,0] [1,1,1]))))]),
  ([conj p (disj p n),disj n n],[
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [1,1]) (inr [1,2,0] p (tens [3,0]
        (ax [0,3,0] [1,1,2,0]) (inl [1,3,0] n (ax [0,1,3,0] [0,1])))))),
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [0,1]) (inr [1,2,0] p (tens [3,0]
        (ax [0,3,0] [1,1,2,0]) (inl [1,3,0] n (ax [0,1,3,0] [1,1])))))),
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [0,1]) (inr [1,2,0] p (tens [3,0] (ax [0,3,0] [1,1])
        (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))),
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [0,1]) (inl [1,2,0] n (tens [3,0] (ax [0,3,0] [1,1])
        (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))))]),
  ([conj p (disj p n),disj p (conj n n)],[
    par [1] (tens [0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [0,0] [1,1,1])) (par [1,0]
        (ax [0,1,0] [1,1,0]))),
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [0,1] [1,1,1])) (par [1,0]
        (ax [0,1,0] [1,1,0])))]),
  ([conj p (disj p n),n,n],[
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inr [1,2,0] p (tens [3,0] (ax [0,3,0] [1,1,2,0])
        (inl [1,3,0] n (ax [0,1,3,0] [2]))))),
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inr [1,2,0] p (tens [3,0] (ax [0,3,0] [2])
        (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0])))))]),
  ([conj p (disj p n),n],[
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inr [1,2,0] p (tens [3,0] (ax [0,3,0] [1,1,2,0])
        (par [1,3,0] (ax [0,1,3,0] [1,1,3,0]))))),
    con [0] (tens [2,0] (ax [0,2,0] [1]) (inr [1,2,0] p (con [1,1,2,0] (tens [3,0]
        (ax [0,3,0] [2,1,1,2,0]) (inl [1,3,0] n (ax [0,1,3,0] [3,1,1,2,0])))))),
    con [0] (tens [2,0] (ax [0,2,0] [1]) (par [1,2,0] (tens [3,0] (ax [0,3,0] [1,1,2,0])
        (inr [1,3,0] p (ax [0,1,2,0] [1,1,3,0]))))),
    con [0] (con [1] (tens [2,0] (ax [0,2,0] [2,1]) (inr [1,2,0] p (tens [3,0]
        (ax [0,3,0] [1,1,2,0]) (inl [1,3,0] n (ax [0,1,3,0] [3,1])))))),
    con [0] (con [1] (tens [2,0] (ax [0,2,0] [2,1]) (inr [1,2,0] p (tens [3,0] (ax [0,3,0] [3,1])
        (inl [1,3,0] n (ax [0,1,3,0] [1,1,2,0]))))))]),
  ([conj p (disj p p),disj (conj n n) n],[
    par [1] (tens [0] (ax [0,0] [1,1]) (par [1,0] (tens [0,1] (ax [1,1,0] [0,0,1])
        (ax [0,1,0] [1,0,1])))),
    par [1] (tens [0] (ax [0,0] [1,1]) (par [1,0] (tens [0,1] (ax [0,1,0] [0,0,1])
        (ax [1,1,0] [1,0,1]))))]),
  ([conj p (disj p p),disj n (conj n n)],[
    par [1] (tens [0] (ax [0,0] [0,1]) (par [1,0] (tens [1,1] (ax [1,1,0] [0,1,1])
        (ax [0,1,0] [1,1,1])))),
    par [1] (tens [0] (ax [0,0] [0,1]) (par [1,0] (tens [1,1] (ax [0,1,0] [0,1,1])
        (ax [1,1,0] [1,1,1]))))]),
  ([conj p n,conj p n,disj n p],[
    par [2] (tens [0] (ax [0,0] [0,2]) (tens [1] (ax [0,1] [1,0]) (ax [1,2] [1,1])))]),
  ([conj p n,conj p n,disj p n],[
    par [2] (tens [0] (ax [0,0] [1,2]) (tens [1] (ax [0,1] [1,0]) (ax [0,2] [1,1])))]),
  ([conj p n,conj p n,n,p],[
    tens [0] (ax [0,0] [2]) (tens [1] (ax [0,1] [1,0]) (ax [3] [1,1]))]),
  ([conj p n,conj p p,disj n n],[
    par [2] (tens [0] (ax [0,0] [1,2]) (tens [1] (ax [0,1] [1,0]) (ax [1,1] [0,2]))),
    par [2] (tens [0] (ax [0,0] [0,2]) (tens [1] (ax [0,1] [1,0]) (ax [1,1] [1,2]))),
    par [2] (tens [0] (ax [0,0] [1,2]) (tens [1] (ax [0,1] [0,2]) (ax [1,1] [1,0]))),
    par [2] (tens [0] (ax [0,0] [0,2]) (tens [1] (ax [0,1] [1,2]) (ax [1,1] [1,0])))]),
  ([conj p n,conj p p,n,n],[
    tens [0] (ax [0,0] [2]) (tens [1] (ax [0,1] [1,0]) (ax [1,1] [3])),
    tens [0] (ax [0,0] [3]) (tens [1] (ax [0,1] [2]) (ax [1,1] [1,0]))]),
  ([conj p n,conj p p,n],[
    con [2] (tens [0] (ax [0,0] [2,2]) (tens [1] (ax [0,1] [1,0]) (ax [1,1] [3,2]))),
    con [2] (tens [0] (ax [0,0] [3,2]) (tens [1] (ax [0,1] [2,2]) (ax [1,1] [1,0]))),
    tens [0] (ax [0,0] [2]) (con [1,0] (tens [1] (ax [0,1] [2,1,0]) (ax [1,1] [3,1,0])))]),
  ([conj p n,disj (conj n n) (disj p p)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [1,1,1] [0,0,1]) (ax [0,0] [1,0,1]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,1,1] [0,0,1]) (ax [0,0] [1,0,1]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,1,1] [1,0,1]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [0,1,1] [1,0,1]))
        (ax [1,1,1] [1,0])))])]

def rows3j : Rows := [
  ([conj p n,disj (conj n n) p,p],[
    par [1] (tens [0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [0,0] [1,0,1])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,1] [1,0,1])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [0,1] (ax [2] [0,0,1]) (ax [0,0] [1,0,1])) (ax [1,1] [1,0])),
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [2] [1,0,1])) (ax [1,1] [1,0]))]),
  ([conj p n,disj (conj n n) p],[
    par [1] (con [1,1] (tens [0] (tens [0,1] (ax [2,1,1] [0,0,1]) (ax [0,0] [1,0,1]))
        (ax [3,1,1] [1,0]))),
    par [1] (con [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [2,1,1] [1,0,1]))
        (ax [3,1,1] [1,0]))),
    par [1] (tens [0] (con [0,0] (tens [0,1] (ax [2,0,0] [0,0,1]) (ax [3,0,0] [1,0,1])))
        (ax [1,1] [1,0]))]),
  ([conj p n,disj (conj n p) (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [0,1,1]))
        (ax [1,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [0,1] (ax [1,1,1] [0,0,1])
        (ax [1,0,1] [1,0]))))]),
  ([conj p n,disj (conj n p) (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [1,1,1]))
        (ax [0,1,1] [1,0]))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [0,1] (ax [0,1,1] [0,0,1])
        (ax [1,0,1] [1,0]))))]),
  ([conj p n,disj (conj n p) n,p],[
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [1,1])) (ax [2] [1,0])),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [0,1] (ax [2] [0,0,1]) (ax [1,0,1] [1,0])))]),
  ([conj p n,disj (conj n p) p,n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [2])) (ax [1,1] [1,0])),
    par [1] (tens [0] (ax [0,0] [2]) (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0,1] [1,0])))]),
  ([conj p n,disj (conj p n) (disj n p)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,1,1] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,1,1]) (ax [0,0] [1,0,1]))
        (ax [1,1,1] [1,0])))]),
  ([conj p n,disj (conj p n) (disj p n)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [0,1,1] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1,1]) (ax [0,0] [1,0,1]))
        (ax [0,1,1] [1,0])))]),
  ([conj p n,disj (conj p n) n,p],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [0,0] [1,0,1])) (ax [2] [1,0])),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [0,1] (ax [0,0,1] [1,0]) (ax [2] [1,0,1])))]),
  ([conj p n,disj (conj p n) p,n],[
    par [1] (tens [0] (ax [0,0] [2]) (tens [0,1] (ax [0,0,1] [1,0]) (ax [1,1] [1,0,1]))),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [2]) (ax [0,0] [1,0,1])) (ax [1,1] [1,0]))]),
  ([conj p n,disj (conj p p) (disj n n)],[
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,1] [0,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,1] [1,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [0,1] (ax [0,0,1] [0,1,1])
        (ax [1,0,1] [1,0])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [0,1] (ax [0,0,1] [1,1,1])
        (ax [1,0,1] [1,0]))))]),
  ([conj p n,disj (conj p p) n,n],[
    par [1] (tens [0] (ax [0,0] [2]) (tens [0,1] (ax [0,0,1] [1,0]) (ax [1,0,1] [1,1]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [0,1] (ax [0,0,1] [1,0]) (ax [1,0,1] [2]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [0,1] (ax [0,0,1] [2]) (ax [1,0,1] [1,0]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0,1] [1,0])))]),
  ([conj p n,disj (conj p p) n],[
    par [1] (con [1,1] (tens [0] (ax [0,0] [2,1,1]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,1] [3,1,1])))),
    par [1] (con [1,1] (tens [0] (ax [0,0] [2,1,1]) (tens [0,1] (ax [0,0,1] [3,1,1])
        (ax [1,0,1] [1,0])))),
    par [1] (tens [0] (ax [0,0] [1,1]) (con [1,0] (tens [0,1] (ax [0,0,1] [2,1,0])
        (ax [1,0,1] [3,1,0]))))]),
  ([conj p n,disj (disj n n) (conj p p)],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,1,1] [0,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,1,1] [1,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,1] (ax [0,1,1] [0,0,1])
        (ax [1,1,1] [1,0])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,1] (ax [0,1,1] [1,0,1])
        (ax [1,1,1] [1,0]))))]),
  ([conj p n,disj (disj n p) (conj n p)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [0,0,1]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,1] (ax [1,0,1] [0,1,1])
        (ax [1,1,1] [1,0]))))]),
  ([conj p n,disj (disj n p) (conj p n)],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,0,1] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0,1]) (ax [0,0] [1,1,1]))
        (ax [1,0,1] [1,0])))]),
  ([conj p n,disj (disj p n) (conj n p)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [1,0,1]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,1] (ax [0,0,1] [0,1,1])
        (ax [1,1,1] [1,0]))))]),
  ([conj p n,disj (disj p n) (conj p n)],[
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [0,0,1] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [1,0,1]) (ax [0,0] [1,1,1]))
        (ax [0,0,1] [1,0])))]),
  ([conj p n,disj (disj p p) (conj n n)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [1,0,1] [0,1,1]) (ax [0,0] [1,1,1]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0,1] [0,1,1]) (ax [0,0] [1,1,1]))
        (ax [1,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,0,1] [1,1,1]))
        (ax [0,0,1] [1,0]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [0,0,1] [1,1,1]))
        (ax [1,0,1] [1,0])))]),
  ([conj p n,disj n (conj n p),p],[
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [0,1])) (ax [2] [1,0])),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,1] (ax [2] [0,1,1]) (ax [1,1,1] [1,0])))]),
  ([conj p n,disj n (conj p n),p],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [0,0] [1,1,1])) (ax [2] [1,0])),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,1] (ax [0,1,1] [1,0]) (ax [2] [1,1,1])))]),
  ([conj p n,disj n (conj p p),n],[
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,1] (ax [0,1,1] [1,0]) (ax [1,1,1] [0,1]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,1] (ax [0,1,1] [1,0]) (ax [1,1,1] [2]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,1] (ax [0,1,1] [2]) (ax [1,1,1] [1,0]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [1,0])))]),
  ([conj p n,disj n (conj p p)],[
    par [1] (con [0,1] (tens [0] (ax [0,0] [2,0,1]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,1,1] [3,0,1])))),
    par [1] (con [0,1] (tens [0] (ax [0,0] [2,0,1]) (tens [1,1] (ax [0,1,1] [3,0,1])
        (ax [1,1,1] [1,0])))),
    par [1] (tens [0] (ax [0,0] [0,1]) (con [1,0] (tens [1,1] (ax [0,1,1] [2,1,0])
        (ax [1,1,1] [3,1,0]))))]),
  ([conj p n,disj n p],[
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [0,1]) (tens [3,0] (ax [0,3,0] [1,2,0])
        (ax [1,1] [1,3,0]))))]),
  ([conj p n,disj p (conj n n),p],[
    par [1] (tens [0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [0,0] [1,1,1])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [0,1] [1,1,1])) (ax [2] [1,0])),
    par [1] (tens [0] (tens [1,1] (ax [2] [0,1,1]) (ax [0,0] [1,1,1])) (ax [0,1] [1,0])),
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [2] [1,1,1])) (ax [0,1] [1,0]))]),
  ([conj p n,disj p (conj n n)],[
    par [1] (con [0,1] (tens [0] (tens [1,1] (ax [2,0,1] [0,1,1]) (ax [0,0] [1,1,1]))
        (ax [3,0,1] [1,0]))),
    par [1] (con [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [2,0,1] [1,1,1]))
        (ax [3,0,1] [1,0]))),
    par [1] (tens [0] (con [0,0] (tens [1,1] (ax [2,0,0] [0,1,1]) (ax [3,0,0] [1,1,1])))
        (ax [0,1] [1,0]))]),
  ([conj p n,disj p (conj n p),n],[
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [2])) (ax [0,1] [1,0])),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [1,0])))]),
  ([conj p n,disj p (conj p n),n],[
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,1] (ax [0,1,1] [1,0]) (ax [0,1] [1,1,1]))),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [2]) (ax [0,0] [1,1,1])) (ax [0,1] [1,0]))]),
  ([conj p n,disj p n],[
    con [0] (par [1] (tens [2,0] (ax [0,2,0] [1,1]) (tens [3,0] (ax [0,3,0] [1,2,0])
        (ax [0,1] [1,3,0]))))]),
  ([conj p n,n,p],[
    con [0] (tens [2,0] (ax [0,2,0] [1]) (tens [3,0] (ax [0,3,0] [1,2,0]) (ax [2] [1,3,0])))]),
  ([conj p p,disj (conj n n) (disj n p)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [1,1,1] [0,0,1]) (ax [0,0] [1,0,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,1,1] [1,0,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,1,1] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [0,1] (ax [1,1,1] [0,0,1])
        (ax [1,0] [1,0,1]))))]),
  ([conj p p,disj (conj n n) (disj p n)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,1,1] [0,0,1]) (ax [0,0] [1,0,1]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [0,1,1] [1,0,1]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [0,1,1] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [0,1] (ax [0,1,1] [0,0,1])
        (ax [1,0] [1,0,1]))))]),
  ([conj p p,disj (conj n n) n,p],[
    par [1] (tens [0] (tens [0,1] (ax [2] [0,0,1]) (ax [0,0] [1,0,1])) (ax [1,0] [1,1])),
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [2] [1,0,1])) (ax [1,0] [1,1])),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [0,1] (ax [1,0] [0,0,1]) (ax [2] [1,0,1]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [0,1] (ax [2] [0,0,1]) (ax [1,0] [1,0,1])))]),
  ([conj p p,disj (conj n n) n],[
    par [1] (tens [0] (con [0,0] (tens [0,1] (ax [2,0,0] [0,0,1]) (ax [3,0,0] [1,0,1])))
        (ax [1,0] [1,1])),
    par [1] (tens [0] (ax [0,0] [1,1]) (con [1,0] (tens [0,1] (ax [2,1,0] [0,0,1])
        (ax [3,1,0] [1,0,1]))))]),
  ([conj p p,disj (conj n n) p,n],[
    par [1] (tens [0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [0,0] [1,0,1])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,1] [1,0,1])) (ax [1,0] [2])),
    par [1] (tens [0] (ax [0,0] [2]) (tens [0,1] (ax [1,0] [0,0,1]) (ax [1,1] [1,0,1]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0] [1,0,1])))]),
  ([conj p p,disj (conj n n) p],[
    par [1] (tens [0,1] (con [0,0,1] (tens [0] (ax [0,0] [2,0,0,1]) (ax [1,0] [3,0,0,1])))
        (ax [1,1] [1,0,1])),
    par [1] (tens [0,1] (ax [1,1] [0,0,1]) (con [1,0,1] (tens [0] (ax [0,0] [2,1,0,1])
        (ax [1,0] [3,1,0,1]))))]),
  ([conj p p,disj (conj n p) (disj n n)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [1,1,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [0,1,1]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,0,1] [0,1,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,0,1] [1,1,1]))))]),
  ([conj p p,disj (conj n p) n,n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [1,1])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [2])) (ax [1,0] [1,1])),
    par [1] (tens [0] (ax [0,0] [2]) (tens [0,1] (ax [1,0] [0,0,1]) (ax [1,0,1] [1,1]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [0,1] (ax [1,0] [0,0,1]) (ax [1,0,1] [2])))]),
  ([conj p p,disj (conj n p) n],[
    par [1] (con [1,1] (tens [0] (tens [0,1] (ax [0,0] [0,0,1]) (ax [1,0,1] [2,1,1]))
        (ax [1,0] [3,1,1]))),
    par [1] (tens [0,1] (con [0,0,1] (tens [0] (ax [0,0] [2,0,0,1]) (ax [1,0] [3,0,0,1])))
        (ax [1,0,1] [1,1])),
    par [1] (con [1,1] (tens [0] (ax [0,0] [2,1,1]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,0,1] [3,1,1]))))]),
  ([conj p p,disj (conj p n) (disj n n)],[
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1,1]) (ax [0,0] [1,0,1]))
        (ax [1,0] [0,1,1]))),
    par [1] (par [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [0,1,1]) (ax [0,0] [1,0,1]))
        (ax [1,0] [1,1,1]))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [0,1,1]) (tens [0,1] (ax [0,0,1] [1,1,1])
        (ax [1,0] [1,0,1])))),
    par [1] (par [1,1] (tens [0] (ax [0,0] [1,1,1]) (tens [0,1] (ax [0,0,1] [0,1,1])
        (ax [1,0] [1,0,1]))))]),
  ([conj p p,disj (conj p n) n,n],[
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [0,0] [1,0,1])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [0,1] (ax [0,0,1] [2]) (ax [0,0] [1,0,1])) (ax [1,0] [1,1])),
    par [1] (tens [0] (ax [0,0] [2]) (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0] [1,0,1]))),
    par [1] (tens [0] (ax [0,0] [1,1]) (tens [0,1] (ax [0,0,1] [2]) (ax [1,0] [1,0,1])))]),
  ([conj p p,disj (conj p n) n],[
    par [1] (con [1,1] (tens [0] (tens [0,1] (ax [0,0,1] [2,1,1]) (ax [0,0] [1,0,1]))
        (ax [1,0] [3,1,1]))),
    par [1] (con [1,1] (tens [0] (ax [0,0] [2,1,1]) (tens [0,1] (ax [0,0,1] [3,1,1])
        (ax [1,0] [1,0,1])))),
    par [1] (tens [0,1] (ax [0,0,1] [1,1]) (con [1,0,1] (tens [0] (ax [0,0] [2,1,0,1])
        (ax [1,0] [3,1,0,1]))))]),
  ([conj p p,disj (disj n n) (conj n p)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [1,0,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [0,0,1]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,1,1] [0,0,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,1,1] [1,0,1]))))]),
  ([conj p p,disj (disj n n) (conj p n)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [1,0,1]) (ax [0,0] [1,1,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [0,0,1]) (ax [0,0] [1,1,1]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,1] (ax [0,1,1] [1,0,1])
        (ax [1,0] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,1] (ax [0,1,1] [0,0,1])
        (ax [1,0] [1,1,1]))))]),
  ([conj p p,disj (disj n p) (conj n n)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [1,0,1] [0,1,1]) (ax [0,0] [1,1,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,0,1] [1,1,1]))
        (ax [1,0] [0,0,1]))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,0,1] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [0,0,1]) (tens [1,1] (ax [1,0,1] [0,1,1])
        (ax [1,0] [1,1,1]))))]),
  ([conj p p,disj (disj p n) (conj n n)],[
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0,1] [0,1,1]) (ax [0,0] [1,1,1]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [0,0,1] [1,1,1]))
        (ax [1,0] [1,0,1]))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [0,0,1] [1,1,1])))),
    par [1] (par [0,1] (tens [0] (ax [0,0] [1,0,1]) (tens [1,1] (ax [0,0,1] [0,1,1])
        (ax [1,0] [1,1,1]))))]),
  ([conj p p,disj n (conj n n),p],[
    par [1] (tens [0] (tens [1,1] (ax [2] [0,1,1]) (ax [0,0] [1,1,1])) (ax [1,0] [0,1])),
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [2] [1,1,1])) (ax [1,0] [0,1])),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,1] (ax [1,0] [0,1,1]) (ax [2] [1,1,1]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,1] (ax [2] [0,1,1]) (ax [1,0] [1,1,1])))]),
  ([conj p p,disj n (conj n n)],[
    par [1] (tens [0] (con [0,0] (tens [1,1] (ax [2,0,0] [0,1,1]) (ax [3,0,0] [1,1,1])))
        (ax [1,0] [0,1])),
    par [1] (tens [0] (ax [0,0] [0,1]) (con [1,0] (tens [1,1] (ax [2,1,0] [0,1,1])
        (ax [3,1,0] [1,1,1]))))]),
  ([conj p p,disj n (conj n p),n],[
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [0,1])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [2])) (ax [1,0] [0,1])),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,1] (ax [1,0] [0,1,1]) (ax [1,1,1] [0,1]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,1] (ax [1,0] [0,1,1]) (ax [1,1,1] [2])))]),
  ([conj p p,disj n (conj n p)],[
    par [1] (con [0,1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [2,0,1]))
        (ax [1,0] [3,0,1]))),
    par [1] (tens [1,1] (con [0,1,1] (tens [0] (ax [0,0] [2,0,1,1]) (ax [1,0] [3,0,1,1])))
        (ax [1,1,1] [0,1])),
    par [1] (con [0,1] (tens [0] (ax [0,0] [2,0,1]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,1,1] [3,0,1]))))]),
  ([conj p p,disj n (conj p n),n],[
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [0,0] [1,1,1])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [1,1] (ax [0,1,1] [2]) (ax [0,0] [1,1,1])) (ax [1,0] [0,1])),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,0] [1,1,1]))),
    par [1] (tens [0] (ax [0,0] [0,1]) (tens [1,1] (ax [0,1,1] [2]) (ax [1,0] [1,1,1])))]),
  ([conj p p,disj n (conj p n)],[
    par [1] (con [0,1] (tens [0] (tens [1,1] (ax [0,1,1] [2,0,1]) (ax [0,0] [1,1,1]))
        (ax [1,0] [3,0,1]))),
    par [1] (con [0,1] (tens [0] (ax [0,0] [2,0,1]) (tens [1,1] (ax [0,1,1] [3,0,1])
        (ax [1,0] [1,1,1])))),
    par [1] (tens [1,1] (ax [0,1,1] [0,1]) (con [1,1,1] (tens [0] (ax [0,0] [2,1,1,1])
        (ax [1,0] [3,1,1,1]))))]),
  ([conj p p,disj p (conj n n),n],[
    par [1] (tens [0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [0,0] [1,1,1])) (ax [1,0] [2])),
    par [1] (tens [0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [0,1] [1,1,1])) (ax [1,0] [2])),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,1] (ax [1,0] [0,1,1]) (ax [0,1] [1,1,1]))),
    par [1] (tens [0] (ax [0,0] [2]) (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,0] [1,1,1])))]),
  ([conj p p,disj p (conj n n)],[
    par [1] (tens [1,1] (con [0,1,1] (tens [0] (ax [0,0] [2,0,1,1]) (ax [1,0] [3,0,1,1])))
        (ax [0,1] [1,1,1])),
    par [1] (tens [1,1] (ax [0,1] [0,1,1]) (con [1,1,1] (tens [0] (ax [0,0] [2,1,1,1])
        (ax [1,0] [3,1,1,1]))))]),
  ([disj (conj n n) (conj n p),disj p p],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [1,1] [0,1,0]) (ax [1,1,0] [0,0,0]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1] [0,1,0]) (ax [1,1,0] [0,0,0]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,0] [1,0,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,1,0] [1,0,0]))))]),
  ([disj (conj n n) (conj n p),p,p],[
    par [0] (tens [0,0] (tens [1,0] (ax [1] [0,1,0]) (ax [1,1,0] [0,0,0])) (ax [2] [1,0,0])),
    par [0] (tens [0,0] (ax [2] [0,0,0]) (tens [1,0] (ax [1] [0,1,0]) (ax [1,1,0] [1,0,0])))]),
  ([disj (conj n n) (conj n p),p],[
    par [0] (con [1] (tens [0,0] (tens [1,0] (ax [2,1] [0,1,0]) (ax [1,1,0] [0,0,0]))
        (ax [3,1] [1,0,0]))),
    par [0] (tens [1,0] (ax [1] [0,1,0]) (con [1,1,0] (tens [0,0] (ax [2,1,1,0] [0,0,0])
        (ax [3,1,1,0] [1,0,0])))),
    par [0] (con [1] (tens [0,0] (ax [3,1] [0,0,0]) (tens [1,0] (ax [2,1] [0,1,0])
        (ax [1,1,0] [1,0,0]))))]),
  ([disj (conj n n) (conj p n),disj p p],[
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [0,1] [1,1,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [1,1] [1,1,0])))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [0,1] [1,1,0]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1] [1,1,0]))
        (ax [0,1] [1,0,0])))]),
  ([disj (conj n n) (conj p n),p,p],[
    par [0] (tens [0,0] (ax [1] [0,0,0]) (tens [1,0] (ax [0,1,0] [1,0,0]) (ax [2] [1,1,0]))),
    par [0] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [2] [1,1,0])) (ax [1] [1,0,0]))]),
  ([disj (conj n n) (conj p n),p],[
    par [0] (tens [1,0] (con [0,1,0] (tens [0,0] (ax [2,0,1,0] [0,0,0]) (ax [3,0,1,0] [1,0,0])))
        (ax [1] [1,1,0])),
    par [0] (con [1] (tens [0,0] (ax [2,1] [0,0,0]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [3,1] [1,1,0])))),
    par [0] (con [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [3,1] [1,1,0]))
        (ax [2,1] [1,0,0])))])]

def rows3k : Rows := [
  ([disj (conj n n) (conj p p),disj n p],[
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [1,1,0] [0,1])))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [0,1]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,1]) (ax [1,1,0] [0,0,0]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,0] [1,0,0]))))]),
  ([disj (conj n n) (conj p p),disj p n],[
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [1,1,0] [1,1])))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [1,1]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [1,1]) (ax [1,1,0] [0,0,0]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,1,0] [1,0,0]))))]),
  ([disj (conj n n) (conj p p),n,p],[
    par [0] (tens [0,0] (ax [2] [0,0,0]) (tens [1,0] (ax [0,1,0] [1,0,0]) (ax [1,1,0] [1]))),
    par [0] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [1])) (ax [2] [1,0,0])),
    par [0] (tens [0,0] (tens [1,0] (ax [0,1,0] [1]) (ax [1,1,0] [0,0,0])) (ax [2] [1,0,0])),
    par [0] (tens [0,0] (ax [2] [0,0,0]) (tens [1,0] (ax [0,1,0] [1]) (ax [1,1,0] [1,0,0])))]),
  ([disj (conj n n) (conj p p),n],[
    par [0] (tens [1,0] (con [0,1,0] (tens [0,0] (ax [2,0,1,0] [0,0,0]) (ax [3,0,1,0] [1,0,0])))
        (ax [1,1,0] [1])),
    par [0] (tens [1,0] (ax [0,1,0] [1]) (con [1,1,0] (tens [0,0] (ax [2,1,1,0] [0,0,0])
        (ax [3,1,1,0] [1,0,0]))))]),
  ([disj (conj n n) (conj p p),p],[
    par [0] (tens [0,0] (con [0,0,0] (tens [1,0] (ax [0,1,0] [2,0,0,0]) (ax [1,1,0] [3,0,0,0])))
        (ax [1] [1,0,0])),
    par [0] (tens [0,0] (ax [1] [0,0,0]) (con [1,0,0] (tens [1,0] (ax [0,1,0] [2,1,0,0])
        (ax [1,1,0] [3,1,0,0]))))]),
  ([disj (conj n n) n,disj (conj p p) p],[
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [0,1] (ax [0,0,1] [1,0,0])
        (ax [1,0,1] [1,0])))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,0]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [1,0]) (ax [1,0,1] [0,0,0]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,1] [1,0,0]))))]),
  ([disj (conj n n) n,disj p (conj p p)],[
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,1] (ax [0,1,1] [1,0,0])
        (ax [1,1,1] [1,0])))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [1,0]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [1,0]) (ax [1,1,1] [0,0,0]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,1,1] [1,0,0]))))]),
  ([disj (conj n n) p,disj (conj n p) p],[
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0,1] [0,0,0]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [1,0] [0,0,1]) (ax [1,0,1] [0,0,0]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [0,1] (ax [1,1] [0,0,1])
        (ax [1,0,1] [1,0,0])))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [0,1] (ax [1,0] [0,0,1])
        (ax [1,0,1] [1,0,0]))))]),
  ([disj (conj n n) p,disj (conj p n) p],[
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [0,1] (ax [0,0,1] [1,0,0])
        (ax [1,1] [1,0,1])))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,1] [1,0,1]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [0,1] (ax [0,0,1] [1,0,0])
        (ax [1,0] [1,0,1])))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0] [1,0,1]))
        (ax [1,1] [1,0,0])))]),
  ([disj (conj n n) p,disj (conj p p) n],[
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [0,1] (ax [0,0,1] [1,0,0])
        (ax [1,0,1] [1,1])))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,1]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0,1] [0,0,0]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [0,1] (ax [0,0,1] [1,1])
        (ax [1,0,1] [1,0,0]))))]),
  ([disj (conj n n) p,disj n (conj p p)],[
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [1,1] (ax [0,1,1] [1,0,0])
        (ax [1,1,1] [0,1])))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [0,1]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [0,0,0]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [1,1] (ax [0,1,1] [0,1])
        (ax [1,1,1] [1,0,0]))))]),
  ([disj (conj n n) p,disj p (conj n p)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,0,0]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [1,0] [0,1,1]) (ax [1,1,1] [0,0,0]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,1,1] [1,0,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,1,1] [1,0,0]))))]),
  ([disj (conj n n) p,disj p (conj p n)],[
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [1,1] (ax [0,1,1] [1,0,0])
        (ax [0,1] [1,1,1])))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [0,1] [1,1,1]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,1] (ax [0,1,1] [1,0,0])
        (ax [1,0] [1,1,1])))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,0] [1,1,1]))
        (ax [0,1] [1,0,0])))]),
  ([disj (conj n p) (conj n n),disj p p],[
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [0,1] [1,1,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [1,1] [1,1,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,0,0] [1,1,0])))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,0,0] [1,1,0]))))]),
  ([disj (conj n p) (conj n n),p,p],[
    par [0] (tens [0,0] (ax [1] [0,0,0]) (tens [1,0] (ax [1,0,0] [0,1,0]) (ax [2] [1,1,0]))),
    par [0] (tens [0,0] (ax [1] [0,0,0]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,0,0] [1,1,0])))]),
  ([disj (conj n p) (conj n n),p],[
    par [0] (con [1] (tens [0,0] (ax [2,1] [0,0,0]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [3,1] [1,1,0])))),
    par [0] (tens [0,0] (ax [1] [0,0,0]) (con [1,0,0] (tens [1,0] (ax [2,1,0,0] [0,1,0])
        (ax [3,1,0,0] [1,1,0])))),
    par [0] (con [1] (tens [0,0] (ax [2,1] [0,0,0]) (tens [1,0] (ax [3,1] [0,1,0])
        (ax [1,0,0] [1,1,0]))))]),
  ([disj (conj n p) (conj n p),disj n p],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [1,1] [0,1,0]) (ax [1,1,0] [0,0,0]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [1,1,0] [0,1]))))]),
  ([disj (conj n p) (conj n p),disj p n],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1] [0,1,0]) (ax [1,1,0] [0,0,0]))
        (ax [1,0,0] [1,1]))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [1,1,0] [1,1]))))]),
  ([disj (conj n p) (conj n p),n,p],[
    par [0] (tens [0,0] (tens [1,0] (ax [2] [0,1,0]) (ax [1,1,0] [0,0,0])) (ax [1,0,0] [1])),
    par [0] (tens [0,0] (ax [2] [0,0,0]) (tens [1,0] (ax [1,0,0] [0,1,0]) (ax [1,1,0] [1])))]),
  ([disj (conj n p) (conj p n),disj n p],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1] [1,1,0]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,0,0] [1,1,0]))))]),
  ([disj (conj n p) (conj p n),disj p n],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [0,1] [1,1,0]))
        (ax [1,0,0] [1,1]))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,0,0] [1,1,0]))))]),
  ([disj (conj n p) (conj p n),n,p],[
    par [0] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [2] [1,1,0])) (ax [1,0,0] [1])),
    par [0] (tens [0,0] (ax [2] [0,0,0]) (tens [1,0] (ax [0,1,0] [1]) (ax [1,0,0] [1,1,0])))]),
  ([disj (conj n p) (conj p p),disj n n],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [0,1]))
        (ax [1,0,0] [1,1]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [1,1]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [1,1]) (ax [1,1,0] [0,0,0]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,1]) (ax [1,1,0] [0,0,0]))
        (ax [1,0,0] [1,1])))]),
  ([disj (conj n p) (conj p p),n,n],[
    par [0] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [2])) (ax [1,0,0] [1])),
    par [0] (tens [0,0] (tens [1,0] (ax [0,1,0] [1]) (ax [1,1,0] [0,0,0])) (ax [1,0,0] [2]))]),
  ([disj (conj n p) (conj p p),n],[
    par [0] (con [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,0,0]) (ax [1,1,0] [3,1]))
        (ax [1,0,0] [2,1]))),
    par [0] (tens [0,0] (con [0,0,0] (tens [1,0] (ax [0,1,0] [2,0,0,0]) (ax [1,1,0] [3,0,0,0])))
        (ax [1,0,0] [1])),
    par [0] (con [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [2,1]) (ax [1,1,0] [0,0,0]))
        (ax [1,0,0] [3,1])))]),
  ([disj (conj n p) (disj n p)],[
    par [0] (con [0,0] (par [1,0] (tens [2,0,0] (ax [1,1,0] [0,2,0,0]) (tens [3,0,0]
        (ax [1,2,0,0] [0,3,0,0]) (ax [1,3,0,0] [0,1,0])))))]),
  ([disj (conj n p) (disj p n)],[
    par [0] (con [0,0] (par [1,0] (tens [2,0,0] (ax [0,1,0] [0,2,0,0]) (tens [3,0,0]
        (ax [1,2,0,0] [0,3,0,0]) (ax [1,3,0,0] [1,1,0])))))]),
  ([disj (conj n p) n,disj (conj n p) p],[
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [1,1] [0,0,1]) (ax [1,0,1] [0,0,0]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [0,1] (ax [1,0,0] [0,0,1])
        (ax [1,0,1] [1,0]))))]),
  ([disj (conj n p) n,disj (conj p n) p],[
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,1] [1,0,1]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (ax [1,1] [0,0,0]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,0] [1,0,1]))))]),
  ([disj (conj n p) n,disj (conj p p) n],[
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,1]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0,1] [1,0]))
        (ax [1,0,0] [1,1]))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [1,1]) (ax [1,0,1] [0,0,0]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [1,0]) (ax [1,0,1] [0,0,0]))
        (ax [1,0,0] [1,1])))]),
  ([disj (conj n p) n,disj n (conj p p)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [0,1]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,1,1] [1,0]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [0,0,0]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [1,0]) (ax [1,1,1] [0,0,0]))
        (ax [1,0,0] [0,1])))]),
  ([disj (conj n p) n,disj p (conj n p)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,0,0]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,1] (ax [1,0,0] [0,1,1])
        (ax [1,1,1] [1,0]))))]),
  ([disj (conj n p) n,disj p (conj p n)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [0,1] [1,1,1]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,0,0] [1,1,1]))))]),
  ([disj (conj n p) n,p],[
    par [0] (con [0,0] (tens [2,0,0] (ax [1] [0,2,0,0]) (tens [3,0,0] (ax [1,2,0,0] [0,3,0,0])
        (ax [1,3,0,0] [1,0]))))]),
  ([disj (conj n p) p,disj (conj p n) n],[
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [0,0,0]) (ax [1,0] [1,0,1]))
        (ax [1,0,0] [1,1]))),
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [0,1] (ax [0,0,1] [1,1])
        (ax [1,0,0] [1,0,1]))))]),
  ([disj (conj n p) p,disj n (conj n p)],[
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [1,1] (ax [1,0,0] [0,1,1])
        (ax [1,1,1] [0,1])))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [1,0] [0,1,1]) (ax [1,1,1] [0,0,0]))
        (ax [1,0,0] [0,1])))]),
  ([disj (conj n p) p,disj n (conj p n)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,0,0]) (ax [1,0] [1,1,1]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [1,1] (ax [0,1,1] [0,1])
        (ax [1,0,0] [1,1,1]))))]),
  ([disj (conj n p) p,disj p (conj n n)],[
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [1,1] (ax [1,0,0] [0,1,1])
        (ax [0,1] [1,1,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,1] (ax [1,0,0] [0,1,1])
        (ax [1,0] [1,1,1])))),
    par [0] (par [1] (tens [0,0] (ax [1,0] [0,0,0]) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,0,0] [1,1,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,1] [0,0,0]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,0,0] [1,1,1]))))]),
  ([disj (conj n p) p,n],[
    par [0] (con [0,0] (tens [2,0,0] (ax [1,0] [0,2,0,0]) (tens [3,0,0] (ax [1,2,0,0] [0,3,0,0])
        (ax [1,3,0,0] [1]))))]),
  ([disj (conj p n) (conj n n),disj p p],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [1,1] [0,1,0]) (ax [0,0,0] [1,1,0]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1] [0,1,0]) (ax [0,0,0] [1,1,0]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1] [1,1,0]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [0,1] [1,1,0]))
        (ax [1,1] [1,0,0])))]),
  ([disj (conj p n) (conj n n),p,p],[
    par [0] (tens [0,0] (tens [1,0] (ax [1] [0,1,0]) (ax [0,0,0] [1,1,0])) (ax [2] [1,0,0])),
    par [0] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1] [1,1,0])) (ax [2] [1,0,0]))]),
  ([disj (conj p n) (conj n n),p],[
    par [0] (tens [0,0] (con [0,0,0] (tens [1,0] (ax [2,0,0,0] [0,1,0]) (ax [3,0,0,0] [1,1,0])))
        (ax [1] [1,0,0])),
    par [0] (con [1] (tens [0,0] (tens [1,0] (ax [2,1] [0,1,0]) (ax [0,0,0] [1,1,0]))
        (ax [3,1] [1,0,0]))),
    par [0] (con [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [2,1] [1,1,0]))
        (ax [3,1] [1,0,0])))]),
  ([disj (conj p n) (conj n p),disj n p],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [0,1]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,1,0] [1,0,0]))))]),
  ([disj (conj p n) (conj n p),disj p n],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [1,1]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,1,0] [1,0,0]))))]),
  ([disj (conj p n) (conj n p),n,p],[
    par [0] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [1])) (ax [2] [1,0,0])),
    par [0] (tens [0,0] (ax [0,0,0] [1]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,1,0] [1,0,0])))]),
  ([disj (conj p n) (conj p n),disj n p],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,1]) (ax [0,0,0] [1,1,0]))
        (ax [1,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [1,1] [1,1,0]))))]),
  ([disj (conj p n) (conj p n),disj p n],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [1,1]) (ax [0,0,0] [1,1,0]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [0,1] [1,1,0]))))]),
  ([disj (conj p n) (conj p n),n,p],[
    par [0] (tens [0,0] (tens [1,0] (ax [0,1,0] [1]) (ax [0,0,0] [1,1,0])) (ax [2] [1,0,0])),
    par [0] (tens [0,0] (ax [0,0,0] [1]) (tens [1,0] (ax [0,1,0] [1,0,0]) (ax [2] [1,1,0])))]),
  ([disj (conj p n) (conj p p),disj n n],[
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [1,1,0] [0,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [1,1,0] [1,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,1,0] [1,0,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,1,0] [1,0,0]))))]),
  ([disj (conj p n) (conj p p),n,n],[
    par [0] (tens [0,0] (ax [0,0,0] [1]) (tens [1,0] (ax [0,1,0] [1,0,0]) (ax [1,1,0] [2]))),
    par [0] (tens [0,0] (ax [0,0,0] [2]) (tens [1,0] (ax [0,1,0] [1]) (ax [1,1,0] [1,0,0])))]),
  ([disj (conj p n) (conj p p),n],[
    par [0] (con [1] (tens [0,0] (ax [0,0,0] [2,1]) (tens [1,0] (ax [0,1,0] [1,0,0])
        (ax [1,1,0] [3,1])))),
    par [0] (con [1] (tens [0,0] (ax [0,0,0] [3,1]) (tens [1,0] (ax [0,1,0] [2,1])
        (ax [1,1,0] [1,0,0])))),
    par [0] (tens [0,0] (ax [0,0,0] [1]) (con [1,0,0] (tens [1,0] (ax [0,1,0] [2,1,0,0])
        (ax [1,1,0] [3,1,0,0]))))]),
  ([disj (conj p n) (disj n p)],[
    par [0] (con [0,0] (par [1,0] (tens [2,0,0] (ax [0,2,0,0] [0,1,0]) (tens [3,0,0]
        (ax [0,3,0,0] [1,2,0,0]) (ax [1,1,0] [1,3,0,0])))))]),
  ([disj (conj p n) (disj p n)],[
    par [0] (con [0,0] (par [1,0] (tens [2,0,0] (ax [0,2,0,0] [1,1,0]) (tens [3,0,0]
        (ax [0,3,0,0] [1,2,0,0]) (ax [0,1,0] [1,3,0,0])))))]),
  ([disj (conj p n) n,disj (conj p n) p],[
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [0,1] (ax [0,0,1] [1,0,0])
        (ax [1,1] [1,0,1])))),
    par [0] (par [1] (tens [0,0] (tens [0,1] (ax [0,0,1] [1,0]) (ax [0,0,0] [1,0,1]))
        (ax [1,1] [1,0,0])))]),
  ([disj (conj p n) n,disj (conj p p) n],[
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [0,1] (ax [0,0,1] [1,0,0])
        (ax [1,0,1] [1,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [0,1] (ax [0,0,1] [1,0,0])
        (ax [1,0,1] [1,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [0,1] (ax [0,0,1] [1,1])
        (ax [1,0,1] [1,0,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [0,1] (ax [0,0,1] [1,0])
        (ax [1,0,1] [1,0,0]))))]),
  ([disj (conj p n) n,disj n (conj p p)],[
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [1,1] (ax [0,1,1] [1,0,0])
        (ax [1,1,1] [0,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,1] (ax [0,1,1] [1,0,0])
        (ax [1,1,1] [1,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [1,1] (ax [0,1,1] [0,1])
        (ax [1,1,1] [1,0,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,1,1] [1,0,0]))))]),
  ([disj (conj p n) n,disj p (conj n p)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,1,1] [1,0]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,1,1] [1,0,0]))))]),
  ([disj (conj p n) n,disj p (conj p n)],[
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [1,1] (ax [0,1,1] [1,0,0])
        (ax [0,1] [1,1,1])))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [1,0]) (ax [0,0,0] [1,1,1]))
        (ax [0,1] [1,0,0])))]),
  ([disj (conj p n) n,p],[
    par [0] (con [0,0] (tens [2,0,0] (ax [0,2,0,0] [1,0]) (tens [3,0,0] (ax [0,3,0,0] [1,2,0,0])
        (ax [1] [1,3,0,0]))))]),
  ([disj (conj p n) p,disj n (conj n p)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,1,1] [0,1]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,1,1] [1,0,0]))))])]

def rows3l : Rows := [
  ([disj (conj p n) p,disj n (conj p n)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [0,0,0] [1,1,1]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,1] (ax [0,1,1] [1,0,0])
        (ax [1,0] [1,1,1]))))]),
  ([disj (conj p n) p,disj p (conj n n)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [0,0,0] [1,1,1]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [0,1] [1,1,1]))
        (ax [1,0] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [1,0] [0,1,1]) (ax [0,0,0] [1,1,1]))
        (ax [0,1] [1,0,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,0] [1,1,1]))
        (ax [0,1] [1,0,0])))]),
  ([disj (conj p n) p,n],[
    par [0] (con [0,0] (tens [2,0,0] (ax [0,2,0,0] [1]) (tens [3,0,0] (ax [0,3,0,0] [1,2,0,0])
        (ax [1,0] [1,3,0,0]))))]),
  ([disj (conj p p) (conj n n),disj n p],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [1,1] [0,1,0]) (ax [0,0,0] [1,1,0]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1] [1,1,0]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [1,1] [1,1,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,0] (ax [1,1] [0,1,0])
        (ax [1,0,0] [1,1,0]))))]),
  ([disj (conj p p) (conj n n),disj p n],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1] [0,1,0]) (ax [0,0,0] [1,1,0]))
        (ax [1,0,0] [1,1]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [0,1] [1,1,0]))
        (ax [1,0,0] [1,1]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [0,1] [1,1,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [1,0] (ax [0,1] [0,1,0])
        (ax [1,0,0] [1,1,0]))))]),
  ([disj (conj p p) (conj n n),n,p],[
    par [0] (tens [0,0] (tens [1,0] (ax [2] [0,1,0]) (ax [0,0,0] [1,1,0])) (ax [1,0,0] [1])),
    par [0] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [2] [1,1,0])) (ax [1,0,0] [1])),
    par [0] (tens [0,0] (ax [0,0,0] [1]) (tens [1,0] (ax [1,0,0] [0,1,0]) (ax [2] [1,1,0]))),
    par [0] (tens [0,0] (ax [0,0,0] [1]) (tens [1,0] (ax [2] [0,1,0]) (ax [1,0,0] [1,1,0])))]),
  ([disj (conj p p) (conj n n),n],[
    par [0] (tens [0,0] (con [0,0,0] (tens [1,0] (ax [2,0,0,0] [0,1,0]) (ax [3,0,0,0] [1,1,0])))
        (ax [1,0,0] [1])),
    par [0] (tens [0,0] (ax [0,0,0] [1]) (con [1,0,0] (tens [1,0] (ax [2,1,0,0] [0,1,0])
        (ax [3,1,0,0] [1,1,0]))))]),
  ([disj (conj p p) (conj n n),p],[
    par [0] (tens [1,0] (con [0,1,0] (tens [0,0] (ax [0,0,0] [2,0,1,0]) (ax [1,0,0] [3,0,1,0])))
        (ax [1] [1,1,0])),
    par [0] (tens [1,0] (ax [1] [0,1,0]) (con [1,1,0] (tens [0,0] (ax [0,0,0] [2,1,1,0])
        (ax [1,0,0] [3,1,1,0]))))]),
  ([disj (conj p p) (conj n p),disj n n],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [1,1]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [0,1]))
        (ax [1,0,0] [1,1]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [1,1,0] [0,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [1,1,0] [1,1]))))]),
  ([disj (conj p p) (conj n p),n,n],[
    par [0] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [1])) (ax [1,0,0] [2])),
    par [0] (tens [0,0] (ax [0,0,0] [1]) (tens [1,0] (ax [1,0,0] [0,1,0]) (ax [1,1,0] [2])))]),
  ([disj (conj p p) (conj n p),n],[
    par [0] (con [1] (tens [0,0] (tens [1,0] (ax [0,0,0] [0,1,0]) (ax [1,1,0] [2,1]))
        (ax [1,0,0] [3,1]))),
    par [0] (tens [1,0] (con [0,1,0] (tens [0,0] (ax [0,0,0] [2,0,1,0]) (ax [1,0,0] [3,0,1,0])))
        (ax [1,1,0] [1])),
    par [0] (con [1] (tens [0,0] (ax [0,0,0] [2,1]) (tens [1,0] (ax [1,0,0] [0,1,0])
        (ax [1,1,0] [3,1]))))]),
  ([disj (conj p p) (conj p n),disj n n],[
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [1,1]) (ax [0,0,0] [1,1,0]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [0,1]) (ax [0,0,0] [1,1,0]))
        (ax [1,0,0] [1,1]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,0] (ax [0,1,0] [1,1])
        (ax [1,0,0] [1,1,0])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,1]) (tens [1,0] (ax [0,1,0] [0,1])
        (ax [1,0,0] [1,1,0]))))]),
  ([disj (conj p p) (conj p n),n,n],[
    par [0] (tens [0,0] (tens [1,0] (ax [0,1,0] [1]) (ax [0,0,0] [1,1,0])) (ax [1,0,0] [2])),
    par [0] (tens [0,0] (ax [0,0,0] [1]) (tens [1,0] (ax [0,1,0] [2]) (ax [1,0,0] [1,1,0])))]),
  ([disj (conj p p) (conj p n),n],[
    par [0] (con [1] (tens [0,0] (tens [1,0] (ax [0,1,0] [2,1]) (ax [0,0,0] [1,1,0]))
        (ax [1,0,0] [3,1]))),
    par [0] (con [1] (tens [0,0] (ax [0,0,0] [2,1]) (tens [1,0] (ax [0,1,0] [3,1])
        (ax [1,0,0] [1,1,0])))),
    par [0] (tens [1,0] (ax [0,1,0] [1]) (con [1,1,0] (tens [0,0] (ax [0,0,0] [2,1,1,0])
        (ax [1,0,0] [3,1,1,0]))))]),
  ([disj (conj p p) n,disj n (conj n p)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,1,1] [0,1]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,1,1] [1,0]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [1,1] (ax [1,0,0] [0,1,1])
        (ax [1,1,1] [0,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,1] (ax [1,0,0] [0,1,1])
        (ax [1,1,1] [1,0]))))]),
  ([disj (conj p p) n,disj n (conj p n)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [0,0,0] [1,1,1]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1,1] [1,0]) (ax [0,0,0] [1,1,1]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [1,1] (ax [0,1,1] [0,1])
        (ax [1,0,0] [1,1,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,1] (ax [0,1,1] [1,0])
        (ax [1,0,0] [1,1,1]))))]),
  ([disj (conj p p) n,disj p (conj n n)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [0,0,0] [1,1,1]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [0,1] [1,1,1]))
        (ax [1,0,0] [1,0]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [1,1] (ax [1,0,0] [0,1,1])
        (ax [0,1] [1,1,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [1,0]) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,0,0] [1,1,1]))))]),
  ([disj (conj p p) p,disj n (conj n n)],[
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [1,0] [0,1,1]) (ax [0,0,0] [1,1,1]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (tens [1,1] (ax [0,0,0] [0,1,1]) (ax [1,0] [1,1,1]))
        (ax [1,0,0] [0,1]))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,1] (ax [1,0,0] [0,1,1])
        (ax [1,0] [1,1,1])))),
    par [0] (par [1] (tens [0,0] (ax [0,0,0] [0,1]) (tens [1,1] (ax [1,0] [0,1,1])
        (ax [1,0,0] [1,1,1]))))]),
  ([disj (disj n p) (conj n p)],[
    par [0] (par [0,0] (con [1,0] (tens [2,1,0] (ax [1,0,0] [0,2,1,0]) (tens [3,1,0]
        (ax [1,2,1,0] [0,3,1,0]) (ax [1,3,1,0] [0,0,0])))))]),
  ([disj (disj n p) (conj p n)],[
    par [0] (par [0,0] (con [1,0] (tens [2,1,0] (ax [0,2,1,0] [0,0,0]) (tens [3,1,0]
        (ax [0,3,1,0] [1,2,1,0]) (ax [1,0,0] [1,3,1,0])))))]),
  ([disj (disj p n) (conj n p)],[
    par [0] (par [0,0] (con [1,0] (tens [2,1,0] (ax [0,0,0] [0,2,1,0]) (tens [3,1,0]
        (ax [1,2,1,0] [0,3,1,0]) (ax [1,3,1,0] [1,0,0])))))]),
  ([disj (disj p n) (conj p n)],[
    par [0] (par [0,0] (con [1,0] (tens [2,1,0] (ax [0,2,1,0] [1,0,0]) (tens [3,1,0]
        (ax [0,3,1,0] [1,2,1,0]) (ax [0,0,0] [1,3,1,0])))))]),
  ([disj n (conj n n),disj p (conj p p)],[
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [1,1,1] [0,0])))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [1,1,1] [0,0]))
        (ax [0,1] [1,1,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,1,0]))
        (ax [0,1] [1,1,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,1,1] [0,0])
        (ax [1,1,1] [1,1,0]))))]),
  ([disj n (conj n p),disj n (conj p p)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [1,1,1] [0,1]))
        (ax [1,1,0] [0,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [1,1,1] [0,0]))
        (ax [1,1,0] [0,1]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1]) (ax [1,1,1] [0,1,0]))
        (ax [1,1,0] [0,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [1,1,1] [0,1,0]))
        (ax [1,1,0] [0,1])))]),
  ([disj n (conj n p),disj p (conj n p)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,1,0]))
        (ax [1,1,0] [0,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [1,1,0] [0,1,1])
        (ax [1,1,1] [0,0]))))]),
  ([disj n (conj n p),disj p (conj p n)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [0,1] [1,1,1]))
        (ax [1,1,0] [0,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,1,1] [0,0])
        (ax [1,1,0] [1,1,1]))))]),
  ([disj n (conj n p),p],[
    par [0] (con [1,0] (tens [2,1,0] (ax [1] [0,2,1,0]) (tens [3,1,0] (ax [1,2,1,0] [0,3,1,0])
        (ax [1,3,1,0] [0,0]))))]),
  ([disj n (conj p n),disj n (conj p p)],[
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [1,1,1] [0,1])))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,1]) (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [1,1,1] [0,0])))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1,1] [0,1])
        (ax [1,1,1] [1,1,0])))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,1]) (tens [1,1] (ax [0,1,1] [0,0])
        (ax [1,1,1] [1,1,0]))))]),
  ([disj n (conj p n),disj p (conj n p)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,0] [0,1,1]) (ax [1,1,1] [0,0]))
        (ax [0,1] [1,1,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,1,1] [1,1,0]))))]),
  ([disj n (conj p n),disj p (conj p n)],[
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [0,1] [1,1,1])))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,0]) (ax [0,1,0] [1,1,1]))
        (ax [0,1] [1,1,0])))]),
  ([disj n (conj p n),p],[
    par [0] (con [1,0] (tens [2,1,0] (ax [0,2,1,0] [0,0]) (tens [3,1,0] (ax [0,3,1,0] [1,2,1,0])
        (ax [1] [1,3,1,0]))))]),
  ([disj n (conj p p),disj p (conj n n)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [0,1,0] [1,1,1]))
        (ax [1,1,0] [0,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,0] [0,1,1]) (ax [0,1] [1,1,1]))
        (ax [1,1,0] [0,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [1,1,0] [0,1,1])
        (ax [0,1] [1,1,1])))),
    par [0] (par [1] (tens [1,0] (ax [0,1,0] [0,0]) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,1,0] [1,1,1]))))]),
  ([disj p (conj n n),disj p (conj n p)],[
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1] [0,1,1]) (ax [1,1,1] [0,1,0]))
        (ax [0,0] [1,1,0]))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,0] [0,1,1]) (ax [1,1,1] [0,1,0]))
        (ax [0,1] [1,1,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,0] [0,1,0]) (tens [1,1] (ax [0,1] [0,1,1])
        (ax [1,1,1] [1,1,0])))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,0] [0,1,1])
        (ax [1,1,1] [1,1,0]))))]),
  ([disj p (conj n n),disj p (conj p n)],[
    par [0] (par [1] (tens [1,0] (ax [0,0] [0,1,0]) (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [0,1] [1,1,1])))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [0,1] [1,1,1]))
        (ax [0,0] [1,1,0]))),
    par [0] (par [1] (tens [1,0] (ax [0,1] [0,1,0]) (tens [1,1] (ax [0,1,1] [1,1,0])
        (ax [0,0] [1,1,1])))),
    par [0] (par [1] (tens [1,0] (tens [1,1] (ax [0,1,1] [0,1,0]) (ax [0,0] [1,1,1]))
        (ax [0,1] [1,1,0])))]),
  ([disj p (conj n p),n],[
    par [0] (con [1,0] (tens [2,1,0] (ax [0,0] [0,2,1,0]) (tens [3,1,0] (ax [1,2,1,0] [0,3,1,0])
        (ax [1,3,1,0] [1]))))]),
  ([disj p (conj p n),n],[
    par [0] (con [1,0] (tens [2,1,0] (ax [0,2,1,0] [1]) (tens [3,1,0] (ax [0,3,1,0] [1,2,1,0])
        (ax [0,0] [1,3,1,0]))))])]

/-- The proofs with 3 links. -/
def rows3 : Rows := rows3a ++ (rows3b ++ (rows3c ++ (rows3d ++ (rows3e ++ (rows3f ++ (rows3g ++ (rows3h ++ (rows3i ++ (rows3j ++ (rows3k ++ (rows3l)))))))))))

end PWS.LKStar.Hughes.Small
