import ProofsWithoutSyntax.LKStarG6Cost

/-!
Audit of the running time of the component test. The first part lists the axioms. The second part
runs the program on two graphs, each over two sequents. The first graph is the one of
`scripts/classical_propositional/check_g6_proposal.py`, the second is Hughes's proof with ten vertices from
`scripts/classical_propositional/check_g8i.py`. The answer is compared with the known one, and the number of steps with the
formula of `joinTest_steps`.
-/

#print axioms PWS.LKStar.Steps.Code.visited_le
#print axioms PWS.LKStar.Image.Cost.joinOK_iff
#print axioms PWS.LKStar.Image.Cost.joinTest_run
#print axioms PWS.LKStar.Image.Cost.joinTest_steps
#print axioms PWS.LKStar.Image.Cost.good_iff_cut
#print axioms PWS.LKStar.Image.Cost.joinTest_correct
#print axioms PWS.LKStar.Image.Cost.joinTest_cost
#print axioms PWS.LKStar.Image.Cost.joinTest_decides
#print axioms PWS.LKStar.Image.Cost.joinTest_listed
#print axioms PWS.LKStar.Image.Cost.exists_lists
#print axioms PWS.LKStar.Image.Cost.load_input
#print axioms PWS.LKStar.Image.Cost.joinTest_numbers

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Steps PWS.LKStar.Image.Cost

namespace CostAudit

/-- The arrays for a list of formulas, the leaf numbers of the vertices, and the edges. -/
def arrays (Δ : List Formula) (leaf : List ℕ) (edges : List (ℕ × ℕ)) : Memory Name :=
  let l := Δ.map fun A => ([],A)
  let t := (table l 0).toArray
  let s := total l
  fun a i j => match a with
  | .occs => s
  | .verts => leaf.length
  | .kind => (t[i]?.map Entry.kind).getD 0
  | .mid => (t[i]?.map Entry.mid).getD 0
  | .fin => (t[i]?.map Entry.fin).getD 0
  | .leaf => leaf.getD i 0
  | .adj => if (i,j) ∈ edges ∨ (j,i) ∈ edges then 1 else 0
  | _ => 0

/-- The answer is `ok`, and the number of steps is the one of the formula. -/
def runs (Δ : List Formula) (leaf : List ℕ) (edges : List (ℕ × ℕ)) (ok : ℕ) : Bool :=
  let m := arrays Δ leaf edges
  let r := joinTest.run m
  let n := leaf.length
  r.1 .ok 0 0 == ok && r.2 == m .occs 0 0 * (135 * n ^ 2 + 110 * n + 17) + 8

abbrev p := lit 0 false
abbrev q := lit 1 false
abbrev r := lit 2 false
abbrev p' := lit 0 true
abbrev q' := lit 1 true
abbrev r' := lit 2 true

/-- The graph over the two bracketings of p ∧ q ∧ r. -/
def five : List (ℕ × ℕ) := [(0,2),(1,3),(0,4),(1,4),(2,4),(3,4)]

/-- Hughes's graph with ten vertices. The vertices 0 to 4 lie over the last formula. -/
def ten : List (ℕ × ℕ) := [(0,3),(1,4),(2,3),(2,4),(2,0),(2,1),(5,6)]

#guard runs [conj (conj p q) r,p',q',r'] [2,2,3,3,4,5,5,6,6,7] five 1
#guard runs [conj p (conj q r),p',q',r'] [1,1,3,3,4,5,5,6,6,7] five 0
#guard runs [conj p' p',q',conj (disj q q) (disj (conj p q) r)] [6,7,11,10,10,1,2,3,3,3] ten 0
#guard runs [conj p' p',q',conj (conj (disj q q) p) q] [7,8,10,9,9,1,2,3,3,3] ten 1

end CostAudit
