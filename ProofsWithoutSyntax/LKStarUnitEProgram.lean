import ProofsWithoutSyntax.LKStarUnitSyntax

/-! G7e. The cut program `scripts/unit_cut.py` as a function in Lean.

The program stores the vertices of a proof in a list. It opens disjunctions
and contracted copies, splits a tensor or a Mix, and calls itself on the
premises. The first root that can be opened is opened, and the copy of its
first stored vertex comes first. The other choices are made by a strategy.
The four strategies of the program are `standard copy reverse`.

The function computes. `scripts/check_g7e_program.py` compares it with the
program on samples, and the kernel can run it on an example. No theorem says
that `run` always gives a result of the cut. -/

namespace PWS.LKStar.Units.Structural.Program

open PWS.LKStar (Path)
open PWS.LKStar.Units (Formula)

/-! ## Stored proofs -/

/-- Names of vertices. A binary rule puts two proofs side by side, and a
literal cut makes one new copy of a vertex for every hit. -/
inductive Name
  | base (n : ℕ)
  | side (b : Bool) (u : Name)
  | old (u : Name)
  | new (h u : Name)
  deriving DecidableEq, Repr

/-- A root of the sequent and a path in its formula. -/
abbrev Place := ℕ × Path

/-- A proof as the program stores it. The order of `vs` is the order in
which the program looks at the vertices. A singleton has no mate. -/
structure Sheet where
  seq : List Formula
  vs : List Name
  site : Name → Place
  mate : Name → Option Name
  adj : Name → Name → Bool

namespace Sheet

def root (g : Sheet) (u : Name) : ℕ := (g.site u).1

/-- Some vertex lies over root z. -/
def hit (g : Sheet) (z : ℕ) : Bool := g.vs.any fun u => g.root u == z

/-- The literal vertices over root z. -/
def wires (g : Sheet) (z : ℕ) : List Name :=
  g.vs.filter fun u => g.root u == z && (g.mate u).isSome

/-- Move a place along with its root. -/
def move (d : ℕ → Place) (p : Place) : Place := ((d p.1).1,(d p.1).2 ++ p.2)

/-- New places for the roots. Two roots with the same place are contracted,
and a place without a vertex is weakened. -/
def route (g : Sheet) (s : List Formula) (d : ℕ → Place) : Sheet :=
  { g with seq := s, site := fun u => move d (g.site u) }

/-! ## Opening a root -/

/-- Where a place goes when the binary formula at root z is replaced by its
two parts at the roots z and z+1. -/
def openPlace (z : ℕ) (p : Place) : Place :=
  if p.1 = z then match p.2 with
    | [] => (z,[])
    | b :: π => (if b then z+1 else z,π)
  else (if p.1 < z then p.1 else p.1+1,p.2)

def openRoot (g : Sheet) (z : ℕ) : Sheet where
  seq := match g.seq[z]? with
    | some (.conj A B) => g.seq.take z ++ A :: B :: g.seq.drop (z+1)
    | some (.disj A B) => g.seq.take z ++ A :: B :: g.seq.drop (z+1)
    | _ => g.seq
  vs := g.vs
  site u := openPlace z (g.site u)
  mate := g.mate
  adj u v := g.adj u v && (openPlace z (g.site u)).1 == (openPlace z (g.site v)).1

/-- Two vertices over a root A belong to the same copy. In a tensor copy
they are adjacent or have a common neighbour. A literal is its own copy.
No singleton lies over a literal, and the clause for it is never used. -/
def together (g : Sheet) (A : Formula) (u v : Name) : Bool := match A with
  | .lit .. => v == u || ((g.mate u).isNone && (g.mate v).isNone)
  | _ => g.adj u v || g.vs.any fun w => g.adj u w && g.adj w v

/-- Where a place goes when a copy of root z is separated. The Boolean says
that the vertex belongs to this copy. -/
def shift (z : ℕ) (p : Place) (c : Bool) : Place :=
  (if p.1 < z || (p.1 == z && c) then p.1 else p.1+1,p.2)

/-- Give the vertices c over root z a root of their own before the others. -/
def duplicate (g : Sheet) (z : ℕ) (A : Formula) (c : Name → Bool) : Sheet :=
  { g with
    seq := g.seq.take z ++ A :: g.seq.drop z
    site := fun u => shift z (g.site u) (c u) }

/-- The vertices over root z form at most one copy, which contains u. -/
def single (g : Sheet) (z : ℕ) (A : Formula) (u : Name) : Bool :=
  g.vs.all fun v => !(g.root v == z) || g.together A u v

/-- Separate the copy of the first stored vertex over root z. -/
def separate (g : Sheet) (z : ℕ) (A : Formula) : Option (Bool × Sheet) :=
  match g.vs.find? fun u => g.root u == z with
  | none => none
  | some u => if g.single z A u then none else some (false,g.duplicate z A (g.together A u))

/-- Open root z if it is a disjunction or has several copies. The Boolean
says which case it was. The program also gives every singleton at a root ⊤
a root of its own. This has no effect, because such a root is linked with no
other, and it is left out here. -/
def openAt (g : Sheet) (z : ℕ) : Option (Bool × Sheet) := match g.seq[z]? with
  | some (.disj _ _) => some (true,g.openRoot z)
  | some (.conj A B) => g.separate z (.conj A B)
  | some (.lit a b) => g.separate z (.lit a b)
  | _ => none

/-- The first root that can be opened. -/
def opening (g : Sheet) : Option (ℕ × Bool × Sheet) :=
  (List.range g.seq.length).findSome? fun z => (g.openAt z).map fun q => (z,q)

/-! ## Premises -/

/-- The pairs of roots linked by a colour. -/
def links (g : Sheet) : List (ℕ × ℕ) :=
  g.vs.filterMap fun u => (g.mate u).map fun v => (g.root u,g.root v)

/-- The division of the roots cuts no colour. -/
def closed (g : Sheet) (a : List ℕ) : Bool :=
  g.links.all fun e => a.contains e.1 == a.contains e.2

/-- The part over the given roots, which become the roots 0, 1 and so on. -/
def part (g : Sheet) (rows : List ℕ) : Sheet where
  seq := rows.filterMap fun k => g.seq[k]?
  vs := g.vs.filter fun u => rows.contains (g.root u)
  site u := move (fun k => (rows.idxOf k,[])) (g.site u)
  mate := g.mate
  adj := g.adj

/-- Two proofs side by side. For a tensor their first roots are joined. -/
def beside (tensor : Bool) (l t : Sheet) : Sheet where
  seq := l.seq ++ t.seq
  vs := l.vs.map (.side false) ++ t.vs.map (.side true)
  site
    | .side false u => l.site u
    | .side true u => move (fun k => (l.seq.length + k,[])) (t.site u)
    | _ => (0,[])
  mate
    | .side false u => (l.mate u).map (.side false)
    | .side true u => (t.mate u).map (.side true)
    | _ => none
  adj
    | .side false u,.side false v => l.adj u v
    | .side true u,.side true v => t.adj u v
    | .side false u,.side true v => tensor && l.root u == 0 && t.root v == 0
    | .side true u,.side false v => tensor && t.root u == 0 && l.root v == 0
    | _,_ => false

/-! ## Vertices without skew lifts -/

def leaves : Formula → List Path
  | .conj A B => (leaves A).map (false :: ·) ++ (leaves B).map (true :: ·)
  | .disj A B => (leaves A).map (false :: ·) ++ (leaves B).map (true :: ·)
  | _ => [[]]

/-- Two leaves are joined if their paths part at a conjunction. -/
def joined : Formula → Path → Path → Bool
  | .conj A _,false :: π,false :: σ => joined A π σ
  | .conj _ B,true :: π,true :: σ => joined B π σ
  | .conj _ _,_ :: _,_ :: _ => true
  | .disj A _,false :: π,false :: σ => joined A π σ
  | .disj _ B,true :: π,true :: σ => joined B π σ
  | _,_,_ => false

/-- Some leaf joined with the leaf of u has no skew lift at u. -/
def lost (g : Sheet) (u : Name) : Bool := match g.seq[g.root u]? with
  | none => false
  | some A => (leaves A).any fun z => joined A (g.site u).2 z &&
      g.vs.all fun v => !g.adj u v || joined A (g.site v).2 z

/-- A vertex is removed with its partner. A singleton is removed alone. -/
def gone (g : Sheet) (u : Name) : Bool := g.lost u || match g.mate u with
  | some v => g.lost v
  | none => false

/-- Remove vertices without skew lifts until none is left. -/
def settle : ℕ → Sheet → Option Sheet
  | 0,_ => none
  | n+1,g => if g.vs.any g.gone then
      settle n { g with vs := g.vs.filter fun u => !g.gone u } else some g

/-! ## Cuts without a traversal -/

/-- The new number of root k when root i disappears. -/
def slide (i k : ℕ) : ℕ := if k < i then k else k-1

/-- A literal cut. l is kept once. For every hit h of its root i there is one
copy of r. The hits of r at j take the place of the partner of h. The
functions a and b give the new numbers of the roots. -/
def plug (s : List Formula) (l : Sheet) (i : ℕ) (a : ℕ → ℕ) (r : Sheet) (j : ℕ) (b : ℕ → ℕ) :
    Sheet where
  seq := s
  vs := (l.vs.filter fun u => !(l.root u == i) && !(match l.mate u with
      | some v => l.root v == i
      | none => false)).map .old ++ (l.wires i).flatMap fun h => r.vs.map (.new h)
  site
    | .old u => move (fun k => (a k,[])) (l.site u)
    | .new h u => if r.root u == j then match l.mate h with
          | some v => move (fun k => (a k,[])) (l.site v)
          | none => (0,[])
        else move (fun k => (b k,[])) (r.site u)
    | _ => (0,[])
  mate
    | .old u => (l.mate u).map .old
    | .new h u => (r.mate u).map (.new h)
    | _ => none
  adj
    | .old u,.old v => l.adj u v
    | .old u,.new h v => r.root v == j && match l.mate h with
        | some w => l.adj u w
        | none => false
    | .new h u,.old v => r.root u == j && match l.mate h with
        | some w => l.adj w v
        | none => false
    | .new h u,.new k v => if r.root u == j then
          r.root v == j && match l.mate h,l.mate k with
            | some w,some x => l.adj w x
            | _,_ => false
        else !(r.root v == j) && h == k && r.adj u v
    | _,_ => false

/-- With `copy` the second proof is copied, otherwise the first. The other
way round is taken if only the side to be kept once is hit. -/
def literalCut (copy : Bool) (l : Sheet) (i : ℕ) (r : Sheet) (j : ℕ) : Sheet :=
  if (if copy then !l.hit i || r.hit j else r.hit j && !l.hit i) then
    plug (l.seq.eraseIdx i ++ r.seq.eraseIdx j) l i (slide i) r j
      fun k => l.seq.length - 1 + slide j k
  else plug (l.seq.eraseIdx i ++ r.seq.eraseIdx j) r j
    (fun k => l.seq.length - 1 + slide j k) l i (slide i)

/-- Keep the side whose root is blank, and weaken the context of the other. -/
def erase (left : Bool) (l : Sheet) (i : ℕ) (r : Sheet) (j : ℕ) : Sheet :=
  if left then l.route (l.seq.eraseIdx i ++ r.seq.eraseIdx j) fun k => (slide i k,[])
  else r.route (l.seq.eraseIdx i ++ r.seq.eraseIdx j) fun k => (l.seq.length - 1 + slide j k,[])

end Sheet

/-! ## Strategies -/

open Sheet

/-- The roots listed go to the left premise and the others to the right. For
a tensor they are roots of the opened proof, where z and z+1 are its parts. -/
inductive Choice
  | tensor (z : ℕ) (left : List ℕ)
  | mix (left : List ℕ)

/-- The choices of the calculation. `copy` says which side of a literal cut
is copied, and which side is lost at two blank ports. `step` sees a premise
with its marked roots and divides it. `reverse` gives the order of the two
smaller cuts at a marked tensor. -/
structure Strategy where
  copy : Sheet → ℕ → Sheet → ℕ → Bool
  step : Sheet → List ℕ → Option Choice
  reverse : Sheet → List ℕ → Sheet → ℕ → ℕ → Bool

/-- A cut of two proofs, or the traversal of a proof with marked roots. -/
inductive Job
  | cut (l : Sheet) (i : ℕ) (r : Sheet) (j : ℕ)
  | sweep (p : Sheet) (w : List ℕ) (r : Sheet) (j : ℕ)

def cutStep (σ : Strategy) (go : Job → Option Sheet) (l : Sheet) (i : ℕ) (r : Sheet) (j : ℕ) :
    Option Sheet := match l.seq[i]? with
  | none => none
  | some (.lit ..) => some (literalCut (σ.copy l i r j) l i r j)
  | some A => if !l.hit i || !r.hit j then
        some (erase (!l.hit i && (σ.copy l i r j || r.hit j)) l i r j)
      else match A with
        | .disj .. => (go (.cut r j l i)).map fun g =>
            g.route (l.seq.eraseIdx i ++ r.seq.eraseIdx j) fun k =>
              ((l.seq.length - 1 + k) % (l.seq.eraseIdx i ++ r.seq.eraseIdx j).length,[])
        | .conj .. => go (.sweep l [i] r j)
        | _ => none

/-- The roots without a mark, in order. -/
def unmarked (n : ℕ) (w : List ℕ) : List ℕ := (List.range n).filter fun k => !w.contains k

/-- The conclusion of a traversal has the unmarked roots, and then the
context of the receiving proof. -/
def goal (s : List Formula) (w : List ℕ) (r : Sheet) (j : ℕ) : List Formula :=
  (unmarked s.length w).filterMap (fun k => s[k]?) ++ r.seq.eraseIdx j

/-- The place of root k of a premise with the unmarked roots U. K are the
unmarked roots of the conclusion. -/
def place (K U : List ℕ) (k : ℕ) : Place := match U[k]? with
  | some t => (K.idxOf t,[])
  | none => (K.length + (k - U.length),[])

/-- The root from which root k comes, after root z was doubled. -/
def before (z k : ℕ) : ℕ := if k ≤ z then k else k-1

/-- The positions of the marked roots in a list of roots. -/
def marksIn (w rows : List ℕ) : List ℕ :=
  (List.range rows.length).filter fun k => match rows[k]? with
    | some t => w.contains t
    | none => false

/-- The two smaller cuts at a marked tensor. The operand l comes first. -/
def fire (go : Job → Option Sheet) (s : List Formula) (K : List ℕ) (r : Sheet) (j i : ℕ)
    (l : Sheet) (U : List ℕ) (t : Sheet) (V : List ℕ) : Option Sheet :=
  (go (.cut l 0 (r.openRoot j) i)).bind fun mid =>
    (go (.cut t 0 mid (l.seq.length - 1 + j))).map fun g =>
      g.route s fun k => if k < t.seq.length - 1 then place K V k
        else if k < t.seq.length - 1 + (l.seq.length - 1) then place K U (k - (t.seq.length - 1))
        else (K.length + (k - (t.seq.length - 1) - (l.seq.length - 1)),[])

/-- Split the tensor at root z. A and B are the other roots of the opened
proof on the two sides. -/
def splitStep (σ : Strategy) (n : ℕ) (go : Job → Option Sheet) (p : Sheet) (w : List ℕ)
    (r : Sheet) (j z : ℕ) (A B : List ℕ) : Option Sheet :=
  let K := unmarked p.seq.length w
  let s := goal p.seq w r j
  let U := (A.map (before z)).filter fun k => !w.contains k
  let V := (B.map (before z)).filter fun k => !w.contains k
  (go (.sweep ((p.openRoot z).part (z :: A)) ((marksIn w (A.map (before z))).map (·+1)) r j)).bind
    fun l => (go (.sweep ((p.openRoot z).part ((z+1) :: B))
        ((marksIn w (B.map (before z))).map (·+1)) r j)).bind fun t =>
      if w.contains z then
        if σ.reverse p w r j z then fire go s K r j (j+1) t V l U else fire go s K r j j l U t V
      else settle n ((beside true l t).route s fun k =>
        if k = 0 then (K.idxOf z,[false])
        else if k < l.seq.length then place K U (k-1)
        else if k = l.seq.length then (K.idxOf z,[true])
        else place K V (k - l.seq.length - 1))

/-- The tensor z can be split with these roots on the left. -/
def splits (p : Sheet) (z : ℕ) (a : List ℕ) : Bool := (match p.seq[z]? with
    | some (.conj ..) => true
    | _ => false) && p.hit z && a.contains z && !a.contains (z+1) && (p.openRoot z).closed a

def sweepStep (σ : Strategy) (n : ℕ) (go : Job → Option Sheet) (p : Sheet) (w : List ℕ)
    (r : Sheet) (j : ℕ) : Option Sheet :=
  if w.isEmpty then some (p.route (p.seq ++ r.seq.eraseIdx j) fun k => (k,[]))
  else match p.opening with
  | some (z,or,q) =>
    (go (.sweep q ((List.range q.seq.length).filter fun k => w.contains (before z k)) r j)).map
      fun g => g.route (goal p.seq w r j) fun k =>
        match ((List.range q.seq.length).filter fun k => !w.contains (before z k))[k]? with
        | some t => ((unmarked p.seq.length w).idxOf (before z t),
            if or && before z t == z then [t != z] else [])
        | none => ((unmarked p.seq.length w).length +
            (k - ((List.range q.seq.length).filter fun k => !w.contains (before z k)).length),[])
  | none => match σ.step p w with
    | none => none
    | some (.tensor z a) => if splits p z a then
          splitStep σ n go p w r j z
            ((List.range (p.openRoot z).seq.length).filter fun k => a.contains k && k != z)
            ((List.range (p.openRoot z).seq.length).filter fun k => !a.contains k && k != z+1)
        else none
    | some (.mix a) =>
        if p.closed a && p.vs.any (fun u => a.contains (p.root u)) &&
            p.vs.any (fun u => !a.contains (p.root u)) then
          let A := (List.range p.seq.length).filter fun k => a.contains k
          let B := (List.range p.seq.length).filter fun k => !a.contains k
          (go (.sweep (p.part A) (marksIn w A) r j)).bind fun l =>
            (go (.sweep (p.part B) (marksIn w B) r j)).map fun t =>
              (beside false l t).route (goal p.seq w r j) fun k =>
                if k < l.seq.length then
                  place (unmarked p.seq.length w) (A.filter fun k => !w.contains k) k
                else place (unmarked p.seq.length w) (B.filter fun k => !w.contains k)
                  (k - l.seq.length)
        else none

/-- Run a strategy. The number bounds the depth of the calls, and the result
is `none` if it is too small or if a choice is not possible. -/
def run (σ : Strategy) : ℕ → Job → Option Sheet
  | 0,_ => none
  | n+1,.cut l i r j => cutStep σ (run σ n) l i r j
  | n+1,.sweep p w r j => sweepStep σ n (run σ n) p w r j

/-! ## The four strategies of the program -/

/-- The roots reached from s. -/
def reach (e : List (ℕ × ℕ)) : ℕ → List ℕ → List ℕ
  | 0,s => s
  | n+1,s => reach e n (s ++ (e.filter fun p => s.contains p.1 && !s.contains p.2).map Prod.snd)

/-- Split the first tensor whose two parts are not linked. What is not linked
with its left part goes to the right. -/
def first (p : Sheet) : Option Choice :=
  (List.range p.seq.length).findSome? fun z => match p.seq[z]? with
    | some (Formula.conj ..) =>
        let a := reach (p.openRoot z).links (p.seq.length+1) [z]
        if p.hit z && !a.contains (z+1) then some (.tensor z a) else none
    | _ => none

def standard (copy reverse : Bool) : Strategy :=
  ⟨fun _ _ _ _ => copy,fun p _ => first p,fun _ _ _ _ _ => reverse⟩

/-! ## The weak result -/

/-- Two singletons over one leaf with the same neighbours. -/
def Sheet.twin (g : Sheet) (u v : Name) : Bool :=
  (g.mate u).isNone && (g.mate v).isNone && g.site u == g.site v &&
    g.vs.all fun w => g.adj u w == g.adj v w && g.adj w u == g.adj w v

/-- Keep an element of l if no earlier one and none of s is related to it. -/
def firsts (t : Name → Name → Bool) : List Name → List Name → List Name
  | _,[] => []
  | s,u :: l => if s.any fun v => t v u then firsts t s l else u :: firsts t (u :: s) l

/-- The program keeps the first stored vertex of every class of twins. -/
def Sheet.collapse (g : Sheet) : Sheet := { g with vs := firsts g.twin [] g.vs }

/-! ## Several cuts -/

/-- u is stored or has a stored twin. -/
def Sheet.known (g : Sheet) (u : Name) : Bool := g.vs.any fun v => v == u || g.twin v u

/-- Forget the edges at all other names. A cut can leave such edges behind,
and they belong to no vertex of the result. The Python program never stores
them. A name with a stored twin keeps its edges, because it can be a
duplicate that was removed. -/
def Sheet.tidy (g : Sheet) : Sheet :=
  { g with adj := fun u v => g.known u && g.known v && g.adj u v }

/-- A result as the next cut reads it. If d holds, then its later duplicates
are removed. -/
def Sheet.next (d : Bool) (g : Sheet) : Sheet := if d then g.tidy.collapse else g.tidy

/-- An order of the cuts in a finite tree, with a strategy for every cut. The
last cut joins root i of the result of a with root j of the result of b. The
Boolean says whether later duplicates are removed at this point. -/
inductive Plan
  | proof (d : Bool) (x : Sheet)
  | cut (d : Bool) (σ : Strategy) (a : Plan) (i : ℕ) (b : Plan) (j : ℕ)

/-- Make all cuts. The number bounds the depth of every single run. -/
def Plan.run (n : ℕ) : Plan → Option Sheet
  | .proof d x => some (x.next d)
  | .cut d σ a i b j => (a.run n).bind fun x => (b.run n).bind fun y =>
      (Program.run σ n (.cut x i y j)).map (Sheet.next d)

/-- The same cuts and strategies, but all duplicates stay. -/
def Plan.plain : Plan → Plan
  | .proof _ x => .proof false x
  | .cut _ σ a i b j => .cut false σ a.plain i b.plain j

end PWS.LKStar.Units.Structural.Program
