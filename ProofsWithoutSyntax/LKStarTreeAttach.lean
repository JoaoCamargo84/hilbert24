import ProofsWithoutSyntax.LKStarTreeCalculate
import ProofsWithoutSyntax.LKStarTreeExample
import ProofsWithoutSyntax.LKStarCompoundLinked

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Attached

open PWS.LKStar.Formula Image Graph
open Perm (Addr ASeq)
open Compound (Rows Cell Sound)
open Compound.Examples
open Example (Place L M R e f)

/-! # A pending atomic cut on a compound calculation

Use false for A (attach at the negative q in L) and true for C (attach
at the positive q in M). The third node R consists of two axioms. -/

def extra (c : Bool) : Rows :=
  if c then [qn 0,qp 0,pos 2 1,neg 2 1] else [qp 0,qn 0,pos 2 1,neg 2 1]

abbrev roots : List Addr := [[0],[1],[2],[3]]
abbrev third (c : Bool) := board roots (Compound.ctx (extra c))

lemma positions (c : Bool) : Positions roots (extra c) := by
  cases c <;> constructor <;> simp [roots,extra]

lemma independent (c : Bool) : Sound (extra c) := by
  have q : Sound [qp 0,qn 0] := Sound.ax 1 0
  have a : Sound [pos 2 1,neg 2 1] := Sound.ax 2 1
  have k := q.mix a (by
    simp [Multiset.disjoint_left,Compound.ends,Compound.live,Cell.val,bag,qp,qn,pos,neg])
  cases c
  · exact k
  · exact k.perm (.swap ..)

theorem third_check (c : Bool) : ∃ X : Annals (third c), Check X roots (extra c) := by
  obtain ⟨a,b,d⟩ := (positions c).target
  obtain ⟨X,u,v⟩ := Compound.realize a.inc b d (independent c)
  exact ⟨X,a,b,u,independent c,Compound.images a v⟩

def ends (c : Bool) : Bool → Bool → Place
  | false, false => L
  | false, true => M
  | true, false => if c then M else L
  | true, true => R

lemma tree (c : Bool) : IsTree (ends c) := by
  cases c
  · have toL : ∀ v, Walk (ends false) (fun _ => True) v L := by
      rintro (_|(_|_))
      · exact .refl _
      · exact (Walk.edge e trivial).symm
      · exact (Walk.edge f trivial).symm
    refine ⟨⟨L⟩,fun u v => (toL u).trans (toL v).symm,?_⟩
    rintro (_|_) p
    · have h := p.invariant (· = M) (by rintro (_|_) n <;> simp_all [ends,L,M,R])
      exact (show L ≠ M by decide) (h.mpr rfl)
    · have h := p.invariant (· = R) (by rintro (_|_) n <;> simp_all [ends,L,M,R])
      exact (show L ≠ R by decide) (h.mpr rfl)
  · have d : ends true = Example.ends := by funext i j; cases i <;> cases j <;> rfl
    rw [d]
    exact Example.path_tree

def addr (c : Bool) : Bool → Bool → Addr
  | false, _ => port
  | true, false => if c then [4] else [1]
  | true, true => [0]

def sequent (c : Bool) : Place → ASeq
  | none => if c then leftC else leftA
  | some false => if c then rightC else rightA
  | some true => third c

lemma targets (c : Bool) (v : Place) : Compound.Target (sequent c v) := by
  rcases v with _|(_|_)
  · cases c
    · obtain ⟨_,_,_,t,_⟩ := coverage_example
      exact t.first.target
    · obtain ⟨_,_,_,t,_⟩ := linked_example
      exact t.first.target
  · cases c
    · obtain ⟨_,_,_,t,_⟩ := coverage_example
      exact t.second.target
    · obtain ⟨_,_,_,t,_⟩ := linked_example
      exact t.second.target
  · exact (positions c).target.1

def diagram (c : Bool) : Diagram Place Bool where
  d := ends c
  tree := tree c
  Γ := sequent c
  target := targets c
  addr := addr c
  A i := if i then lit 1 (!c) else conj P Q
  first := by cases c <;> rintro (_|_) <;> rfl
  second := by cases c <;> rintro (_|_) <;> rfl
  distinct := by cases c <;> decide

def pack (c : Bool) {X : Annals (sequent c L)} {Y : Annals (sequent c M)}
    {W : Annals (third c)} (x : JoinOK X) (y : JoinOK Y) (w : JoinOK W) :
    (diagram c).Input where
  X
    | none => X
    | some false => Y
    | some true => W
  ok := by
    rintro (_|(_|_))
    · exact x
    · exact y
    · exact w

variable {c : Bool} {r : (diagram c).Input} {s t : State (diagram c)}

lemma pending (h : Step (start r) e s) : s.todo = {f} := by
  ext i
  rw [h.names]
  cases i <;> simp [start,e,f]

lemma finish (h : Step (start r) e s) (k : Step s f t) : ∃ Z, Final t Z :=
  State.final (by ext i; rw [k.names,pending h]; simp)

lemma far (h : Step (start r) e s) : s.node R = (start r).node R := by
  apply h.off
  rintro (a|a)
  · exact (show L ≠ R by decide) (linked_initial.mp a)
  · exact (show M ≠ R by decide) (linked_initial.mp a)

lemma extra_data (h : Step (start r) e s) (w : Check (r.X R) roots (extra c)) :
    (s.node R).size = 4 ∧ (s.node R).mass (tag R [0]) = 1 := by
  rw [far h]
  have a := display_start (r:=r) R w.enum w.view w.sound
  constructor
  · rw [a.size]
    cases c <;> simp [extra,Compound.ends,Compound.live,Cell.val,bag,qp,qn,pos,neg]
  · cases c
    · rw [a.mass (x:=qp 0) 0 rfl rfl]
      change (atom 1 false 0).toks.toFinset.card = 1
      simp
    · rw [a.mass (x:=qn 0) 0 rfl rfl]
      change (atom 1 true 0).toks.toFinset.card = 1
      simp

end PWS.LKStar.CutTree.Attached
