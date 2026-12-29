import ProofsWithoutSyntax.LKStarTreeFibre

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Example

open Image PWS.LKStar.Formula Graph
open Perm (Addr ASeq)
open Weak (Site)

/-! # The two named cuts e and f

Use p = 0, a = 1, b = 2. All three vertices reuse [0], [1], [2].
The proof vertices are (pair index, polarity). The graph is edgeless.
-/

abbrev Place := Option Bool
abbrev L : Place := none
abbrev M : Place := some false
abbrev R : Place := some true
abbrev e := false
abbrev f := true

def ends : Bool → Bool → Place
  | false, false => L
  | false, true => M
  | true, false => M
  | true, true => R

def address : Bool → Bool → Addr
  | true, false => [1]
  | _, _ => [0]

theorem path_tree : IsTree ends := by
  have toM : ∀ v, Walk ends (fun _ => True) v M := by
    rintro (_|(_|_))
    · exact .edge e trivial
    · exact .refl _
    · exact (Walk.edge f trivial).symm
  refine ⟨⟨M⟩,fun u v => (toM u).trans (toM v).symm,?_⟩
  rintro (_|_) p
  · have h := p.invariant (· = L) (by rintro (_|_) n <;> simp_all [ends,L,M,R])
    exact (show M ≠ L by decide) (h.mp rfl)
  · have h := p.invariant (· = R) (by rintro (_|_) n <;> simp_all [ends,L,M,R])
    exact (show M ≠ R by decide) (h.mpr rfl)

def extra (t : Bool) : ℕ := if t then 2 else 1

def ctx : Place → ASeq
  | none => fun x => if x = [0] then some (lit 0 false) else
      if x = [1] ∨ x = [2] then some (lit 0 true) else none
  | some t => fun x =>
      if x = [0] then some (lit 0 true) else if x = [1] then some (lit 0 false)
      else if x = [2] then some (lit (extra t) false)
      else if x = [3] then some (lit (extra t) true) else none

lemma roots (v : Place) (x : Addr) (m : ctx v x ≠ none) :
    x ∈ ([[0],[1],[2],[3]] : List Addr) := by
  by_contra n
  simp at n
  cases v <;> simp [ctx,n] at m

theorem local_target (v : Place) : Compound.Target (ctx v) := by
  have len (x : Addr) (m : ctx v x ≠ none) : x.length = 1 := by
    have k := roots v x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl <;> rfl
  exact ⟨fun _ _ a b h => h.eq_of_length ((len _ a).trans (len _ b).symm),
    (List.finite_toSet _).subset fun x m => roots v x m⟩

def diagram : Diagram Place Bool where
  d := ends
  tree := path_tree
  Γ := ctx
  target := local_target
  addr := address
  A _ := lit 0 false
  first := by rintro (_|_) <;> rfl
  second := by rintro (_|_) <;> rfl
  distinct := by decide

def name : Place → Bool → ℕ
  | none, _ => 0
  | some t, i => if i then extra t else 0

def slot : Place → Bool → Bool → Addr
  | none, i, s => if s then (if i then [2] else [1]) else [0]
  | some _, i, s => if i then (if s then [3] else [2]) else (if s then [0] else [1])

theorem slot_spec (v : Place) (i s : Bool) : ctx v (slot v i s) = some (lit (name v i) s) := by
  cases v <;> cases i <;> cases s <;> rfl

def site (v : Place) (w : Token Bool) : Site (ctx v) :=
  ⟨slot v w.1 w.2,lit (name v w.1) w.2,slot_spec v w.1 w.2,by cases w.2 <;> exact ()⟩

lemma isolated (v : Place) (u : Token Bool) (y : Site (ctx v)) :
    ¬ (Weak.target _).Adj (site v u) y := by
  intro m
  unfold site at m
  cases m with
  | here _ h => exact h.ne (Atomic.Port.lit_eq _ _ _ _)

def proof (v : Place) : Annals (ctx v) where
  W := Token Bool
  C := ⊥
  colouring := wireColour Bool
  h := site v
  isCograph := ⟨⟨(false,false)⟩,fun _ _ _ _ _ h => h.1⟩
  isColouring := fun _ _ _ h => h
  isNice := by
    constructor
    · intro x
      rw [wire_class,Set.ncard_pair (by simp)]
    · rintro _ _ ⟨⟨x,m⟩,k⟩
      obtain ⟨_,⟨_,h⟩,_⟩ := k x m
      exact h
  isSkewFibration := ⟨fun _ _ h => False.elim h,fun u y m => (isolated v u y m).elim⟩
  axiomatic := fun w => .inr ⟨(w.1,false),(w.1,true),by simp,wire_class w,name v w.1,
    .inl ⟨rfl,rfl⟩⟩

theorem proof_ok (v : Place) : JoinOK (proof v) := by
  intro z A m
  cases v <;> simp only [ctx] at m <;> split_ifs at m <;> cases m <;> trivial

def input : diagram.Input := ⟨proof,proof_ok⟩

abbrev initial := start input

theorem initial_size (v : Place) : Nat.card (initial.node v).X.W = 4 := by
  change Nat.card (Bool × Bool) = 4
  simp

theorem initial_hits (v : Place) (x : Addr) :
    hits (initial.node v).X (tag v x) = Nat.card {u : Bool × Bool // slot v u.1 u.2 = x} :=
  tag_hits v (proof v) x

/-- Each positive and negative token is at its specified occurrence and
colour equality is equality of pair indices. -/
theorem input_spec (v : Place) (u w : Token Bool) :
    ¬ (proof v).C.Adj u w ∧ ((proof v).colouring.r u w ↔ u.1 = w.1) ∧
    ((proof v).h u).z = slot v u.1 u.2 ∧ ((proof v).h u).path = [] :=
  ⟨fun h => h,Iff.rfl,rfl,by cases u with | mk i b => cases b <;> rfl⟩

end PWS.LKStar.CutTree.Example
