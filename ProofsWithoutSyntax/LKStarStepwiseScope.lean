import ProofsWithoutSyntax.LKStarStepwiseDesk
import ProofsWithoutSyntax.LKStarElementaryClose

/-! # The graph system with a chosen edge

Opening an edge has two parts. The first names the edge and lists the
sockets of its two components. It changes nothing in the graph. The
second opens the box of G8d. Every move of G8d is one of these moves
and every move here is one of G8d or changes control only. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Stepwise

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Compound Cell
open Perm (Addr ASeq)
open CutTree (State Diagram Node Touch Linked)
open Elementary (Panel Batch Box Config Replace Readout PortsAt Open Nonliteral Represents
  Indexed Inside Move)

variable {i j : Addr} {A : Formula} {l r : Node} {Ω : ASeq} {b : Batch} {o : Bool}

/-- The box of a literal edge with the side from which it copies. -/
inductive Sided (i j : Addr) : Bool → Formula → Node → Node → ASeq → Batch → Prop
  | left {Γ Δ Ω : ASeq} {a : ℕ} {s : Bool} {l r : Node} {X : Annals Γ} {Y : Annals Δ}
      (f : Frame Γ Δ Ω i j (lit a s)) (h : Represents l X) (k : Represents r Y)
      (ok : Atomic.Allowed (Atomic.Port.of X f.first)
        (Atomic.Port.of Y (a:=a) (s:=!s) f.second)) :
      Sided i j true (lit a s) l r Ω ⟨_,_,_,f.atom X Y,ok⟩
  | right {Γ Δ Ω : ASeq} {a : ℕ} {s : Bool} {l r : Node} {X : Annals Γ} {Y : Annals Δ}
      (f : Frame Γ Δ Ω i j (lit a s)) (h : Represents l X) (k : Represents r Y)
      (ok : Atomic.Allowed (Atomic.Port.of Y (a:=a) (s:=!s) f.second)
        (Atomic.Port.of X f.first)) :
      Sided i j false (lit a s) l r Ω ⟨_,_,_,(f.atom X Y).swap,ok⟩

lemma sided_iff : PortsAt i j A l r Ω b ↔ ∃ o, Sided i j o A l r Ω b := by
  constructor
  · intro h
    cases h with
    | left f h k ok => exact ⟨_,.left f h k ok⟩
    | right f h k ok => exact ⟨_,.right f h k ok⟩
  · rintro ⟨_,h⟩
    cases h with
    | left f h k ok => exact .left f h k ok
    | right f h k ok => exact .right f h k ok

lemma Sided.out (h : Sided i j o A l r Ω b) : b.Ω = Ω := by cases h <;> rfl

lemma Sided.literal (h : Sided i j o A l r Ω b) : ¬ Nonliteral A := by
  cases h <;> exact fun n => n _ _ rfl

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D} {e : E}

inductive Scope (D : Diagram V E)
  | rest (s : State D)
  | aim (s : State D) (e : E) (xs ys : List Addr)
  | busy (s : State D) (e : E) (b : Box)

/-- Erasure to the configurations of G8d. -/
def Scope.config : Scope D → Config D
  | .rest s | .aim s _ _ _ => .stable s
  | .busy s e b => .active s e b

/-- The sign of a move of a compound box. -/
def plain (k : Label) : Sign E := if k = .silent then .tau else .work k

lemma seen_plain (h : Nonliteral A) (k : Label) : (seen A k : Sign E) = plain k := by
  cases A with
  | lit a s => exact (h a s rfl).elim
  | _ => by_cases e : k = .silent <;> simp [seen,loud,plain,e]

/-- The moves of the graph with their names. The copy of a hit has the
name of the principal step that uses it. -/
inductive Shift : Sign E → Scope D → Scope D → Prop
  | enter {s : State D} {e : E} {xs ys : List Addr} : e ∈ s.todo →
      Enumerates (s.side e false).Γ (D.port e false::xs) →
      Enumerates (s.side e true).Γ (D.port e true::ys) →
      Shift (.enter e) (.rest s) (.aim s e xs ys)
  | literal {s : State D} {e : E} {xs ys : List Addr} {o : Bool} {b : Batch} :
      Sided (D.port e false) (D.port e true) o (D.A e) (s.side e false) (s.side e true)
        (D.merged s.todo e) b →
      Shift (.work (firstMove b o)) (.aim s e xs ys) (.busy s e (.copies b Finset.univ))
  | compound {s : State D} {e : E} {xs ys : List Addr} {a : Panel} :
      Open (D.port e false) (D.port e true) (D.A e) (s.side e false) (s.side e true)
        (D.merged s.todo e) (.chart xs ys a) →
      Shift .tau (.aim s e xs ys) (.busy s e (.chart xs ys a))
  | copy {s : State D} {e : E} {b : Batch} {r : Finset b.L.Hit} {i : b.L.Hit} : i ∈ r →
      Shift (.work .plug) (.busy s e (.copies b r)) (.busy s e (.copies b (r.erase i)))
  | beat {s : State D} {e : E} {xs ys : List Addr} {a c : Panel} {k : Label} : Beat k a c →
      Shift (plain k) (.busy s e (.chart xs ys a)) (.busy s e (.chart xs ys c))
  | leave {s t : State D} {e : E} {b : Box} : Replace s e t →
      Readout b (t.side e false) → Shift (.leave e) (.busy s e b) (.rest t)

/-- The states that can occur. An aim is at a pending edge. -/
def Scope.ready : Scope D → Prop
  | .rest _ => True
  | .aim s e _ _ | .busy s e _ => e ∈ s.todo

variable {g g' : Scope D} {k : Sign E}

lemma Shift.ready (h : Shift k g g') (o : g.ready) : g'.ready := by
  cases h with
  | enter m => exact m
  | leave => trivial
  | _ => exact o

/-- Every move is one move of G8d or only names an edge. -/
theorem Shift.erase (h : Shift k g g') (o : g.ready) :
    Move g.config g'.config ∨ (g.config = g'.config ∧ ∃ e, k = .enter e) := by
  cases h with
  | enter => exact .inr ⟨rfl,_,rfl⟩
  | literal h => exact .inl (.start o (.literal (sided_iff.mpr ⟨_,h⟩)))
  | compound h => exact .inl (.start o h)
  | copy m => exact .inl (.work (.copy m))
  | beat h => exact .inl (.work (.tick h.tick))
  | leave h k => exact .inl (.finish h k)

/-- Every internal move of G8d has a name here. -/
theorem shift_inside {b c : Box} (h : Inside b c) (s : State D) (e : E) :
    ∃ k, Shift k (.busy s e b) (.busy s e c) := by
  cases h with
  | copy m => exact ⟨_,.copy m⟩
  | tick h =>
    obtain ⟨_,h⟩ := beat_iff.mp h
    exact ⟨_,.beat h⟩

lemma port_enum (m : e ∈ s.todo) (b : Bool) :
    ∃ xs, Enumerates (s.side e b).Γ (D.port e b::xs) :=
  enumerate_first (s.side e b).target (s.port m b)

/-- An opening of G8d is an aim followed by one move. -/
theorem shift_start {b : Box} (h : Move (.stable s) (.active s e b)) :
    ∃ xs ys k, Shift (.enter e) (.rest s) (.aim s e xs ys) ∧
      Shift k (.aim s e xs ys) (.busy s e b) := by
  cases h with
  | start m h =>
    cases h with
    | literal h =>
      obtain ⟨xs,u⟩ := port_enum m false
      obtain ⟨ys,v⟩ := port_enum m true
      obtain ⟨_,h⟩ := sided_iff.mp h
      exact ⟨xs,ys,_,.enter m u v,.literal h⟩
    | compound n f u v x p y q =>
      exact ⟨_,_,_,.enter m u v,.compound (.compound n f u v x p y q)⟩

end PWS.LKStar.Stepwise
