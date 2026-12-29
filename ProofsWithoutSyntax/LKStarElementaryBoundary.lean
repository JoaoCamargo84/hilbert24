import ProofsWithoutSyntax.LKStarElementaryRules
import ProofsWithoutSyntax.LKStarTreeExact

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)

/-! # The outer tree and its active edge

Atomic coordinates consist of retained wires and one disjoint bank of
new wires for each selected hit. An unresolved copy link reserves its
bank but has no vertices there yet. Compound ports are ordered chart
sockets. During a phase only the inside of one box is rewritten. -/

structure Batch where
  L : Atomic.Port
  R : Atomic.Port
  Ω : ASeq
  frame : Atomic.Frame L R Ω
  allowed : Atomic.Allowed L R

namespace Batch

variable (b : Batch)

/-- The active signed vertices, with edges induced by projection to
the original side or to an individual copied side. -/
def installed (r : Finset b.L.Hit) : Atomic.Ends b.L b.R → Prop
  | (.inl _,_) => True
  | (.inr (i,_),_) => i ∉ r

def adj (u v : Atomic.Ends b.L b.R) := Atomic.rel b.L b.R
  (Atomic.proj b.L b.R u) (Atomic.proj b.L b.R v)

/-- Read out a finished drawing by a vertex bijection. -/
def Draws (Z : Annals b.Ω) :=
  ∃ φ : Atomic.Ends b.L b.R ≃ Z.W,
    (∀ u v, b.adj u v ↔ Z.C.Adj (φ u) (φ v)) ∧
    (∀ u v, u.1 = v.1 ↔ Z.colouring.r (φ u) (φ v)) ∧
    (∀ u, Z.h (φ u) = b.frame.tip u)

end Batch

inductive Box
  | copies (b : Batch) (r : Finset b.L.Hit)
  | chart (zs ws : List Addr) (a : Panel)

inductive Inside : Box → Box → Prop
  | copy {b : Batch} {r : Finset b.L.Hit} {i} :
      i ∈ r → Inside (.copies b r) (.copies b (r.erase i))
  | tick {zs ws a c} : Tick a c → Inside (.chart zs ws a) (.chart zs ws c)

def Represents (n : Node) {Γ : ASeq} (X : Annals Γ) :=
  ∃ Y : Annals Γ, n.Has Y ∧ X.toData.Iso Y.toData

def Nonliteral (A : Formula) := ∀ a s, A ≠ lit a s

/-- Each signed token occurs at most once and its literal agrees with
the recorded site. The input picture supplies the remaining graph laws. -/
def Indexed (l : Rows) : Prop :=
  (ends l).Nodup ∧ ∃ name, ∀ v ∈ live l, Labelled name v

/-- Choose one orientation and actual signed coordinates. The stored
graphs may be presented with any vertex identifiers. -/
inductive PortsAt (i j : Addr) : Formula → Node → Node → ASeq → Batch → Prop
  | left {Γ Δ Ω a s l r} {X : Annals Γ} {Y : Annals Δ}
      (f : Frame Γ Δ Ω i j (lit a s)) (h : Represents l X) (k : Represents r Y)
      (ok : Atomic.Allowed (Atomic.Port.of X f.first)
        (Atomic.Port.of Y (a:=a) (s:=!s) f.second)) :
      PortsAt i j (lit a s) l r Ω ⟨_,_,_,f.atom X Y,ok⟩
  | right {Γ Δ Ω a s l r} {X : Annals Γ} {Y : Annals Δ}
      (f : Frame Γ Δ Ω i j (lit a s)) (h : Represents l X) (k : Represents r Y)
      (ok : Atomic.Allowed (Atomic.Port.of Y (a:=a) (s:=!s) f.second)
        (Atomic.Port.of X f.first)) :
      PortsAt i j (lit a s) l r Ω ⟨_,_,_,(f.atom X Y).swap,ok⟩

inductive Open (i j : Addr) (A : Formula) (l r : Node) (Ω : ASeq) : Box → Prop
  | literal {b} : PortsAt i j A l r Ω b → Open i j A l r Ω (.copies b Finset.univ)
  | compound {zs ws x y p q} : Nonliteral A → Frame l.Γ r.Γ Ω i j A →
      Enumerates l.Γ (i::zs) → Enumerates r.Γ (j::ws) →
      View l.X (i::zs) (x::p) → Indexed (x::p) →
      View r.X (j::ws) (y::q) → Indexed (y::q) →
      Open i j A l r Ω (.chart zs ws (.cut (rank x.ty) x p y q))

inductive Wired (i j : Addr) (A : Formula) (l r : Node) (Ω : ASeq) : Box → Prop
  | literal {b u} : PortsAt i j A l r Ω b → Wired i j A l r Ω (.copies b u)
  | compound {zs ws a L M} : Nonliteral A → Enumerates Ω (zs ++ ws) →
      zs.map Ω = L.map some → ws.map Ω = M.map some → Typed a L M →
      Wired i j A l r Ω (.chart zs ws a)

inductive Readout : Box → Node → Prop
  | literal {b : Batch} {Z : Annals b.Ω} {n} :
      n.Has Z → b.Draws Z → Readout (.copies b ∅) n
  | compound {zs ws p q} {n : Node} :
      View n.X (zs ++ ws) (p ++ q) → Readout (.chart zs ws (.val p q)) n

variable {V E : Type} [Fintype V] {D : Diagram V E}

inductive Config (D : Diagram V E) [Fintype V] where
  | stable (s : State D)
  | active (s : State D) (e : E) (b : Box)

abbrev embed (s : State D) : Config D := .stable s

def Config.shell : Config D → State D
  | .stable s | .active s .. => s

def WF : Config D → Prop
  | .stable _ => True
  | .active s e b => e ∈ s.todo ∧
      Wired (D.port e false) (D.port e true) (D.A e)
        (s.side e false) (s.side e true) (D.merged s.todo e) b

def CutFree : Config D → Prop
  | .stable s => s.todo = ∅
  | .active .. => False

inductive Iso : Config D → Config D → Prop
  | stable {s t} : Same s t → Iso (.stable s) (.stable t)
  | active {s t e b} : Same s t → Iso (.active s e b) (.active t e b)

/-- Outside the two incident components the very same nodes remain.
The new sequent on their union is enforced by State.owns. -/
structure Replace (s : State D) (e : E) (t : State D) : Prop where
  names : t.todo = s.todo.erase e
  off : ∀ v, ¬ Touch D.d s.todo e v → t.node v = s.node v

inductive Move : Config D → Config D → Prop
  | start {s : State D} {e b} : e ∈ s.todo →
      Open (D.port e false) (D.port e true) (D.A e) (s.side e false)
        (s.side e true) (D.merged s.todo e) b → Move (.stable s) (.active s e b)
  | work {s e b c} : Inside b c → Move (.active s e b) (.active s e c)
  | finish {s t : State D} {e b} : Replace s e t →
      Readout b (t.side e false) → Move (.active s e b) (.stable t)

abbrev Path := Relation.ReflTransGen (Move (D:=D))
abbrev Plus := Relation.TransGen (Move (D:=D))

/-- No intermediate stable point. In particular an empty path is
never a phase. -/
def Phase (s : State D) (e : E) (t : State D) :=
  ∃ b c, Move (embed s) (.active s e b) ∧ Relation.ReflTransGen Inside b c ∧
    Move (.active s e c) (embed t)

end PWS.LKStar.Elementary
