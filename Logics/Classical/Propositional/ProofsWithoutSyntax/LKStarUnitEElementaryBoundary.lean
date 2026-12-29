import ProofsWithoutSyntax.LKStarUnitEElementaryRules
import ProofsWithoutSyntax.LKStarUnitETreeForest
import ProofsWithoutSyntax.LKStarUnitETreeWeak

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.CutTree (Node State Diagram Same)
open PWS.LKStar.CutTree (Touch)
open PWS.LKStar.Units.Image (Site Annals Drop Drops Plain)

/-! # The outer tree and its active edge

Atomic coordinates consist of retained wires and one disjoint bank of
new wires for each selected hit. An unresolved copy link reserves its
bank but has no vertices there yet. Compound ports are ordered chart
sockets. A cut on a constant is opened as a chart too, where only the
erasures apply. During a phase only the inside of one box is rewritten.

After its last internal step the box is read out as one graph. The full
calculus installs this graph. The weak calculus first removes twins, one
vertex at a time, and installs a graph without twins. This is the only
difference between the two calculi. -/

structure Batch where
  L : Atomic.Port
  R : Atomic.Port
  Ω : ASeq
  frame : Atomic.Frame L R Ω
  allowed : Atomic.Allowed L R

namespace Batch

variable (b : Batch)

/-- The active vertices, with edges induced by projection to the original
side or to an individual copied side. The missing end of a singleton is
not a vertex in any bank. -/
def installed (r : Finset b.L.Hit) (u : Atomic.Verts b.L b.R) : Prop :=
  match u.val.1 with
  | .inl _ => True
  | .inr (i,_) => i ∉ r

def adj (u v : Atomic.Verts b.L b.R) := (Atomic.graphOf b.L b.R).Adj u.val v.val

/-- Read out a finished drawing by a vertex bijection. -/
def Draws (Z : Annals b.Ω) :=
  ∃ φ : Atomic.Verts b.L b.R ≃ Z.W,
    (∀ u v, b.adj u v ↔ Z.C.Adj (φ u) (φ v)) ∧
    (∀ u v, u.val.1 = v.val.1 ↔ Z.colouring.r (φ u) (φ v)) ∧
    (∀ u, Z.h (φ u) = b.frame.tip u)

end Batch

inductive Box
  | copies (b : Batch) (r : Finset b.L.Hit)
  | chart (zs ws : List Addr) (a : Panel)
  | graph {Ω : ASeq} (U : Annals Ω)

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
  | graph (U : Annals Ω) : Wired i j A l r Ω (.graph U)

inductive Readout : Box → ∀ {Ω : ASeq}, Annals Ω → Prop
  | literal {b : Batch} {Z : Annals b.Ω} : b.Draws Z → Readout (.copies b ∅) Z
  | compound {zs ws p q} {Ω : ASeq} {Z : Annals Ω} :
      View Z (zs ++ ws) (p ++ q) → Readout (.chart zs ws (.val p q)) Z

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

/-- The steps of the full calculus (w false) and the weak one (w true). -/
inductive Move (w : Bool) : Config D → Config D → Prop
  | start {s : State D} {e b} : e ∈ s.todo →
      Open (D.port e false) (D.port e true) (D.A e) (s.side e false)
        (s.side e true) (D.merged s.todo e) b → Move w (.stable s) (.active s e b)
  | work {s e b c} : Inside b c → Move w (.active s e b) (.active s e c)
  | read {s : State D} {e b} {U : Annals (D.merged s.todo e)} :
      Readout b U → Move w (.active s e b) (.active s e (.graph U))
  | drop {s : State D} {e} {U Z : Annals (D.merged s.todo e)} : w = true → Drop U Z →
      Move w (.active s e (.graph U)) (.active s e (.graph Z))
  | finish {s t : State D} {e} {U : Annals (D.merged s.todo e)} : (w = true → Plain U) →
      Replace s e t → (t.side e false).Has U → Move w (.active s e (.graph U)) (.stable t)

variable {w : Bool}

abbrev Path (w : Bool) := Relation.ReflTransGen (Move w (D:=D))
abbrev Plus (w : Bool) := Relation.TransGen (Move w (D:=D))

/-- One internal step of a phase. -/
def Work (w : Bool) (s : State D) (e : E) (b c : Box) : Prop :=
  Move w (.active s e b) (.active s e c)

/-- No intermediate stable point. In particular an empty path is
never a phase. -/
def Phase (w : Bool) (s : State D) (e : E) (t : State D) :=
  ∃ b c, Move w (embed s) (.active s e b) ∧ Relation.ReflTransGen (Work w s e) b c ∧
    Move w (.active s e c) (embed t)

end PWS.LKStar.Units.Structural.Elementary
