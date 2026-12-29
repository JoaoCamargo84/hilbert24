import ProofsWithoutSyntax.LKStarUnitEElementaryWires

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

/-! # Decorated cut graphs. A panel has two ordered banks of sockets.

Branches scope their private copies separately. A suspended structural
link records the operation at the boundary of its child, never an
answer. The natural number on a cut bounds nested principal cuts. -/

inductive Link
  | swap
  | route (w t : Marks)
  | pad (A : Formula)
  | par
  | sum
  | push (x : Slot)
  | again (f : Rows)
  | dropL (A : Formula) (l : Rows) (B : Formula)
  | dropR (A B : Formula) (m : Rows)
  | weave (L D M E : Seq)
  | wait (rev : Bool) (n : ℕ) (L D M E : Seq) (y : Slot) (m : Rows)
  | seal (rev : Bool) (L D M E : Seq)

inductive Branch
  | mix
  | tensor
  | fire (n : ℕ) (z : Slot) (f : Rows)

inductive Panel
  | val (l d : Rows)
  | cut (n : ℕ) (x : Slot) (l : Rows) (y : Slot) (m : Rows)
  | send (n : ℕ) (A : Formula) (z : Slot) (f : Rows) (w : Marks)
  | zip (p l m : Rows)
  | joint (x : Slot) (l : Rows) (y : Slot) (m : Rows)
  | loss (x : Slot) (l : Rows) (K : Set ℕ)
  | one (u : Link) (a : Panel)
  | two (b : Branch) (a c : Panel)

def joinOrder {α : Type} (rev : Bool) (l m : List α) := if rev then m ++ l else l ++ m

/-- Signatures describe the external plugs of a structural link.
An empty chart is legal at a socket. No image test is imposed. -/
inductive Pins : Link → Seq → Seq → Seq → Seq → Prop
  | swap {L D} : Pins .swap L D D L
  | route {w t D} : Pins (.route w t) (ctx (stay w)) D (ctx (stay t)) D
  | pad {A L D} : Pins (.pad A) L D (A::L) D
  | par {A B L D} : Pins .par (A::B::L) D (disj A B::L) D
  | sum {A L D} : Pins .sum (A::A::L) D (A::L) D
  | push {x L D} : Pins (.push x) L D L (x.ty::D)
  | again {f L} : Pins (.again f) L (ctx f) L (ctx f)
  | dropL {A l B M} : Pins (.dropL A l B) M [] [conj A B] (ctx l ++ M)
  | dropR {A B m L} : Pins (.dropR A B m) L [] [conj A B] (L ++ ctx m)
  | weave {L D M E A} : D = E →
      Pins (.weave L D M E) [A] (L ++ D ++ (M ++ E)) (A::(L ++ M)) D
  | wait {r n L D M E y m} : ctx m = M ++ E → D = E →
      Pins (.wait r n L D M E y m) (L ++ D) (y.ty.dual::D) (joinOrder r L M) D
  | seal {r L D M E} : D = E →
      Pins (.seal r L D M E) (M ++ E) (L ++ D ++ D) (joinOrder r L M) D

inductive Fork : Branch → Seq → Seq → Seq → Seq → Seq → Seq → Prop
  | mix {L D M} : Fork .mix L D M D (L ++ M) D
  | tensor {A B L D M} : Fork .tensor (A::L) D (B::M) D (conj A B :: (L ++ M)) D
  | fire {A B L M n z f} : z.ty = (conj A B).dual →
      Fork (.fire n z f) (A::L) (ctx f) (B::M) (ctx f) (L ++ M) (ctx f)

inductive Typed : Panel → Seq → Seq → Prop
  | val {l d} : Typed (.val l d) (ctx l) (ctx d)
  | cut {n x l y m} : y.ty = x.ty.dual → Typed (.cut n x l y m) (ctx l) (ctx m)
  | send {n A z f w} : z.ty = A.dual → Marked A w →
      Typed (.send n A z f w) (ctx (stay w)) (ctx f)
  | zip {p l m} : ctx l = ctx m → Typed (.zip p l m) (ctx p) (ctx l)
  | joint {x l y m} : Typed (.joint x l y m) [conj x.ty y.ty] (ctx l ++ ctx m)
  | loss {x l K} : Kᶜ.Finite → Typed (.loss x l K) (ctx l) []
  | one {o a L D M E} : Typed a L D → Pins o L D M E → Typed (.one o a) M E
  | two {o a b L D M E P Q} : Typed a L D → Typed b M E →
      Fork o L D M E P Q → Typed (.two o a b) P Q

end PWS.LKStar.Units.Structural.Elementary
