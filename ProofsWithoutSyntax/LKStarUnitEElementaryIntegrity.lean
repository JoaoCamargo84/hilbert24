import ProofsWithoutSyntax.LKStarUnitEElementarySeparation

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
open PWS.LKStar.Units.Image (Site Annals Drop Drops Plain JoinOK UnitOK Collapse)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

/-! # Integrity of storage at arbitrary intermediate configurations -/

theorem Tick.separated {a b : Panel} {L D : Seq} (h : Tick a b)
    (k : Typed a L D) (g : Separated a) : Separated b := by
  induction h generalizing L D with
  | root h => exact h.separated k g
  | one e ih =>
    cases k with
    | one i _ => exact ⟨g.1,ih i g.2.1,fun p q j => g.2.2 p q (j.head e)⟩
  | left e ih =>
    cases k with
    | two i _ _ => exact ⟨g.1,ih i g.2.1,g.2.2.1,
        fun p q l m u => g.2.2.2 p q l m (u.head e)⟩
  | right e ih =>
    cases k with
    | two _ i _ => exact ⟨g.1,g.2.1,ih i g.2.2.1,
        fun p q l m u v => g.2.2.2 p q l m u (v.head e)⟩

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t : State D} {e : E} {X Y : Config D} {w : Bool}

def Intact (X : Config D) := WF X ∧ match X with
  | .active _ _ (.chart _ _ p) => Separated p
  | _ => True

theorem Move.intact (h : Move w X Y) (a : Intact X) : Intact Y := by
  refine ⟨h.preserve a.1,?_⟩
  cases h with
  | start m b =>
    cases b with
    | literal => trivial
    | compound _ _ n d u p v q => exact ⟨p.sound n.1 u,q.sound d.1 v⟩
  | work j =>
    cases j with
    | copy => trivial
    | tick p =>
      have k := a.1.2
      cases k with
      | compound _ _ _ _ t => exact p.separated t a.2
  | read | drop | finish => trivial

theorem intact_path (h : Path w (embed s) Y) : Intact Y := by
  induction h with
  | refl => exact ⟨trivial,trivial⟩
  | tail _ k ih => exact k.intact ih

theorem simple_cells {zs ws : List Addr} {a : Panel}
    (h : Path w (embed s) (.active t e (.chart zs ws a))) : SimpleRow a.cells :=
  Separated.simple (intact_path h).2

theorem chart_determined {zs ws : List Addr} {a : Panel} {x y : Slot}
    (h : Path w (embed s) (.active t e (.chart zs ws a))) (m : x ∈ a.cells)
    (n : y.ty = x.ty) (d : y.draw = x.draw) : x = y :=
  Chart.unique (simple_cells h x m) ⟨rfl,rfl⟩ ⟨n,d⟩

end PWS.LKStar.Units.Structural.Elementary
