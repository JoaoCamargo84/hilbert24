import ProofsWithoutSyntax.LKStarElementarySeparation

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)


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
  {s t : State D} {e : E} {X Y : Config D}

def Intact (X : Config D) := WF X ∧ match X with
  | .active _ _ (.chart _ _ p) => Separated p
  | _ => True

theorem Move.intact (h : Move X Y) (a : Intact X) : Intact Y := by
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
      have w := a.1.2
      cases w with
      | compound _ _ _ _ t => exact p.separated t a.2
  | finish => trivial

theorem intact_path (h : Path (embed s) Y) : Intact Y := by
  induction h with
  | refl => exact ⟨trivial,trivial⟩
  | tail _ k ih => exact k.intact ih

theorem simple_cells {zs ws : List Addr} {a : Panel}
    (h : Path (embed s) (.active t e (.chart zs ws a))) : SimpleRow a.cells :=
  Separated.simple (intact_path h).2

theorem chart_determined {zs ws : List Addr} {a : Panel} {x y : Slot}
    (h : Path (embed s) (.active t e (.chart zs ws a))) (m : x ∈ a.cells)
    (n : y.ty = x.ty) (d : y.draw = x.draw) : x = y :=
  Chart.unique (simple_cells h x m) ⟨rfl,rfl⟩ ⟨n,d⟩

/-- Literal partial graphs contain whole colour classes and inherit
all edges, nonedges and site records on those classes. -/
theorem Batch.partial_drawing (b : Batch) (r : Finset b.L.Hit) :
    (∀ v, b.installed r (Ports.flip v) ↔ b.installed r v) ∧
    ∀ Z, b.Draws Z → ∃ i : {v // b.installed r v} ↪ Z.W,
      (∀ u v, b.adj u.val v.val ↔ Z.C.Adj (i u) (i v)) ∧
      (∀ u v, u.val.1 = v.val.1 ↔ Z.colouring.r (i u) (i v)) ∧
      (∀ u, Z.h (i u) = b.frame.tip u.val) := by
  constructor
  · rintro ⟨u|⟨j,k⟩,s⟩ <;> rfl
  rintro Z ⟨e,h,a,b⟩
  exact ⟨⟨fun v => e v.val,fun _ _ k => Subtype.ext (e.injective k)⟩,
    fun _ _ => h _ _,fun _ _ => a _ _,fun _ => b _⟩

end PWS.LKStar.Elementary
