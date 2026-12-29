import ProofsWithoutSyntax.LKStarUnitEElementaryRuns
import ProofsWithoutSyntax.LKStarUnitETreeChain
import ProofsWithoutSyntax.LKStarUnitETreeOrder

/-! The elementary reductions attain the classes of the graph runs, so both
order separations carry over. One uses a repeated unit-free cut formula and
the other a constant which erases a pending port. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Image (Annals)
open PWS.LKStar.Units.Structural.CutTree (State Diagram)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s : State D} {l : List E} {w : Bool}

/-- The isomorphism classes of the stable results of one order. -/
def classes (w : Bool) (s : State D) (l : List E) : Set (Set (Annals D.Ω)) :=
  {S | ∃ t Z, Reach w s l t ∧ CutTree.Final t Z ∧ S = {Y | Z.toData.Iso Y.toData}}

theorem classes_eq : classes w s l = CutTree.classes (rule w) s l := by
  ext S
  constructor
  · rintro ⟨t,Z,p,k,g⟩
    exact ⟨Z,⟨t,reach_iff.mp p,k⟩,g⟩
  · rintro ⟨Z,⟨t,p,k⟩,g⟩
    exact ⟨t,Z,reach_iff.mpr p,k,g⟩

theorem rule_extends (w : Bool) : CutTree.Free.Extends (rule w) := by
  cases w
  · exact CutTree.Free.full_extends
  · exact CutTree.Free.weak_extends

theorem rule_near (w : Bool) : CutTree.Near (rule w) := by
  cases w
  · exact CutTree.full_near
  · exact CutTree.weak_near

/-- The unit-free separation, four classes against two. -/
theorem free_counts (w : Bool) :
    (classes w CutTree.Free.initial
      [PWS.LKStar.CutTree.Example.e,PWS.LKStar.CutTree.Example.f]).ncard = 4 ∧
    (classes w CutTree.Free.initial
      [PWS.LKStar.CutTree.Example.f,PWS.LKStar.CutTree.Example.e]).ncard = 2 := by
  rw [classes_eq,classes_eq]
  exact CutTree.Free.order_counts (rule_lawful w) (rule_extends w)

open PWS.LKStar.CutTree.Example (e f)
open CutTree.Chain (diagram Inputs)

/-- The separation by a constant, one class against two. -/
theorem constant_counts (w : Bool) {p : diagram.Input} (a : Inputs p) :
    (classes w (CutTree.start p) [e,f]).ncard = 1 ∧
    (classes w (CutTree.start p) [f,e]).ncard = 2 := by
  rw [classes_eq,classes_eq]
  exact CutTree.Chain.order_counts (rule_near w) a

theorem constant_subset (w : Bool) {p : diagram.Input} (a : Inputs p) :
    {Z | Attains w (CutTree.start p) [e,f] Z} ⊂ {Z | Attains w (CutTree.start p) [f,e] Z} := by
  have h := CutTree.Chain.order_subset (rule_near w) a
  exact ⟨fun _ k => attains_iff.mpr (h.1 (attains_iff.mp k)),
    fun k => h.2 fun _ g => attains_iff.mp (k (attains_iff.mpr g))⟩

end PWS.LKStar.Units.Structural.Elementary
