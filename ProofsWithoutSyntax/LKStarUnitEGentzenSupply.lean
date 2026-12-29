import ProofsWithoutSyntax.LKStarUnitEGentzenSchedule
import ProofsWithoutSyntax.LKStarUnitEElementaryClasses

/-! Consequences for arbitrary supplied representatives and for the two
order separations. The verified image test is used here only to show that
initial supplies exist. The class counts apply to every such choice. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

namespace Schedule

open PWS.LKStar.Units.Structural.CutTree (State Diagram)
open Elementary (rule)
variable {V E : Type} [Fintype V] {D : Diagram V E} {es : List E} {w : Bool}

variable [Fintype E] {I : D.Input} {Z : Annals D.Ω}

omit [Fintype V] [Fintype E] in
theorem supplied (I : D.Input) : Nonempty (Supply I) := by
  choose p hp using fun v => paper_exists (D.target v) (I.ok v)
  exact ⟨⟨p,hp⟩⟩

def Attains (w : Bool) (a : Supply I) (es : List E) (Z : Annals D.Ω) :=
  ∃ x log t r, Complete w a es x log t r ∧ r.cp.toData.Iso Z.toData

theorem supply_independent (a b : Supply I) : Attains w a es Z ↔ Attains w b es Z :=
  (classes a).trans (classes b).symm

theorem elementary_iff (a : Supply I) :
    Attains w a es Z ↔ Elementary.Attains w (CutTree.start I) es Z :=
  (classes a).trans Elementary.attains_iff.symm

/-- Take the actual translated final papers as representatives. -/
def outputClasses (w : Bool) (a : Supply I) (es : List E) : Set (Set (Annals D.Ω)) :=
  {S | ∃ x log t r, Complete w a es x log t r ∧ S = {Y | r.cp.toData.Iso Y.toData}}

theorem outputClasses_eq (a : Supply I) (es : List E) :
    outputClasses w a es = Elementary.classes w (CutTree.start I) es := by
  ext S
  constructor
  · rintro ⟨x,log,t,r,k,rfl⟩
    obtain ⟨u,U,h,g,i⟩ := (elementary_iff a).mp (show Attains w a es r.cp from
      ⟨x,log,t,r,k,iso_refl _⟩)
    exact ⟨u,U,h,g,Set.ext fun _ => ⟨iso_trans i,iso_trans (iso_symm i)⟩⟩
  · rintro ⟨u,U,h,g,rfl⟩
    obtain ⟨x,log,t,r,k,i⟩ := (elementary_iff a).mpr
      (show Elementary.Attains w (CutTree.start I) es U from ⟨u,U,h,g,iso_refl _⟩)
    exact ⟨x,log,t,r,k,Set.ext fun _ => ⟨iso_trans i,iso_trans (iso_symm i)⟩⟩

/-! ## The unit-free separation in the unit calculi -/

theorem free_counts (w : Bool)
    (a : Supply (CutTree.Free.input PWS.LKStar.CutTree.Example.input)) :
    (outputClasses w a [PWS.LKStar.CutTree.Example.e,PWS.LKStar.CutTree.Example.f]).ncard = 4 ∧
    (outputClasses w a [PWS.LKStar.CutTree.Example.f,PWS.LKStar.CutTree.Example.e]).ncard = 2 := by
  rw [outputClasses_eq,outputClasses_eq]
  exact Elementary.free_counts w

/-! ## The separation by a constant -/

open PWS.LKStar.CutTree.Example (e f)
open PWS.LKStar.Units.Structural.CutTree.Chain (diagram Inputs)

/-- Eliminating the constant first loses one of two cut-free results. -/
theorem constant_counts (w : Bool) {p : diagram.Input} (k : Inputs p) (a : Supply p) :
    (outputClasses w a [e,f]).ncard = 1 ∧ (outputClasses w a [f,e]).ncard = 2 := by
  rw [outputClasses_eq,outputClasses_eq]
  exact Elementary.constant_counts w k

theorem constant_dependence (w : Bool) {p : diagram.Input} (k : Inputs p) (a : Supply p) :
    ∃ Z, Attains w a [f,e] Z ∧ ¬ Attains w a [e,f] Z := by
  have h := Elementary.constant_subset w k
  obtain ⟨Z,x,y⟩ := Set.exists_of_ssubset h
  exact ⟨Z,(elementary_iff a).mpr x,fun u => y ((elementary_iff a).mp u)⟩

end Schedule

end PWS.LKStar.Units.Structural.Gentzen
