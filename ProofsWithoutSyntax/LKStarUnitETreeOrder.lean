import ProofsWithoutSyntax.LKStarUnitETreeFree
import ProofsWithoutSyntax.LKStarTreeClasses

/-! G7e. The unit-free order separation holds in both unit calculi.

The three-vertex chain of G8c embeds with the same occurrences. One order
attains four classes and the other attains two of them. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Image (Site Annals JoinOK)
open PWS.LKStar.Units.Structural.Compound (Calculation Lawful Reduce WeakReduce full_lawful
  weak_lawful)
open PWS.LKStar.Units.Structural.Compound.Free (FAnnals)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

variable {V E : Type} [Fintype V]

/-- The isomorphism classes over the external boundary attained by one order. -/
def classes (C : Calculation) {D : Diagram V E} (s : State D) (l : List E) :
    Set (Set (Annals D.Ω)) :=
  {S | ∃ Z, Outcome C s l Z ∧ S = {Y | Z.toData.Iso Y.toData}}

lemma class_ext {Γ : PWS.LKStar.Units.Structural.Perm.ASeq} {X Y : Annals Γ} (h : X.toData.Iso Y.toData) :
    {Z : Annals Γ | X.toData.Iso Z.toData} = {Z | Y.toData.Iso Z.toData} :=
  Set.ext fun _ => ⟨fun k => iso_trans (iso_symm h) k,fun k => iso_trans h k⟩

/-- Two orders attain the same classes exactly when their collections agree. -/
theorem classes_eq_iff {C : Calculation} {D : Diagram V E} {s : State D} {l m : List E} :
    classes C s l = classes C s m ↔ ∀ Z, Attains C s l Z ↔ Attains C s m Z := by
  have one {l m : List E} (h : classes C s l = classes C s m) {Z : Annals D.Ω}
      (a : Attains C s l Z) : Attains C s m Z := by
    obtain ⟨X,o,i⟩ := a
    have k : {Y : Annals D.Ω | X.toData.Iso Y.toData} ∈ classes C s m := h ▸ ⟨X,o,rfl⟩
    obtain ⟨Y,p,q⟩ := k
    exact ⟨Y,p,(Set.ext_iff.mp q Z).mp i⟩
  have two {l m : List E} (h : ∀ Z, Attains C s l Z → Attains C s m Z) :
      classes C s l ⊆ classes C s m := by
    rintro _ ⟨X,o,rfl⟩
    obtain ⟨Y,p,i⟩ := h X ⟨X,o,iso_refl _⟩
    exact ⟨Y,p,class_ext (iso_symm i)⟩
  exact ⟨fun h _ => ⟨one h,one h.symm⟩,
    fun h => (two fun Z => (h Z).mp).antisymm (two fun Z => (h Z).mpr)⟩

namespace Free

variable [Fintype E] {D : FDiagram V E} {C : Calculation}

/-- The embedding is a bijection on the attained classes of each order. -/
theorem classes_card (K : Lawful C) (X' : Extends C) (p : D.Input) (l : List E) :
    (classes C (start (input p)) l).ncard =
      {S : Set (FAnnals D.Ω) | ∃ Z, PWS.LKStar.CutTree.Outcome (PWS.LKStar.CutTree.start p) l Z ∧
        S = {Y | Z.toData.Iso Y.toData}}.ncard := by
  symm
  have image (Z : FAnnals D.Ω) :
      {W : Annals (diagram D).Ω | ∃ Y ∈ {Y : FAnnals D.Ω | Z.toData.Iso Y.toData},
        (lift Y).toData.Iso W.toData} = {W | (lift Z).toData.Iso W.toData} := by
    ext W
    constructor
    · rintro ⟨Y,a,b⟩
      exact iso_trans ((lift_iso _ _).mpr a) b
    · exact fun h => ⟨Z,iso_refl _,h⟩
  apply Set.ncard_congr (fun S _ => {W | ∃ Y ∈ S, (lift Y).toData.Iso W.toData})
  · rintro _ ⟨Z,o,rfl⟩
    obtain ⟨X,q,i⟩ := (attains_free K X' p l Z).mpr ⟨Z,o,iso_refl _⟩
    exact ⟨X,q,(image Z).trans (class_ext (iso_symm i))⟩
  · rintro _ _ ⟨Y,_,rfl⟩ ⟨Z,_,rfl⟩ h
    have h := (image Y).symm.trans (h.trans (image Z))
    have k : (lift Z).toData.Iso (lift Y).toData := (Set.ext_iff.mp h _).mp (iso_refl _)
    have k := iso_symm ((lift_iso _ _).mp k)
    exact Set.ext fun _ => ⟨fun a => iso_trans (iso_symm k) a,fun a => iso_trans k a⟩
  · rintro _ ⟨W,o,rfl⟩
    obtain ⟨Z,⟨X,q,i⟩,j⟩ := (outcomes_free K X' p l W).mp ⟨W,o,iso_refl _⟩
    exact ⟨_,⟨X,q,rfl⟩,(image X).trans (class_ext (iso_trans ((lift_iso _ _).mpr i) j))⟩

open PWS.LKStar.CutTree.Example (e f)

/-- The chain of G8c, read in the unit language. -/
abbrev initial : State (diagram PWS.LKStar.CutTree.Example.diagram) :=
  start (input PWS.LKStar.CutTree.Example.input)

theorem order_counts (K : Lawful C) (X' : Extends C) :
    (classes C initial [e,f]).ncard = 4 ∧ (classes C initial [f,e]).ncard = 2 := by
  rw [classes_card K X',classes_card K X']
  exact PWS.LKStar.CutTree.Example.class_counts

theorem order_subset (K : Lawful C) (X' : Extends C) :
    {Z | Attains C initial [f,e] Z} ⊂ {Z | Attains C initial [e,f] Z} := by
  have small : ∀ Z, Attains C initial [f,e] Z → Attains C initial [e,f] Z := by
    intro W h
    obtain ⟨Z,a,b⟩ := (outcomes_free K X' _ _ W).mp h
    exact (outcomes_free K X' _ _ W).mpr
      ⟨Z,(PWS.LKStar.CutTree.Example.fe_classes.mp a).1,b⟩
  refine ⟨small,fun h => ?_⟩
  obtain ⟨Z,_,_,a,b⟩ := PWS.LKStar.CutTree.Example.order_dependence
  exact b ((attains_free K X' _ _ Z).mp (h ((attains_free K X' _ _ Z).mpr a)))

theorem full_order : (classes @Reduce initial [e,f]).ncard = 4 ∧
    (classes @Reduce initial [f,e]).ncard = 2 := order_counts full_lawful full_extends

theorem weak_order : (classes @WeakReduce initial [e,f]).ncard = 4 ∧
    (classes @WeakReduce initial [f,e]).ncard = 2 := order_counts weak_lawful weak_extends

end Free

end PWS.LKStar.Units.Structural.CutTree
