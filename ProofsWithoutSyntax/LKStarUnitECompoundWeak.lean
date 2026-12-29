import ProofsWithoutSyntax.LKStarUnitECompoundImage
import ProofsWithoutSyntax.LKStarUnitEDrop

/-! G7e. The weak calculus, and what the tree stage needs of a calculus.

The weak calculation is the full one followed by the collapse of twins.
This is the only difference in admissible moves. It returns a proof in the
weak image for every pair of premises passing the join test. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers Collapse Plain Thin joins pairs
  singles collapse_exists collapse_self unitOK_plain)
open PWS.LKStar.Units.Structural.Atomic (WeakImage FullImage WeakFree FullFree Strong StrongAt)
open PWS.LKStar.Units.Structural.Image (FiniteRoots HasConj)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {X X' : Annals Γ} {Y Y' : Annals Δ} {Z Z' U : Annals Ω}

/-- A relation computing the residual proofs of one cut. -/
abbrev Calculation := ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula},
  Frame Γ Δ Ω i j A → Annals Γ → Annals Δ → Annals Ω → Prop

/-- What finite trees use. No normal form or output image is assumed. -/
structure Lawful (C : Calculation) : Prop where
  total : ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ}
    (f : Frame Γ Δ Ω i j A), Target Γ → Target Δ → Perm.Incomp Ω → JoinOK X → JoinOK Y →
    ∃ Z, C f X Y Z
  sound : ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ}
    {Z : Annals Ω} {f : Frame Γ Δ Ω i j A}, C f X Y Z → Perm.Incomp Ω → JoinOK X → JoinOK Y →
    JoinOK Z
  map : ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X X' : Annals Γ} {Y Y' : Annals Δ}
    {Z Z' : Annals Ω} {f : Frame Γ Δ Ω i j A}, C f X Y Z → X.toData.Iso X'.toData →
    Y.toData.Iso Y'.toData → Z.toData.Iso Z'.toData → C f X' Y' Z'

lemma Lawful.congr {C : Calculation} (c : Lawful C) {f : Frame Γ Δ Ω i j A}
    (a : X.toData.Iso X'.toData) (b : Y.toData.Iso Y'.toData) (d : Z.toData.Iso Z'.toData) :
    C f X Y Z ↔ C f X' Y' Z' :=
  ⟨fun r => c.map r a b d,fun r => c.map r (iso_symm a) (iso_symm b) (iso_symm d)⟩

theorem full_lawful : Lawful @Reduce where
  total := reduce_total
  sound := Reduce.sound
  map := Reduce.map

/-! ## The weak calculation -/

/-- Calculate as in full LK, then keep one vertex at each live truth leaf
of each tensor copy. -/
def WeakReduce (f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) : Prop :=
  ∃ U, Reduce f X Y U ∧ Collapse U Z

theorem weak_lawful : Lawful @WeakReduce where
  total f a b c hx hy :=
    let ⟨U,h⟩ := reduce_total f a b c hx hy
    let ⟨Z,k⟩ := collapse_exists U
    ⟨Z,U,h,k⟩
  sound := fun ⟨_,h,k⟩ c hx hy => k.1.join (h.sound c hx hy)
  map := fun ⟨U,h,k⟩ a b c =>
    ⟨U,h.map a b (iso_refl _),k.map (iso_refl _) c⟩

variable {f : Frame Γ Δ Ω i j A}

/-- Closure of the weak image needs only the join test of the premises. -/
theorem WeakReduce.weak (h : WeakReduce f X Y Z) (a : Target Γ) (b : Target Δ)
    (c : Perm.Incomp Ω) (hx : JoinOK X) (hy : JoinOK Y) : WeakImage Z := by
  obtain ⟨U,h,k⟩ := h
  have j := h.sound c hx hy
  exact (Atomic.weak_iff c (f.finite a b) Z).mpr ⟨k.1.join j,k.unitOK j⟩

/-- When the full output is already in the weak image nothing is removed. -/
theorem weak_agrees (h : Reduce f X Y U) (c : Perm.Incomp Ω) (hx : JoinOK X) (hy : JoinOK Y)
    (u : UnitOK U) : Collapse U Z ↔ U.toData.Iso Z.toData :=
  collapse_self ((unitOK_plain (h.sound c hx hy)).mp u)

theorem weak_classes (a : X.toData.Iso X'.toData) (b : Y.toData.Iso Y'.toData) (Z : Annals Ω) :
    (∃ U, WeakReduce f X Y U ∧ U.toData.Iso Z.toData) ↔
    (∃ V, WeakReduce f X' Y' V ∧ V.toData.Iso Z.toData) :=
  exists_congr fun _ => and_congr_left fun _ => weak_lawful.congr a b (iso_refl _)

/-- The realization criteria for one output of the weak calculation. The
counts are those of the full output, except for the merged singletons. -/
theorem weak_images (h : WeakReduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) :
    WeakImage Z ∧ Images Z ∧ (WeakFree Z ↔ HasConj Ω ∨ pairs Z + singles Z = 1) := by
  have w := h.weak a b c hx hy
  have i := images ⟨c,f.finite a b⟩ w.join
  exact ⟨w,i,i.weakFree.trans (and_iff_right w.unit)⟩

theorem weak_counts (h : Reduce f X Y U) (k : Collapse U Z) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) :
    joins Z = joins U ∧ pairs Z = pairs U ∧ singles Z ≤ singles U ∧ (Covers Z ↔ Covers U) :=
  ⟨(k.joins (k.1.join (h.sound c hx hy))).symm,k.1.pairs,k.1.singles,k.1.covers⟩

/-- The single cut theorem for the weak image. -/
theorem weak_elimination (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (c : Perm.Incomp Ω) (hx : WeakImage X) (hy : WeakImage Y) :
    ∃ Z, WeakReduce f X Y Z ∧ WeakImage Z ∧ Images Z := by
  obtain ⟨Z,r⟩ := weak_lawful.total f a b c hx.join hy.join
  obtain ⟨w,i,_⟩ := weak_images r a b c hx.join hy.join
  exact ⟨Z,r,w,i⟩

end PWS.LKStar.Units.Structural.Compound
