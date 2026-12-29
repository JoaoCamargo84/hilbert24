import ProofsWithoutSyntax.LKStarUnitECompoundReduce

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## The exact residual images

The calculation stays in the image of ordinary full LK. An output is in
the weak image exactly when it also passes the singleton test. -/

open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers joins pairs singles)
open PWS.LKStar.Units.Structural.Image (FiniteRoots HasConj)
open PWS.LKStar.Units.Structural.Atomic (WeakImage WideImage FullImage WeakFree WideFree FullFree
  Strong StrongAt)
variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {f : Frame Γ Δ Ω i j A}

structure Images (Z : Annals Ω) : Prop where
  graph : JoinOK Z
  wide : WideImage Z
  full : FullImage Z
  weak : WeakImage Z ↔ UnitOK Z
  coverage : Strong Z ↔ Covers Z
  count : ∀ k, StrongAt Z k ↔ Covers Z ∧ pairs Z + singles Z = 1 + joins Z + k
  wideFree : WideFree Z ↔ HasConj Ω ∨ pairs Z + singles Z = 1
  fullFree : FullFree Z ↔ HasConj Ω ∨ pairs Z + singles Z = 1
  weakFree : WeakFree Z ↔ UnitOK Z ∧ (HasConj Ω ∨ pairs Z + singles Z = 1)

theorem images (a : Target Ω) (h : JoinOK Z) : Images Z := by
  refine ⟨h,(Atomic.wide_iff a.inc a.fin _).mpr h,(Atomic.full_iff a.inc a.fin _).mpr h,
    (Atomic.weak_iff a.inc a.fin _).trans (and_iff_right h),
    (Wide.strong_image_iff a.inc _).trans (and_iff_left h),?_,?_,?_,?_⟩
  · intro k
    exact (Wide.strong_image_mixes_iff a.inc Z k).trans (and_congr_right fun _ => and_iff_right h)
  · exact (Atomic.wideFree_iff a.inc a.fin _).trans (and_iff_right h)
  · exact (Atomic.fullFree_iff a.inc a.fin _).trans (and_iff_right h)
  · exact (Atomic.weakFree_iff a.inc a.fin _).trans (and_congr_left fun _ => and_iff_right h)

theorem Reduce.images (h : Reduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) : Images Z :=
  Compound.images ⟨c,f.finite a b⟩ (h.sound c hx hy)

theorem Reduce.wide (h : Reduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : WideImage X) (hy : WideImage Y) : WideImage Z :=
  (h.images a b c hx.join hy.join).wide

theorem Reduce.full (h : Reduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : FullImage X) (hy : FullImage Y) : FullImage Z :=
  (h.images a b c hx.join hy.join).full

theorem Reduce.mixfree (h : Reduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) (d : HasConj Ω) : WideFree Z ∧ FullFree Z :=
  let e := h.images a b c hx hy
  ⟨e.wideFree.mpr (.inl d),e.fullFree.mpr (.inl d)⟩

/-- A cut on a constant never leaves the weak image. No merging of live
truth occurrences is needed, at any multiplicity. -/
theorem constant_weak (f : Frame Γ Δ Ω i j A) (h : A = top ∨ A = bot) (r : Reduce f X Y Z)
    (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω) (hx : WeakImage X) (hy : WeakImage Y) :
    WeakImage Z := by
  refine (r.images a b c hx.join hy.join).weak.mpr ?_
  have r : Erases i X Z ∨ Erases j Y Z := by
    rcases h with rfl|rfl <;> exact r
  rcases r with r|r
  · exact r.2.unitOK.mpr hx.unit
  · exact r.2.unitOK.mpr hy.unit

/-- Eliminate the chosen cut and compare at the original residual sites.
No restriction on the two cut fibres, the singletons or the internal pairs
is needed. -/
theorem elimination (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) :
    ∃ Z, Reduce f X Y Z ∧ ForestReduce f X Y Z ∧ Images Z := by
  obtain ⟨Z,r⟩ := reduce_total f a b c hx hy
  exact ⟨Z,r,(forest_compatibility hx hy).mp r,r.images a b c hx hy⟩

end PWS.LKStar.Units.Structural.Compound
