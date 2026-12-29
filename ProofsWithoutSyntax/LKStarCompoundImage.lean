import ProofsWithoutSyntax.LKStarCompoundReduce

noncomputable section
open scoped Classical

namespace PWS.LKStar.Compound

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val NetAt)

/-! ## The exact residual images -/

open Atomic (WeakImage FullImage WeakFree FullFree Strong StrongAt)
variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {f : Frame Γ Δ Ω i j A}

structure Images (Z : Annals Ω) : Prop where
  graph : JoinOK Z
  weak : WeakImage Z
  full : FullImage Z
  coverage : Strong Z ↔ Covers Z
  count : ∀ k, StrongAt Z k ↔ Covers Z ∧ Nat.card Z.W = 2 * (1 + joins Z + k)
  weakFree : WeakFree Z ↔ HasConj Ω ∨ Nat.card Z.W = 2
  fullFree : FullFree Z ↔ HasConj Ω ∨ Nat.card Z.W = 2

theorem images (a : Target Ω) (h : JoinOK Z) : Images Z := by
  refine ⟨h,(weak_image_iff a.inc a.fin _).mpr h,(full_image_iff a.inc a.fin _).mpr h,
    (strong_image_iff a.inc _).trans (and_iff_left h),?_,?_,?_⟩
  · intro k
    exact (strong_image_mixes_iff a.inc Z k).trans (and_congr_right fun _ => and_iff_right h)
  · exact (weak_image_mixfree_iff a.inc a.fin _).trans (and_iff_right h)
  · exact (full_image_mixfree_iff a.inc a.fin _).trans (and_iff_right h)

theorem Reduce.images (h : Reduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) : Images Z :=
  Compound.images ⟨c,f.finite a b⟩ (h.sound c hx hy)

theorem Reduce.weak (h : Reduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : WeakImage X) (hy : WeakImage Y) : WeakImage Z :=
  (h.images a b c hx.join hy.join).weak

theorem Reduce.full (h : Reduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : FullImage X) (hy : FullImage Y) : FullImage Z :=
  (h.images a b c hx.weak.join hy.weak.join).full

theorem Reduce.mixfree (h : Reduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) (d : HasConj Ω) : WeakFree Z ∧ FullFree Z :=
  let e := h.images a b c hx hy
  ⟨e.weakFree.mpr (.inl d),e.fullFree.mpr (.inl d)⟩

/-- Eliminate the chosen cut and compare at the original residual sites.
No restriction on the two cut fibres or the internal pairs is needed. -/
theorem elimination (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) :
    ∃ Z, Reduce f X Y Z ∧ ForestReduce f X Y Z ∧ Images Z := by
  obtain ⟨Z,r⟩ := reduce_total f a b c hx hy
  exact ⟨Z,r,(forest_compatibility hx hy).mp r,r.images a b c hx hy⟩

end PWS.LKStar.Compound
