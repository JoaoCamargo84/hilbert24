import ProofsWithoutSyntax.LKStarUnitETreeExact
import ProofsWithoutSyntax.LKStarUnitETreeWeak
import ProofsWithoutSyntax.LKStarUnitImageBalance

/-! G7e. When an output comes from LK\* itself.

`Strong` in `Images` is LK\* with contraction of every formula, the core of
full LK. The LK\* of G7 contracts literals and tensors only, and is the
core of LK\*W. Its image test has the further condition on singletons.
After the weak calculation this condition always holds, so coverage of
the roots decides. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Covers Collapse joins pairs singles)

namespace Atomic

variable {Γ Ω : ASeq} {k l : ℕ} {L R : Port}

/-- The LK\* of G7 with units, with exactly k Mixes. -/
def NarrowAt (X : Annals Γ) (k : ℕ) :=
  ∃ t, Units.Perm.Proves t Γ ∧ Units.Perm.mixes t = k ∧ Units.Image.Realizes t X
def Narrow (X : Annals Γ) := ∃ t, Units.Perm.Proves t Γ ∧ Units.Image.Realizes t X

theorem narrowAt_iff (hi : Perm.Incomp Γ) (X : Annals Γ) (k : ℕ) :
    NarrowAt X k ↔ StrongAt X k ∧ UnitOK X := by
  refine (Units.Image.strong_image_mixes_iff hi X k).trans ?_
  rw [show StrongAt X k ↔ _ from Wide.strong_image_mixes_iff hi X k]
  tauto

theorem narrow_iff (hi : Perm.Incomp Γ) (X : Annals Γ) : Narrow X ↔ Strong X ∧ UnitOK X := by
  refine (Units.Image.strong_image_iff hi X).trans ?_
  rw [show Strong X ↔ _ from Wide.strong_image_iff hi X]
  tauto

/-- LK\* proves no sequent containing ⊥. -/
theorem no_falsehood {X : Annals Γ} (hi : Perm.Incomp Γ) (h : Strong X) (z : Addr) :
    Γ z ≠ some bot := by
  intro e
  have c := ((Wide.strong_image_iff hi X).mp h).1
  obtain ⟨x,m⟩ := c z (by simp [e])
  exact Compound.falsehood_blank e X x m

/-- The literal cut on two proofs of LK\*, with the exact Mix count. -/
theorem compose_narrow_iff (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (a : StrongAt L.X k) (b : StrongAt R.X l) (n : ℕ) :
    NarrowAt (compose h ok) n ↔ n = k + L.mult * l ∧ UnitOK (compose h ok) :=
  (narrowAt_iff hi _ n).trans (and_congr_left fun _ => compose_mixes_iff h ok hi a b n)

theorem compose_narrow (h : Frame L R Ω) (ok : Allowed L R) (one : L.mult ≤ 1)
    (hl : Perm.Incomp L.Γ) (hr : Perm.Incomp R.Γ) (hi : Perm.Incomp Ω)
    (a : NarrowAt L.X k) (b : NarrowAt R.X l) :
    NarrowAt (compose h ok) (k + L.mult * l) :=
  let c := (narrowAt_iff hl _ _).mp a
  let d := (narrowAt_iff hr _ _).mp b
  (compose_narrow_iff h ok hi c.1 d.1 _).mpr ⟨rfl,compose_unitOK h ok one c.2 d.2⟩

end Atomic

open PWS.LKStar.Units.Structural.Atomic (Strong StrongAt Narrow NarrowAt)

namespace Compound

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ}
  {Z U : Annals Ω} {f : Frame Γ Δ Ω i j A}

/-- The exact test for an output of either calculation. -/
theorem Images.narrow (h : Images Z) (hi : Perm.Incomp Ω) :
    (Narrow Z ↔ Covers Z ∧ UnitOK Z) ∧ ∀ k, NarrowAt Z k ↔
      (Covers Z ∧ UnitOK Z) ∧ pairs Z + singles Z = 1 + joins Z + k := by
  refine ⟨(Atomic.narrow_iff hi Z).trans (and_congr_left fun _ => h.coverage),fun k => ?_⟩
  rw [Atomic.narrowAt_iff hi,h.count k]
  tauto

theorem weak_narrow (h : WeakReduce f X Y Z) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) :
    (Narrow Z ↔ Covers Z) ∧ ∀ k, NarrowAt Z k ↔
      Covers Z ∧ pairs Z + singles Z = 1 + joins Z + k := by
  have ⟨w,i,_⟩ := weak_images h a b c hx hy
  have n := i.narrow c
  exact ⟨n.1.trans (and_iff_left w.unit),fun k =>
    (n.2 k).trans (and_congr_left fun _ => and_iff_left w.unit)⟩

/-- The weak output of a strong full output belongs to LK\*. It has one
Mix less for each singleton that was merged. -/
theorem weak_mixes (h : Reduce f X Y U) (k : Collapse U Z) (a : Target Γ) (b : Target Δ)
    (c : Perm.Incomp Ω) (hx : JoinOK X) (hy : JoinOK Y) {n : ℕ} (m : StrongAt U n) (l : ℕ) :
    NarrowAt Z l ↔ l + singles U = n + singles Z := by
  obtain ⟨e,p,s,v⟩ := weak_counts h k c hx hy
  obtain ⟨q,_,t⟩ := m.data
  rw [(weak_narrow ⟨U,h,k⟩ a b c hx hy).2 l,and_iff_right (v.mpr q)]
  omega

/-- A literal cut on two proofs of LK\* has all its weak outputs in LK\*.
Here the two ports can be contracted, on both sides. -/
theorem literal_narrow {a : ℕ} {s : Bool} {f : Frame Γ Δ Ω i j (lit a s)}
    (h : WeakReduce f X Y Z) (u : Target Γ) (v : Target Δ) (c : Perm.Incomp Ω)
    (hx : Narrow X) (hy : Narrow Y) : Narrow Z := by
  have ⟨⟨tx,px,x⟩,ux⟩ := (Atomic.narrow_iff u.inc X).mp hx
  have ⟨⟨ty,py,y⟩,uy⟩ := (Atomic.narrow_iff v.inc Y).mp hy
  have x : Strong X := ⟨tx,px,x⟩
  have y : Strong Y := ⟨ty,py,y⟩
  have hx := (Wide.strong_image_iff u.inc X).mp x
  have hy := (Wide.strong_image_iff v.inc Y).mp y
  refine (weak_narrow h u v c hx.2 hy.2).1.mpr ?_
  obtain ⟨U,h,k⟩ := h
  refine (weak_counts h k c hx.2 hy.2).2.2.2.mpr ?_
  rcases (atomic_agreement f).mp h with ⟨ok,e⟩|⟨ok,e⟩
  · exact Units.Image.covers_of_iso e (Atomic.compose_covers _ ok hx.1 hy.1)
  · exact Units.Image.covers_of_iso e (Atomic.compose_covers _ ok hy.1 hx.1)

end Compound

namespace CutTree

variable {V E : Type} [Fintype V] {D : Diagram V E} {s : State D} {l : List E}
  {Z : Annals D.Ω} {C : Compound.Calculation}

/-- The same test at the end of a tree, in every order. -/
theorem Attains.narrow (h : Attains C s l Z) :
    (Narrow Z ↔ Covers Z ∧ UnitOK Z) ∧ ∀ k, NarrowAt Z k ↔
      (Covers Z ∧ UnitOK Z) ∧ pairs Z + singles Z = 1 + joins Z + k :=
  h.images.narrow D.external_target.inc

theorem weak_strong (h : Attains @Compound.WeakReduce s l Z) (a : l ≠ [] ∨ s.Weak) :
    (Narrow Z ↔ Covers Z) ∧ ∀ k, NarrowAt Z k ↔
      Covers Z ∧ pairs Z + singles Z = 1 + joins Z + k := by
  have w := (weak_outcome h a).unit
  have n := h.narrow
  exact ⟨n.1.trans (and_iff_left w),fun k =>
    (n.2 k).trans (and_congr_left fun _ => and_iff_left w)⟩

end CutTree

end PWS.LKStar.Units.Structural
