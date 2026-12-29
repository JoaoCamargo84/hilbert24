import ProofsWithoutSyntax.LKStarG12ProbeDetect

/-!
# Positive tests for contact on all Mix-free inputs
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {κ : Type} [DecidableEq κ]
  {f : Frame Γ Δ Ω i j A} {X : Image.Annals Γ} {Y : Image.Annals Δ} {Z : Image.Annals Ω}

open Hughes Hughes.Linking Fibres

theorem intersect_iff (g : Input f) : Contact f X Y ↔ Intersect f X Y := by
  have point (c) (h : Clear Ω c) :
      Detect i j X Y (Recognized Ω c A ((indices X).encode (indices Y) i j c)) ↔
        Contact f X Y := by
    have a := (indices_spec X).encode (indices_spec Y) f h
    have z : Detect i j X Y (Recognized Ω c A ((indices X).encode (indices Y) i j c)) ↔
        ∃ Z, Compound.Reduce f X Y Z ∧ EliminateEarly f X Y Z :=
      detect_iff g (fun _ _ _ v => recognized_iff h a v)
    rw [z]
    exact ⟨fun ⟨Z,k,e⟩ => ⟨Z,e,k⟩,fun ⟨Z,e,k⟩ => ⟨Z,k,e⟩⟩
  constructor
  · exact fun a c h => (point c h).mpr a
  · obtain ⟨d,h⟩ := exists_clear (f.finite g.first g.second)
    exact fun a => (point d h).mp (a d h)

end PWS.LKStar.G12.Probes

namespace PWS.LKStar.G12

open Perm (Addr ASeq)
open Image (Annals)

theorem a4 (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula)
    (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ)
    (g : DomainMixFree f X Y) : Contact f X Y ↔ Probes.Intersect f X Y :=
  Probes.intersect_iff g.1

end PWS.LKStar.G12
