import ProofsWithoutSyntax.LKStarG12ProbeDetect

/-!
# Exact tests for agreement on all Mix-free inputs
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {κ : Type} [DecidableEq κ]
  {f : Frame Γ Δ Ω i j A} {X : Image.Annals Γ} {Y : Image.Annals Δ} {Z : Image.Annals Ω}

open Hughes Hughes.Linking Fibres

theorem covers_iff (g : Input f) (h : Clear Ω c) {T : Table κ}
    (a : ((ofAnnals X).encode (ofAnnals Y) f h).Shows T) :
    Covers i j X Y Ω c A T ↔ ∀ Z, EliminateEarly f X Y Z → Compound.Reduce f X Y Z := by
  constructor
  · intro p Z k
    obtain ⟨w,b,m⟩ := early_terms h a k
    exact (detect_word g m).mp (p w b)
  · intro p w b
    obtain ⟨Z,k,m⟩ := terms_early h a b
    exact (detect_word g m).mpr (p Z k)

theorem exact_iff (g : Input f) : Agreement f X Y ↔ Exact f X Y := by
  have point (c) (h : Clear Ω c) :
      let T := (indices X).encode (indices Y) i j c
      Covers i j X Y Ω c A T ∧ ¬ Detect i j X Y (fun zs l => ¬ Recognized Ω c A T zs l) ↔
        Agreement f X Y := by
    let T := (indices X).encode (indices Y) i j c
    have a : ((ofAnnals X).encode (ofAnnals Y) f h).Shows T :=
      (indices_spec X).encode (indices_spec Y) f h
    have z : Detect i j X Y (fun zs l => ¬ Recognized Ω c A T zs l) ↔
        ∃ Z, Compound.Reduce f X Y Z ∧ ¬ EliminateEarly f X Y Z :=
      detect_iff g (fun _ _ _ v => not_congr (recognized_iff h a v))
    dsimp only
    rw [covers_iff g h a,z]
    exact ⟨fun ⟨p,q⟩ Z => ⟨p Z,fun k => by_contra fun w => q ⟨Z,k,w⟩⟩,
      fun p => ⟨fun Z => (p Z).mp,fun ⟨Z,k,w⟩ => w ((p Z).mpr k)⟩⟩
  constructor
  · exact fun a c h => (point c h).mpr a
  · obtain ⟨d,h⟩ := exists_clear (f.finite g.first g.second)
    exact fun a => (point d h).mp (a d h)

end PWS.LKStar.G12.Probes

namespace PWS.LKStar.G12

open Perm (Addr ASeq)
open Image (Annals)

theorem a3 (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula)
    (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ)
    (g : DomainMixFree f X Y) : Agreement f X Y ↔ Probes.Exact f X Y :=
  Probes.exact_iff g.1

end PWS.LKStar.G12
