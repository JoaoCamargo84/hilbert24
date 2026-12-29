import ProofsWithoutSyntax.LKStarG10Correct
import ProofsWithoutSyntax.LKStarG10UnitCorrect

/-!
# The unified proof-identity theorem, entry points for cut-free proofs (G10)

Each theorem below is `Identity` for one calculus: soundness, the kernel, the image and the
quotient equivalence. The calculus is the argument of `Identity`. Its definition gives the
proofs, the moves and the test. Existence of a proof for every valid sequent is separate, see
`paper_iff`, `weak_iff`, `star_iff` and `star_formula`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unified

open Perm (ASeq)
open Image

variable {Γ : ASeq} (Δ : Seq) (k : ℕ) (h : Finitary Γ)

/-! ## Without units (stage I) -/

theorem star_identity : Identity (star Δ) (ListValid Δ) := (star Δ).identity (listSound _)
theorem starMixes_identity : Identity (starMixes Δ k) (ListValid Δ) :=
  (starMixes Δ k).identity (listSound _)
theorem strong_identity : Identity (strong Γ h.inc) (Valid Γ) := (strong Γ h.inc).identity (sound h _)
theorem strongMixes_identity : Identity (strongMixes Γ h.inc k) (Valid Γ) :=
  (strongMixes Γ h.inc k).identity (sound h _)
theorem unweakened_identity : Identity (unweakened Γ h.inc) (Valid Γ) :=
  (unweakened Γ h.inc).identity (sound h _)
theorem weak_identity : Identity (weak Γ h) (Valid Γ) := (weak Γ h).identity (sound h _)
theorem weakFree_identity : Identity (weakFree Γ h) (Valid Γ) := (weakFree Γ h).identity (sound h _)
theorem weakCore_identity : Identity (weakCore Γ h) (Valid Γ) := (weakCore Γ h).identity (sound h _)
theorem full_identity : Identity (full Γ h) (Valid Γ) := (full Γ h).identity (sound h _)
theorem fullFree_identity : Identity (fullFree Γ h) (Valid Γ) := (fullFree Γ h).identity (sound h _)
theorem fullBinary_identity : Identity (fullBinary Γ h) (Valid Γ) :=
  (fullBinary Γ h).identity (sound h _)

end PWS.LKStar.Unified

namespace PWS.LKStar.Units.Unified

set_option linter.concreteInstances false

open PWS.LKStar.Unified (Identity)
open Structural (Policy)
open Structural.Perm (ASeq)

variable {Γ : ASeq} (Δ : Seq) (k : ℕ) (h : Finitary Γ)

/-! ## With units (stage III) -/

theorem star_identity : Identity (star Δ) (ListValid Δ) := (star Δ).identity (listSound _)
theorem starMixes_identity : Identity (starMixes Δ k) (ListValid Δ) :=
  (starMixes Δ k).identity (listSound _)
theorem strong_identity [Policy] : Identity (strong Γ h.inc) (Valid Γ) :=
  (strong Γ h.inc).identity (sound h _)
theorem strongMixes_identity : Identity (strongMixes Γ h.inc k) (Valid Γ) :=
  (strongMixes Γ h.inc k).identity (sound h _)
theorem weak_identity [Policy] : Identity (weak Γ h) (Valid Γ) := (weak Γ h).identity (sound h _)
theorem weakFree_identity [Policy] : Identity (weakFree Γ h) (Valid Γ) :=
  (weakFree Γ h).identity (sound h _)
theorem full_identity : Identity (full Γ h) (Valid Γ) := (full Γ h).identity (sound h _)
theorem fullFree_identity : Identity (fullFree Γ h) (Valid Γ) := (fullFree Γ h).identity (sound h _)

end PWS.LKStar.Units.Unified
