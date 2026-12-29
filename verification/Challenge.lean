import ProofsWithoutSyntax.Main
import ProofsWithoutSyntax.LKStarG10Entry
import ProofsWithoutSyntax.LKStarG6Image
import ProofsWithoutSyntax.LKStarCutIso
import ProofsWithoutSyntax.LKStarCompoundImage
import ProofsWithoutSyntax.LKStarG12A3
import ProofsWithoutSyntax.LKStarG12A4
import ProofsWithoutSyntax.LKStarG13TinyFamily
import ProofsWithoutSyntax.LKStarShortestAnswer

/-!
# Classical propositional reference statements

Build this module in the reviewed reference checkout. Each example checks a
written signature against its proof. Comparator exports the original named
theorems, including the definitions in their types, from that checkout.
The candidate supplies those names through Logics.Classical.Propositional.
-/

open scoped Classical

namespace PWS
universe u

example {ι : Type u} (φ : Formula ι) :
    φ.IsTrue ↔ Nonempty φ.CombinatorialProof :=
  soundness_and_completeness φ

namespace LKStar

namespace Unified
open Image

example {Γ : Perm.ASeq} (h : Finitary Γ) : Identity (full Γ h) (Valid Γ) :=
  full_identity h

end Unified

namespace Units.Unified
open PWS.LKStar.Unified (Identity)
open Structural (Policy)

example {Γ : Structural.Perm.ASeq} (h : Finitary Γ) [Policy] :
    Identity (full Γ h) (Valid Γ) :=
  full_identity h

end Units.Unified

namespace Image
open Weak

example {Γ : Perm.ASeq} (hi : Perm.Incomp Γ) (hf : Set.Finite {z | Γ z ≠ none})
    (X : Annals Γ) :
    (∃ (p : Full.FPT) (hp : Full.FProves p Γ) (op : p.Ordinary),
      X.toData.Iso (Full.toCombinatorialProof hp op).toData) ↔ JoinOK X :=
  full_image_iff hi hf X

end Image

namespace Atomic

example {L R L' R' : Port} {Ω : Perm.ASeq} (l : Same L L') (r : Same R R')
    (h : Frame L R Ω) (ok : Allowed L R) (h' : Frame L' R' Ω) (ok' : Allowed L' R') :
    (compose h ok).toData.Iso (compose h' ok').toData :=
  compose_congr l r h ok h' ok'

end Atomic

namespace Compound
open Image

example {Γ Δ Ω : Perm.ASeq} {i j : Perm.Addr} {A : Formula}
    {X : Annals Γ} {Y : Annals Δ}
    (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (hx : JoinOK X) (hy : JoinOK Y) :
    ∃ Z, Reduce f X Y Z ∧ ForestReduce f X Y Z ∧ Images Z :=
  elimination f a b c hx hy

end Compound

namespace G12
open Image (Annals)
open Perm (ASeq Addr)

example (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula)
    (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ)
    (g : DomainMixFree f X Y) : Agreement f X Y ↔ Probes.Exact f X Y :=
  a3 Γ Δ Ω i j A f X Y g

example (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula)
    (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ)
    (g : DomainMixFree f X Y) : Contact f X Y ↔ Probes.Intersect f X Y :=
  a4 Γ Δ Ω i j A f X Y g

end G12

namespace Syn

example : G13.Least FreePresents mixless 21 :=
  mixless_least

end Syn

namespace Shortest.DP
open Perm Weak Weak.Full Image

example {Γ : ASeq} {X : Annals Γ} {n : ℕ} (hi : Incomp Γ) (hf : (rootsOf Γ).Finite) :
    solve ⟨false,false⟩ X hf = some n ↔ IsLeast (weakLengths false X) n :=
  weak_mixfree_minimum hi hf

example {Γ : ASeq} {X : Annals Γ} {n : ℕ} (hi : Incomp Γ) (hf : (rootsOf Γ).Finite)
    (mix : Bool) :
    solve ⟨true,mix⟩ X hf = some n ↔ IsLeast (fullLengths mix X) n :=
  full_minimum hi hf mix

end Shortest.DP
end LKStar
end PWS
