import ProofsWithoutSyntax.LKStarG12Spectrum
import ProofsWithoutSyntax.LKStarG12ProbeSites

/-!
# The input criteria for agreement and contact
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

open Image (Annals rank Enumerates)
open Hughes (Clear Table)
open Fibres

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {κ : Type} [DecidableEq κ]

/-- Read the two inputs in any order of their roots, and any naming of
their signed leaves. A positive rectangle must imply the requested test
for **all** colourings it allows, even if they fail to be paired. -/
def Detect (i j : Addr) (X : Annals Γ) (Y : Annals Δ) (H : List Addr → Rows → Prop) : Prop :=
  ∃ zs ws x l y m, Enumerates Γ (i :: zs) ∧ Enumerates Δ (j :: ws) ∧
    View X (i :: zs) (x :: l) ∧ Sound (x :: l) ∧
    View Y (j :: ws) (y :: m) ∧ Sound (y :: m) ∧
    Forces (spectrum (rank x.ty) x l y m) (fun a b => H (zs ++ ws) (a ++ b))

/-- The full rankings that accept a colouring of the context roots. -/
def Recognized (Ω : ASeq) (c : Addr) (A : Formula) (T : Table κ)
    (zs : List Addr) (l : Rows) : Prop :=
  ∃ w, Complete T Ω c A true w ∧ ReadsAt Ω zs T w l

def Covers (i j : Addr) (X : Annals Γ) (Y : Annals Δ) (Ω : ASeq) (c : Addr)
    (A : Formula) (T : Table κ) : Prop :=
  ∀ w, Complete T Ω c A true w → Detect i j X Y (fun zs => ReadsAt Ω zs T w)

/-- Every full ranking passes a positive test, and no positive test
separates the two inputs from all full rankings. -/
def Exact (_f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) : Prop :=
  ∀ c, Clear Ω c →
    let T := (indices X).encode (indices Y) i j c
    Covers i j X Y Ω c A T ∧ ¬ Detect i j X Y (fun zs l => ¬ Recognized Ω c A T zs l)

/-- There is a positive test forcing recognition by full rankings. -/
def Intersect (_f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) : Prop :=
  ∀ c, Clear Ω c →
    Detect i j X Y (Recognized Ω c A ((indices X).encode (indices Y) i j c))

end PWS.LKStar.G12.Probes
