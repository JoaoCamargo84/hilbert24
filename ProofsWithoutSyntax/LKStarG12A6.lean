import ProofsWithoutSyntax.LKStarG12Timing

/-!
# Timing in the presence of Mix
-/

namespace PWS.LKStar.G12

open Perm (Addr ASeq)
open Image (Annals)

theorem a6 (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) (f : Compound.Frame Γ Δ Ω i j A)
    (X : Annals Γ) (Y : Annals Δ) (h : DomainMeets f X Y) :
    Insensitive f X Y ↔ Fibres.Timing f X Y := Fibres.timing_iff h.2.1

end PWS.LKStar.G12
