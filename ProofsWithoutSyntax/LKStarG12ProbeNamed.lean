import ProofsWithoutSyntax.LKStarHughesNamed
import ProofsWithoutSyntax.LKStarG12ProbeCert

/-!
# Weight certificates for the five input pairs
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

open Hughes Hughes.Examples
open Image (strongProof)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem context_scale : Scale (cut₆ A₆) P₅ Q₆ 2 [3] true :=
  certify_scale (rs:=[]) context₆_scene axiom₅_shows context₆_shows P₅_free Q₆_free
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem twice_scale : Scale (cut₆ A₇) P₅ Q₇ 2 [2,4] true :=
  certify_scale (rs:=[]) twice₇_scene axiom₅_shows twice₇_shows P₅_free Q₇_free
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pair : identities.Cut := identity_cut.choose
theorem gap : Gap.cut.Cut := Gap.separates.choose
theorem lost : Gap.lost.Cut := Gap.lost_conditions.choose

theorem identity_scale : Scale pair.frame (strongProof pair.left) (strongProof pair.right) 2 [2] true :=
  trial_scale (rs:=[]) pair (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem gap_scale : Scale gap.frame (strongProof gap.left) (strongProof gap.right) 2 [2,16] false :=
  trial_scale (rs:=[[0,1,0,0,0,0,0],[0,0,0,0,0,0,0]]) gap
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lost_scale : Scale lost.frame (strongProof lost.left) (strongProof lost.right) 2 [3] true :=
  trial_scale (rs:=[]) lost (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PWS.LKStar.G12.Probes
