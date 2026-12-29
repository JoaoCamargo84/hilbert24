import ProofsWithoutSyntax.LKStarG12A3
import ProofsWithoutSyntax.LKStarHughesExact
import ProofsWithoutSyntax.LKStarG12ProbeNamed

/-!
# The agreement test on the five examples and all 308 sample cuts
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

open Hughes.Sample

local instance : Decidable (Exact (cut₆ A₆) P₅ Q₆) :=
  decideExact context_scale (by decide +kernel)

theorem context_agreement : ¬ Exact (cut₆ A₆) P₅ Q₆ :=
  by decide +kernel

local instance : Decidable (Exact (cut₆ A₇) P₅ Q₇) :=
  decideExact twice_scale (by decide +kernel)

theorem twice_agreement : ¬ Exact (cut₆ A₇) P₅ Q₇ :=
  by decide +kernel

local instance : Decidable (Exact pair.frame (strongProof pair.left) (strongProof pair.right)) :=
  decideExact identity_scale (by decide +kernel)

theorem identity_agreement : Exact pair.frame (strongProof pair.left) (strongProof pair.right) :=
  by decide +kernel

local instance : Decidable (Exact gap.frame (strongProof gap.left) (strongProof gap.right)) :=
  decideExact gap_scale (by decide +kernel)

theorem gap_agreement : ¬ Exact gap.frame (strongProof gap.left) (strongProof gap.right) :=
  by decide +kernel

local instance : Decidable (Exact lost.frame (strongProof lost.left) (strongProof lost.right)) :=
  decideExact lost_scale (by decide +kernel)

theorem lost_agreement : ¬ Exact lost.frame (strongProof lost.left) (strongProof lost.right) :=
  by decide +kernel

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {X : Image.Annals Γ} {Y : Image.Annals Δ}

lemma small_input (s : Small X Y i j A) (f : Frame Γ Δ Ω i j A)
    (o : Perm.Incomp Ω) : Input f := by
  refine ⟨?_,s.left.target,s.right.target,o⟩
  obtain ⟨B,C,e⟩ := s.disj
  intro a b d
  rw [e] at d; cases d

theorem sample_agreement : sample.length = 308 ∧ ∀ k ∈ sample, ∃ c : k.Cut,
    Exact c.frame (strongProof c.left) (strongProof c.right) ↔ k.Agree := by
  refine ⟨sample_counts.1,fun k m => ?_⟩
  have c := sample_counts.2.1 k m
  refine ⟨c,?_⟩
  rw [← exact_iff (small_input (sample_small k m c) c.frame (rest_incomp m c))]
  exact ⟨fun h => ⟨c,h⟩,fun ⟨_,h⟩ => h⟩

theorem small_agreement (s : Small X Y i j A) (f : Frame Γ Δ Ω i j A)
    (o : Perm.Incomp Ω) :
    ∃ k ∈ sample, k.A = A ∧ (Exact f X Y ↔ k.Agree) := by
  obtain ⟨k,m,e,_,a,_⟩ := small_verdict s f o
  exact ⟨k,m,e,(exact_iff (small_input s f o)).symm.trans a⟩

end PWS.LKStar.G12.Probes
