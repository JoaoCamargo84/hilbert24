import ProofsWithoutSyntax.LKStarG12A3Examples
import ProofsWithoutSyntax.LKStarG12A4
import ProofsWithoutSyntax.LKStarHughesExact
import ProofsWithoutSyntax.LKStarG12ProbeNamed

/-!
# The contact test on the five examples and all 308 sample cuts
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

local instance : Decidable (Intersect (cut₆ A₆) P₅ Q₆) :=
  decideIntersect context_scale (by decide +kernel)

theorem context_contact : ¬ Intersect (cut₆ A₆) P₅ Q₆ :=
  by decide +kernel

local instance : Decidable (Intersect (cut₆ A₇) P₅ Q₇) :=
  decideIntersect twice_scale (by decide +kernel)

theorem twice_contact : Intersect (cut₆ A₇) P₅ Q₇ :=
  by decide +kernel

local instance : Decidable (Intersect pair.frame (strongProof pair.left) (strongProof pair.right)) :=
  decideIntersect identity_scale (by decide +kernel)

theorem identity_contact : Intersect pair.frame (strongProof pair.left) (strongProof pair.right) :=
  by decide +kernel

local instance : Decidable (Intersect gap.frame (strongProof gap.left) (strongProof gap.right)) :=
  decideIntersect gap_scale (by decide +kernel)

theorem gap_contact : Intersect gap.frame (strongProof gap.left) (strongProof gap.right) :=
  by decide +kernel

local instance : Decidable (Intersect lost.frame (strongProof lost.left) (strongProof lost.right)) :=
  decideIntersect lost_scale (by decide +kernel)

theorem lost_contact : ¬ Intersect lost.frame (strongProof lost.left) (strongProof lost.right) :=
  by decide +kernel

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {X : Image.Annals Γ} {Y : Image.Annals Δ} {f : Frame Γ Δ Ω i j A}

lemma partly_iff (g : Input f)
    (one : ∀ Y' Z, Compound.Reduce f X Y Y' → Compound.Reduce f X Y Z → Y'.toData.Iso Z.toData) :
    (¬ Exact f X Y ∧ Intersect f X Y) ↔
      (Contact f X Y ∧ ∃ Z, EliminateEarly f X Y Z ∧ ¬ Compound.Reduce f X Y Z) := by
  rw [← exact_iff g,← intersect_iff g]
  constructor
  · rintro ⟨b,k⟩
    refine ⟨k,?_⟩
    obtain ⟨W,e,t⟩ := k
    by_contra h
    apply b
    intro Z
    exact ⟨fun a => by_contra fun r => h ⟨Z,a,r⟩,
      fun m => (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _) (one W Z t m)).mp e⟩
  · rintro ⟨k,Z,e,t⟩
    exact ⟨fun a => t ((a Z).mp e),k⟩

theorem sample_contact : sample.length = 308 ∧ ∀ k ∈ sample, ∃ c : k.Cut,
    let X := strongProof c.left
    let Y := strongProof c.right
    (Exact c.frame X Y ↔ k.Agree) ∧
      ((¬ Exact c.frame X Y ∧ Intersect c.frame X Y) ↔ k.Partly) ∧
      (¬ Intersect c.frame X Y ↔ k.Apart) := by
  refine ⟨sample_counts.1,fun k m => ?_⟩
  obtain ⟨c,a⟩ := sample_agreement.2 k m
  obtain ⟨_,one⟩ := sample_one k m
  have g := small_input (sample_small k m c) c.frame (rest_incomp m c)
  refine ⟨c,a,?_,?_⟩
  · exact (partly_iff g one).trans ⟨fun p => ⟨c,p⟩,fun ⟨_,p⟩ => p⟩
  · rw [← intersect_iff g]
    exact ⟨fun h => ⟨c,fun Z e t => h ⟨Z,e,t⟩⟩,fun ⟨_,h⟩ ⟨Z,e,t⟩ => h Z e t⟩

theorem small_contact (s : Small X Y i j A) (f : Frame Γ Δ Ω i j A)
    (o : Perm.Incomp Ω) :
    ∃ k ∈ sample, k.A = A ∧ (Exact f X Y ↔ k.Agree) ∧
      ((¬ Exact f X Y ∧ Intersect f X Y) ↔ k.Partly) ∧ (¬ Intersect f X Y ↔ k.Apart) := by
  obtain ⟨k,m,e,_,a,b,d⟩ := small_verdict s f o
  have g := small_input s f o
  obtain ⟨W,_,unique⟩ := small_single s f o
  refine ⟨k,m,e,(exact_iff g).symm.trans a,?_,?_⟩
  · refine (partly_iff g ?_).trans b
    exact fun U V u v => Image.iso_trans (unique U u) (Image.iso_symm (unique V v))
  · rw [← intersect_iff g,← d]
    exact ⟨fun h Z u t => h ⟨Z,u,t⟩,fun h ⟨Z,u,t⟩ => h Z u t⟩

end PWS.LKStar.G12.Probes
