import ProofsWithoutSyntax.LKStarHughesHalf0
import ProofsWithoutSyntax.LKStarHughesHalf1

/-!
# Early collection and G8b on the sample

The number of cuts of the sample for which garbage collection before every step has all, some
or none of the results of G8b.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes.Sample

/-- The sample consists of 308 cuts between Mix-free proofs. In 264 of them garbage collection
before every step has exactly the results of G8b. In 12 it has results of G8b and others, and
in 32 it has no result of G8b. -/
theorem sample_counts : sample.length = 308 ∧ (∀ k ∈ sample, k.Cut) ∧
    sample.countP (fun k => k.Agree) = 264 ∧ sample.countP (fun k => k.Partly) = 12 ∧
      sample.countP (fun k => k.Apart) = 32 :=
  have h := listed_tally.append mirrored_tally
  ⟨by decide +kernel,h.cut,h.agree,h.partly,h.apart⟩

/-- At every cut of the sample G8b has at most one result, up to isomorphism. -/
theorem sample_one : ∀ k ∈ sample, k.One := (listed_tally.append mirrored_tally).one

end PWS.LKStar.Hughes.Sample
