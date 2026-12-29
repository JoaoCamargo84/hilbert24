import ProofsWithoutSyntax.LKStarAgreementEarly0
import ProofsWithoutSyntax.LKStarAgreementEarly1
import ProofsWithoutSyntax.LKStarAgreementLate2
import ProofsWithoutSyntax.LKStarAgreementLate3
import ProofsWithoutSyntax.LKStarAgreementLong
import ProofsWithoutSyntax.LKStarAgreementOnce

/-!
# The numbers of results at the cuts of the sample

Early collection has 332 results at the 308 cuts, and 24 of them need a Mix rule. Late
collection has 736 results, which all need one. The results of G8b need none. So late collection
has no result of G8b at any of these cuts.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals strongProof)
open Perm (Addr ASeq PT)
open Atomic (StrongAt)

namespace Eval

/-- The results of G8b. -/
def bigs (k : Trial) : Option (List (ℕ × ℕ)) :=
  Option.rec none (fun s => Option.rec none (fun C => survey (remain 1 2 s.1 s.2) [C])
    (target k.A s.1 s.2 (remain 1 2 s.1 s.2) (table k.x) (table k.y)
      (join 128 1 2 (table k.x) (table k.y)))) (setting k)

lemma bigs_spec {k : Trial} {l : List (ℕ × ℕ)} (h : bigs k = some l) :
    ∃ c : k.Cut, Lists (Trial.Large c) l := by
  unfold bigs at h
  cases i : setting k with
  | none => rw [i] at h; cases h
  | some s =>
    rw [i] at h
    obtain ⟨c,s,bx,by_⟩ := setting_spec (G:=s.1) (H:=s.2) i
    exact ⟨c,s.large_lists (strong_shows c.left bx) (strong_shows c.right by_)
      (strong_free c.left bx) (strong_free c.right by_) h⟩

end Eval

namespace Sample

open Eval

/-- Early collection has 332 results at the 308 cuts, and 24 of them need a Mix rule. -/
theorem early_counts : Census (fun k c => Trial.Early (k:=k) c) sample 332 24 :=
  listed_early.append mirrored_early

/-- The cuts of the sample whose runs were finished in G8h. -/
def short : List Trial := listed.take 150 ++ mirrored.take 150

lemma short_long : sample.Perm (short ++ long) := by
  have a := List.take_append_drop 150 listed
  have b := List.take_append_drop 150 mirrored
  unfold sample short long
  conv_lhs => rw [← a,← b]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  rw [← List.append_assoc,← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

lemma short_length : short.length = 300 ∧ long.length = 8 := by decide +kernel

/-- Late collection has 672 results at the 300 shorter cuts. All need a Mix rule. -/
theorem late_short : Census (fun k c => Trial.Late (k:=k) c) short 672 672 :=
  (listed_lower.take listed_upper).append (mirrored_lower.take mirrored_upper)

/-- It has 64 results at the other 8 cuts. They need between 7 and 239 Mix rules. -/
theorem late_long : Census (fun k c => Trial.Late (k:=k) c) long 64 64 := by
  have h := long_late
  have n : long.length = 8 := short_length.2
  refine ⟨long.map fun _ => [(8,7),(12,11),(24,23),(36,35),(48,47),(84,83),(192,191),(240,239)],
    ?_,?_,?_⟩
  · generalize long = L at h
    clear n
    induction L with
    | nil => exact .nil
    | cons k L ih =>
      exact .cons (h k (List.mem_cons_self ..)) (ih fun q m => h q (List.mem_cons_of_mem _ m))
  · simp [n]
  · simp [n]

/-- Every result of G8b at a cut of the sample is Mix-free. -/
theorem large_free : ∀ k ∈ sample, ∀ (c : k.Cut) Z, Trial.Large c Z → StrongAt Z 0 := by
  have h : every (fun k => Option.rec false (fun l => every (fun n : ℕ × ℕ => Nat.beq n.2 0) l)
      (bigs k)) sample = true := by decide +kernel
  intro k m c Z z
  have := (every_eq _ _).mp h k m
  cases e : bigs k with
  | none => rw [e] at this; cases this
  | some l =>
    rw [e] at this
    obtain ⟨_,L⟩ := bigs_spec e
    obtain ⟨n,o,_,q⟩ := L.entry z
    exact (q 0).mpr (beq_iff.mp ((every_eq _ _).mp this n o)).symm

/-- At all 308 cuts every result with late collection needs a Mix rule, and none is a result of
G8b. -/
theorem late_apart : ∀ k ∈ sample, ∀ (c : k.Cut) Z, Trial.Late c Z →
    ¬ StrongAt Z 0 ∧ ¬ Trial.Large c Z := by
  intro k m c Z z
  have mix : ¬ StrongAt Z 0 := by
    rcases List.mem_append.mp (short_long.mem_iff.mp m) with n|n
    · obtain ⟨_,h⟩ := late_short.mix k n
      exact h Z z
    · obtain ⟨_,h⟩ := late_long.mix k n
      exact h Z z
  exact ⟨mix,fun l => mix (large_free k m c Z l)⟩

end Sample

end PWS.LKStar.Hughes
