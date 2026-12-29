import ProofsWithoutSyntax.LKStarG11CutCensusL0
import ProofsWithoutSyntax.LKStarG11CutCensusL1
import ProofsWithoutSyntax.LKStarG11CutCensusM0
import ProofsWithoutSyntax.LKStarG11CutCensusM1

/-!
# All results of Hughes's procedure on the 308 cuts of the sample

Early collection has 332 results, and 24 of them need a Mix rule. Late collection has 736, and
all of them need one. This includes the eight cuts that a search bounded by 32 links left open.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open Image (Annals strongProof)
open Atomic (StrongAt)

/-- Add the results of G8b over many cuts. -/
def Eval.poll (L : List Trial) : Option (ℕ × ℕ) :=
  List.rec (some (0,0)) (fun k _ r => Option.rec none (fun s =>
    Option.rec none (fun l => some (Eval.tot l s)) (Eval.unique k)) r) L

namespace Sample

lemma listed_soon : Classes (fun _ c => Trial.Early c) listed 166 12 := by
  have h := (((Classes.nil.pieces (L:=listed) (i:=0) listed_early0).pieces listed_early1).pieces
    listed_early2).pieces listed_early3
  rwa [List.take_of_length_le (by decide +kernel)] at h

lemma mirrored_soon : Classes (fun _ c => Trial.Early c) mirrored 166 12 := by
  have h := (((Classes.nil.pieces (L:=mirrored) (i:=0) mirrored_early0).pieces
    mirrored_early1).pieces mirrored_early2).pieces mirrored_early3
  rwa [List.take_of_length_le (by decide +kernel)] at h

lemma listed_late : Classes (fun _ c => Trial.Late c) listed 368 368 := by
  have h := (((((((Classes.nil.pieces (L:=listed) (i:=0) listed_late0).pieces
    listed_late1).pieces listed_late2).pieces listed_late3).pieces listed_long0).pieces
      listed_long1).pieces listed_long2).pieces listed_long3
  rwa [List.take_of_length_le (by decide +kernel)] at h

lemma mirrored_late : Classes (fun _ c => Trial.Late c) mirrored 368 368 := by
  have h := (((((((Classes.nil.pieces (L:=mirrored) (i:=0) mirrored_late0).pieces
    mirrored_late1).pieces mirrored_late2).pieces mirrored_late3).pieces mirrored_long0).pieces
      mirrored_long1).pieces mirrored_long2).pieces mirrored_long3
  rwa [List.take_of_length_le (by decide +kernel)] at h

/-- Early collection has 332 results at the 308 cuts, and 24 of them need a Mix rule. -/
theorem early_results : Classes (fun _ c => Trial.Early c) sample 332 24 :=
  listed_soon.append mirrored_soon

/-- Late collection has 736 results at the 308 cuts, and all of them need a Mix rule. -/
theorem late_results : Classes (fun _ c => Trial.Late c) sample 736 736 :=
  listed_late.append mirrored_late

end Sample

lemma counts_full {ls : List (List (ℕ × ℕ))}
    (h : (ls.map fun l => l.countP fun x => 0 < x.2).sum = (ls.map List.length).sum) :
    ∀ l ∈ ls, ∀ x ∈ l, 0 < x.2 := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons] at h
    have a : l.countP (fun x => 0 < x.2) ≤ l.length := List.countP_le_length
    have b : (ls.map fun l => l.countP fun x => 0 < x.2).sum ≤ (ls.map List.length).sum :=
      List.sum_le_sum fun _ _ => List.countP_le_length
    have e : l.countP (fun x => 0 < x.2) = l.length := by omega
    refine List.forall_mem_cons.mpr ⟨fun x m => ?_,ih (by omega)⟩
    simpa using List.countP_eq_length.mp e x m

/-- If all classes need a Mix rule, then no result is Mix-free. -/
lemma Classes.never {Rel : ∀ k : Trial, k.Cut → Annals k.rest → Prop} {L : List Trial} {n : ℕ}
    (h : Classes Rel L n n) : ∀ k ∈ L, ∃ c : k.Cut, ∀ Z, Rel k c Z → ¬ StrongAt Z 0 := by
  obtain ⟨ls,all,a,b⟩ := h
  have pos := counts_full (b.trans a.symm)
  intro k m
  clear a b
  induction all with
  | nil => cases m
  | cons r _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨c,h⟩ := r
      refine ⟨c,fun Z z s => ?_⟩
      obtain ⟨x,m,_,e⟩ := h.entry z
      have := pos _ (List.mem_cons_self ..) x m
      have := (e 0).mp s
      omega
    · exact ih (fun l u => pos l (List.mem_cons_of_mem _ u)) m

namespace Sample

/-- G8b has one result at each of the 308 cuts, and none needs a Mix rule. -/
theorem large_results : Classes (fun _ c => Trial.Large c) sample 308 0 := by
  have h (L : List Trial) (n : ℕ × ℕ) (e : Eval.poll L = some n) :
      Classes (fun _ c => Trial.Large c) L n.1 n.2 := by
    induction L generalizing n with
    | nil => cases e; exact .nil
    | cons k L ih =>
      change Option.rec (motive:=fun _ => Option (ℕ × ℕ)) none (fun s =>
        Option.rec (motive:=fun _ => Option (ℕ × ℕ)) none (fun l => some (Eval.tot l s))
          (Eval.unique k)) (Eval.poll L) = some n at e
      cases a : Eval.poll L with
      | none => rw [a] at e; cases e
      | some s =>
        cases b : Eval.unique k with
        | none => rw [a,b] at e; cases e
        | some l =>
          rw [a,b] at e
          cases e
          obtain ⟨ls,u,v,w⟩ := ih s a
          rw [Eval.tot_eq]
          exact ⟨l :: ls,.cons (Trial.large_index b) u,by simp [v],by simp [w]⟩
  exact (h listed (154,0) (by decide +kernel)).append (h mirrored (154,0) (by decide +kernel))

/-- Late collection has no result of G8b at any of the 308 cuts. -/
theorem late_never : ∀ k ∈ sample, ∃ c : k.Cut, ∀ Z, Trial.Late c Z → ¬ Trial.Large c Z := by
  intro k m
  obtain ⟨c,h⟩ := late_results.never k m
  obtain ⟨ls,all,-,b⟩ := large_results
  have zero : ∀ l ∈ ls, ∀ x ∈ l, x.2 = 0 := by
    intro l u x v
    have := List.sum_eq_zero_iff.mp b _ (List.mem_map_of_mem u)
    simpa using List.countP_eq_zero.mp this x v
  refine ⟨c,fun Z z l => h Z z ?_⟩
  clear b h
  revert m zero
  generalize sample = L at all
  induction all with
  | nil => exact fun m => (List.not_mem_nil m).elim
  | cons r _ ih =>
    intro m zero
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨_,g⟩ := r
      obtain ⟨x,u,_,e⟩ := g.entry l
      exact (e 0).mpr (zero _ (List.mem_cons_self ..) x u).symm
    · exact ih m fun l u => zero l (List.mem_cons_of_mem _ u)

end Sample

end PWS.LKStar.Hughes
