import ProofsWithoutSyntax.LKStarG11CutCensus

/-!
# At every cut of the sample the time of collection matters

At a cut where early collection agrees with G8b its results are Mix-free, and all late results
need Mix. At the other 44 cuts the lists of results are compared.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open Image (Annals strongProof)
open Atomic (StrongAt)

/-- Late collection has a result that early collection does not have. -/
def Trial.Timed (k : Trial) : Prop := ∃ c : k.Cut, ∃ Z, Late c Z ∧ ¬ Early c Z

namespace Eval

/-- Some entry of l has a number of links that is not in m. -/
def fewer (l m : List (ℕ × ℕ)) : Bool :=
  someOf (fun a => cond (someOf (fun b => Nat.beq a.1 b.1) m) false true) l

def clocked (k : Trial) : Bool :=
  Option.rec false (fun v => cond (cond v.1 (cond v.2 false true) false) true
    (Option.rec false (fun l => Option.rec false (fun m => fewer l m) (listing hub k))
      (listing (fun _ T => T) k))) (verdict k)

end Eval

open Eval

lemma lists_fewer {Ω : Perm.ASeq} {Rel Rel' : Annals Ω → Prop} {l m : List (ℕ × ℕ)}
    (h : Lists Rel l) (h' : Lists Rel' m) (d : fewer l m = true) : ∃ Z, Rel Z ∧ ¬ Rel' Z := by
  obtain ⟨a,ma,d₂⟩ := (someOf_eq _ _).mp d
  clear d
  obtain ⟨Zs,-,all,two⟩ := h
  obtain ⟨Z,z,e⟩ : ∃ Z ∈ Zs, Fintype.card (ofAnnals Z).ι = a.1 := by
    clear all d₂
    induction two with
    | nil => cases ma
    | cons h _ ih =>
      rcases List.mem_cons.mp ma with rfl|m
      · exact ⟨_,List.mem_cons_self ..,h.1⟩
      · obtain ⟨Z,z,e⟩ := ih m
        exact ⟨Z,List.mem_cons_of_mem _ z,e⟩
  refine ⟨Z,(all Z).mpr ⟨Z,z,Image.iso_refl _⟩,fun q => ?_⟩
  obtain ⟨b,mb,e',_⟩ := h'.entry q
  have : someOf (fun b => Nat.beq a.1 b.1) m = true :=
    (someOf_eq _ _).mpr ⟨b,mb,beq_iff.mpr (e.symm.trans e')⟩
  rw [this] at d₂
  cases d₂

lemma clocked_spec {k : Trial} (h : clocked k = true)
    (late : ∃ c : k.Cut, ∀ Z, Trial.Late c Z → ¬ Trial.Large c Z) : k.Timed := by
  unfold clocked at h
  cases v : verdict k with
  | none => rw [v] at h; cases h
  | some w =>
    rw [v] at h
    have rest (h : Option.rec (motive:=fun _ => Bool) false (fun l => Option.rec
        (motive:=fun _ => Bool) false (fun m => fewer l m) (listing hub k))
          (listing (fun _ T => T) k) = true) : k.Timed := by
      cases a : listing (fun _ T => T) k with
      | none => rw [a] at h; cases h
      | some l =>
        cases b : listing hub k with
        | none => rw [a,b] at h; cases h
        | some m =>
          rw [a,b] at h
          obtain ⟨c,x⟩ := Trial.late_lists a
          obtain ⟨_,y⟩ := Trial.early_lists b
          exact ⟨c,lists_fewer x y h⟩
    obtain ⟨_|_,_|_⟩ := w
    · exact rest h
    · exact rest h
    · obtain ⟨_,a⟩ := Trial.agree v
      obtain ⟨c,l⟩ := late
      obtain ⟨Z,z⟩ := eliminateLate_total c.frame c.fin (strongProof c.left) (strongProof c.right)
      exact ⟨c,Z,z,fun e => l Z z ((a Z).mp e)⟩
    · exact rest h

namespace Sample

lemma listed_clocked : every clocked listed = true := by decide +kernel

lemma mirrored_clocked : every clocked mirrored = true := by decide +kernel

/-- The time of garbage collection matters at each of the 308 cuts. -/
theorem sample_timed : ∀ k ∈ sample, k.Timed := by
  have a := listed_clocked
  have b := mirrored_clocked
  rw [every_eq] at a b
  exact fun k m => clocked_spec ((List.mem_append.mp m).elim (a k) (b k)) (late_never k m)

end Sample

end PWS.LKStar.Hughes
