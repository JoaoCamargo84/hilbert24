import ProofsWithoutSyntax.LKStarG12PathTerms

/-!
# Evaluating a demand on the ends of admissible terms
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A : Formula}
  {T : Table κ} {w v : Word κ} {x y : Strand κ} {S : List κ}

def neighbours (Γ : ASeq) (l : Loc) : List Loc :=
  match Γ l.1 with
  | none => []
  | some D =>
    if l.2 ∈ spots D then
      ((spots D).filter (meet D l.2)).map (l.1,·)
    else []

lemma mem_neighbours {l m : Loc} : m ∈ neighbours Γ l ↔ (raw Γ).Adj l m := by
  unfold neighbours
  cases e : Γ l.1 with
  | none =>
    refine iff_of_false List.not_mem_nil ?_
    rintro ⟨_,_,h,_⟩
    rw [e] at h
    contradiction
  | some D =>
    rw [raw_at e]
    dsimp only
    split
    next p =>
      rw [List.mem_map]
      constructor
      · rintro ⟨r,z,rfl⟩
        obtain ⟨a,b⟩ := List.mem_filter.mp z
        exact ⟨rfl,(meet_iff (mem_spots.mp p) (mem_spots.mp a)).mpr b⟩
      · rintro ⟨eq,r⟩
        have s := (cross_spots r).2
        exact ⟨m.2,List.mem_filter.mpr
          ⟨mem_spots.mpr s,(meet_iff (mem_spots.mp p) s).mp r⟩,Prod.ext eq rfl⟩
    next p =>
      exact iff_of_false List.not_mem_nil (fun h => p (mem_spots.mpr (cross_spots h.2).1))

def deficient (T : Table κ) (Γ : ASeq) (L : List (Strand κ)) (x : Strand κ) : Bool :=
  decide (∃ b, ∃ y ∈ neighbours Γ (x.site T b), ∀ z ∈ L, ∀ d,
    x.near T b z d = true → y ∈ neighbours Γ (z.site T d))

lemma deficient_iff (all : ∀ i, i ∈ S) :
    deficient T Γ (terms T S w) x = true ↔ Defect T Γ w x := by
  simp only [deficient,decide_eq_true_eq,mem_neighbours,mem_terms all,Defect]

/-- The input terms which can be excluded at this rank. -/
def defects (T : Table κ) (S : List κ) (Γ : ASeq) (w : Word κ) : List (Strand κ) :=
  let L := terms T S w
  L.filter (deficient T Γ L)

lemma mem_defects (all : ∀ i, i ∈ S) :
    x ∈ defects T S Γ w ↔ Strand.fits T w x ∧ Defect T Γ w x := by
  simp only [defects,List.mem_filter,deficient_iff all,mem_terms all]

lemma empty_defects (all : ∀ i, i ∈ S) :
    (defects T S Γ w).isEmpty = true ↔ Covered T Γ w := by
  rw [List.isEmpty_iff]
  constructor
  · intro e x a b
    have m := (mem_defects (T:=T) (Γ:=Γ) (w:=w) all).mpr ⟨a,b⟩
    rw [e] at m
    contradiction
  · intro k
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    obtain ⟨a,b⟩ := (mem_defects all).mp m
    exact k _ a b

end PWS.LKStar.G12.Fibres
