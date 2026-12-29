import ProofsWithoutSyntax.LKStarG12PathLevels

/-!
# Certifying exhaustive lists of words
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A : Formula}
  {T : Table κ} {w v : Word κ} {x y : Strand κ} {S : List κ}
  {K : Finset Addr} {d : Addr} {full : Bool}
  {n m : ℕ} {u : Note κ}

open Note

/-- An empty level certifies exhaustiveness. It gives a checkable bound
for evaluation and never enters the statement of the criterion. -/
def Exhausted (T : Table κ) (S : List κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool)
    (n : ℕ) := (level T S Ω c A full n).isEmpty = true

lemma exhausted_more (e : Exhausted T S Ω c A full n) (q : n ≤ m) :
    Exhausted T S Ω c A full m := by
  induction q with
  | refl => exact e
  | step _ ih =>
    unfold Exhausted at ih ⊢
    rw [level,List.isEmpty_iff.mp ih]
    rfl

def finished (T : Table κ) (S : List κ) (u : Note κ) : Bool :=
  u.roots.isEmpty && (defects T S u.labels u.word).isEmpty

def words (T : Table κ) (S : List κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool)
    (n : ℕ) : List (Word κ) :=
  ((List.range n).flatMap fun m =>
    (level T S Ω c A full m).filter (finished T S)).map Note.word

lemma mem_words (all : ∀ i, i ∈ S) (h : Clear Ω c) (e : Exhausted T S Ω c A full n) :
    w ∈ words T S Ω c A full n ↔ Complete T Ω c A full w := by
  simp only [words,List.mem_map,List.mem_flatMap,List.mem_range,List.mem_filter,finished,
    Bool.and_eq_true,empty_defects all]
  simp only [List.isEmpty_iff]
  constructor
  · rintro ⟨p,⟨m,_,l,k,b⟩,rfl⟩
    have r : Ranked T Ω c A full p.word p.labels p.roots.toFinset := (at_level all h l).1
    have cov := b
    rw [k,List.toFinset_nil] at r
    have eq : p.labels = Ω := funext fun z => (r.front h).2 z (Finset.notMem_empty _)
    rw [eq] at r cov
    exact ⟨r,cov⟩
  · rintro ⟨r,cov⟩
    obtain ⟨p,l,a,b,k⟩ := reaches_level all r
    have lt : w.length < n := by
      by_contra g
      have z := List.isEmpty_iff.mp (exhausted_more e (not_lt.mp g))
      rw [z] at l
      contradiction
    have nil : p.roots = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z m
      have mm := List.mem_toFinset.mpr m
      rw [k] at mm
      contradiction
    exact ⟨p,⟨w.length,lt,l,nil,by rwa [a,b]⟩,a⟩

end PWS.LKStar.G12.Fibres
