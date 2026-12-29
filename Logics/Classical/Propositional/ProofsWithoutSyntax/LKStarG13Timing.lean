import ProofsWithoutSyntax.LKStarG13Rankings
import ProofsWithoutSyntax.LKStarG12A6
import ProofsWithoutSyntax.LKStarG11CutTime

/-!
# G13 E4: does the time of collection matter?

`e4` is the criterion of G12 a6 without any hypothesis, for all Annals proofs and all cut formulas.
`e4_invariant` says that isomorphic inputs give the same answer. `decideTiming` computes the answer
from the tables of the two inputs, and every input has a table (`has_table`). The earlier theorems
about unused ports and literals are the cases `e4_unused`, `e4_one` and `e4_literal`.
-/

namespace PWS.LKStar.G13

open PWS.LKStar.Formula Hughes Hughes.Linking
open PWS.LKStar.G12 (Insensitive)
open PWS.LKStar.G12.Fibres
open Perm (Addr ASeq)
open Image (Annals)

variable {Γ Δ Ω : ASeq} {c i j : Addr} {A : Formula} {f : Compound.Frame Γ Δ Ω i j A}
  {P P' : Annals Γ} {Q Q' : Annals Δ}

/-- **E4.** No hypothesis on the inputs, the cut formula or the target is needed. If no address is
clear, there is no result and nothing to test. -/
theorem e4 (f : Compound.Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ) :
    Insensitive f P Q ↔ Timing f P Q := by
  classical
  have at_ (c) (k : Clear Ω c) :
      Insensitive f P Q ↔ Saturates ((indices P).encode (indices Q) i j c) Ω c A :=
    saturates_iff k ((indices_spec P).encode (indices_spec Q) f k)
  constructor
  · exact fun a c k => (at_ c k).mp a
  · intro a
    by_cases h : ∃ c, Clear Ω c
    · obtain ⟨c,k⟩ := h
      exact (at_ c k).mpr (a c k)
    · exact fun Z => iff_of_false (fun ⟨c,k,_⟩ => h ⟨c,k⟩) (fun ⟨c,k,_⟩ => h ⟨c,k⟩)

/-- Isomorphic inputs get the same answer. -/
theorem e4_invariant (x : P.toData.Iso P'.toData) (y : Q.toData.Iso Q'.toData) :
    Timing f P Q ↔ Timing f P' Q' := by
  rw [← e4 f P Q,← e4 f P' Q']
  exact forall_congr' fun Z => iff_congr (eliminate_congr x y (Image.iso_refl _))
    (eliminateEarly_congr x y (Image.iso_refl _))

/-! ## The decision -/

/-- An address beside the listed roots. -/
def aside (l : List Addr) : Addr := [(l.map List.sum).sum + 1]

lemma aside_clear {l : List Addr} (h : ∀ z, Ω z ≠ none → z ∈ l) : Clear Ω (aside l) := by
  intro z n ⟨p,e⟩
  have a : z.sum ≤ (l.map List.sum).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (h z n))
  have b : (aside l).sum ≤ z.sum := by rw [← e,List.sum_append]; exact Nat.le_add_left _ _
  simp only [aside,List.sum_cons,List.sum_nil] at b
  omega

/-- Every input has a table with rows numbered by an initial segment of ℕ. -/
theorem has_table (P : Annals Γ) : ∃ (n : ℕ) (T : Table (Fin n)), (ofAnnals P).Shows T := by
  classical
  let e := (Fintype.equivFin (ofAnnals P).ι).symm
  exact ⟨_,⟨fun u => (ofAnnals P).loc (e u.1,u.2),
    fun u v => decide ((ofAnnals P).C.Adj (e u.1,u.2) (e v.1,v.2))⟩,e,
    fun _ _ => (decide_eq_true_iff).symm,fun _ => rfl⟩

/-- The rows of both tables. -/
def rows (n m : ℕ) : List (Fin n ⊕ Fin m) :=
  (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

lemma rows_all {n m : ℕ} : ∀ k, k ∈ rows n m := by
  rintro (k|k) <;> simp [rows]

lemma timing_table {n m : ℕ} {T : Table (Fin n)} {U : Table (Fin m)}
    (hP : (ofAnnals P).Shows T) (hQ : (ofAnnals Q).Shows U) (k : Clear Ω c) :
    Saturates (T.encode U i j c) Ω c A ↔ Timing f P Q := by
  rw [← e4]
  exact (saturates_iff k (hP.encode hQ f k)).symm

/-- **The criterion is decided from finite data**: the tables of the inputs, the two ports, the cut
formula and the remaining roots. -/
def decideTiming {n m : ℕ} (T : Table (Fin n)) (U : Table (Fin m)) (roots : List Addr)
    (hP : (ofAnnals P).Shows T) (hQ : (ofAnnals Q).Shows U)
    (h : ∀ z, Ω z ≠ none → z ∈ roots) : Decidable (Timing f P Q) :=
  haveI := decideSaturates (T:=T.encode U i j (aside roots)) (A:=A) rows_all (aside_clear h)
  decidable_of_iff _ (timing_table (f:=f) hP hQ (aside_clear h))

/-! ## The earlier theorems as cases -/

/-- `time_unused`: the time never matters if no input uses the cut formula. -/
theorem e4_unused (p : ¬ Meets P i) (q : ¬ Meets Q j) : Timing f P Q :=
  (e4 f P Q).mp fun Z => time_unused p q Z

/-- `time_one`: it always matters if exactly one does. -/
theorem e4_one (fin : {z | Ω z ≠ none}.Finite) (n : ¬ (Meets P i ↔ Meets Q j)) :
    ¬ Timing f P Q := fun t =>
  let ⟨_,k⟩ := exists_clear fin
  n (time_needs k ((e4 f P Q).mpr t))

/-- `timing_iff`: at a literal the use of the ports decides. -/
theorem e4_literal {a : ℕ} {s : Bool} {f : Compound.Frame Γ Δ Ω i j (lit a s)}
    (fin : {z | Ω z ≠ none}.Finite) : Timing f P Q ↔ (Meets P i ↔ Meets Q j) :=
  let ⟨_,k⟩ := exists_clear fin
  (e4 f P Q).symm.trans (Hughes.timing_iff k)

end PWS.LKStar.G13
