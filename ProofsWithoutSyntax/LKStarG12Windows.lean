import ProofsWithoutSyntax.LKStarG12Timing

/-!
# Independent tests at roots and rectangular separation
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

/-- A test is one set of allowed expansion labels per root. Names of
signed leaves are natural numbers. Distinct roots may constrain the same
name. There is no proof, graph or pairing requirement on an assignment. -/
abbrev Window := List (Set Slot)

def Within (U : Window) (l : Rows) := List.Forall₂ (fun A x => x ∈ A) U l

abbrev Spectrum := Window → Window → Prop

/-- A positive rectangle on which a condition holds uniformly. -/
def Forces (F : Spectrum) (K : Rows → Rows → Prop) : Prop :=
  ∃ U V, F U V ∧ ∀ a b, Within U a → Within V b → K a b

/-- Test an ordinary relation on label assignments by pulling the
independent constraints back along that relation. -/
def Meets (K : Rows → Rows → Prop) (U V : Window) : Prop :=
  ∃ a b, K a b ∧ Within U a ∧ Within V b

def exactWindow (l : Rows) : Window := l.map fun x => {x}

lemma within_exact (l m : Rows) : Within (exactWindow l) m ↔ m = l := by
  unfold Within exactWindow
  induction l generalizing m with
  | nil => cases m <;> simp
  | cons a l ih =>
    cases m with
    | nil => simp
    | cons b m =>
      rw [List.map_cons,List.forall₂_cons,ih,List.cons.injEq]
      rfl

/-- In this proof only, the positive rectangles are the ones meeting R. -/
def Represents (F : Spectrum) (R : Rows → Rows → Prop) : Prop :=
  ∀ U V, F U V ↔ Meets R U V

variable {F : Spectrum} {R K : Rows → Rows → Prop} {a b : Rows}

lemma force_of_exact (h : F (exactWindow a) (exactWindow b)) (g : K a b) :
    Forces F K := by
  refine ⟨_,_,h,fun l m i j => ?_⟩
  rwa [(within_exact _ _).mp i,(within_exact _ _).mp j]

theorem Represents.forces (h : Represents F R) :
    Forces F K ↔ ∃ a b, R a b ∧ K a b := by
  constructor
  · rintro ⟨U,V,m,t⟩
    obtain ⟨a,b,g,i,j⟩ := (h _ _).mp m
    exact ⟨_,_,g,t a b i j⟩
  · rintro ⟨a,b,g,i⟩
    exact force_of_exact ((h _ _).mpr ⟨_,_,g,(within_exact _ _).mpr rfl,
      (within_exact _ _).mpr rfl⟩) i

abbrev Matrix := Slot → Rows → Slot → Rows → Spectrum

end PWS.LKStar.G12.Probes
