import ProofsWithoutSyntax.LKStarG12TimingWords

/-!
# The input criterion for arbitrary collection
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {c i j : Addr} {A : Formula} {f : Compound.Frame Γ Δ Ω i j A}
  {P : Image.Annals Γ} {Q : Image.Annals Δ}

open Image (Annals)

/-- The locations and incidence of the original signed links. -/
def indices (P : Annals Γ) : Table (ofAnnals P).ι where
  loc := (ofAnnals P).loc
  adj u v := decide ((ofAnnals P).C.Adj u v)

lemma indices_spec (P : Annals Γ) : (ofAnnals P).Shows (indices P) :=
  ⟨Equiv.refl _,fun _ _ => (decide_eq_true_iff).symm,fun _ => rfl⟩

/-- The address c simply names the root of the tree of subformulas.
Only its freshness matters. `Table.encode` places the original port paths
under the two sides of c. -/
def Timing (_f : Compound.Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ) : Prop :=
  ∀ c, Clear Ω c → Saturates ((indices P).encode (indices Q) i j c) Ω c A

theorem timing_iff (h : {z | Ω z ≠ none}.Finite) :
    Insensitive f P Q ↔ Timing f P Q := by
  constructor
  · intro a c k
    exact (saturates_iff k ((indices_spec P).encode (indices_spec Q) f k)).mp a
  · intro a
    obtain ⟨c,k⟩ := exists_clear h
    exact (saturates_iff k ((indices_spec P).encode (indices_spec Q) f k)).mpr (a c k)

/-- Any concrete numbering can be used in the decision test. -/
theorem numbering {κ : Type} [DecidableEq κ] {T : Table κ} (h : {z | Ω z ≠ none}.Finite)
    (d : Clear Ω c) (a : ((ofAnnals P).encode (ofAnnals Q) f d).Shows T) :
    Timing f P Q ↔ Saturates T Ω c A :=
  (timing_iff h).symm.trans (saturates_iff d a)

end PWS.LKStar.G12.Fibres
