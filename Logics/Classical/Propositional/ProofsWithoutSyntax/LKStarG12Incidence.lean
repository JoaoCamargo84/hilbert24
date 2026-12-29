import ProofsWithoutSyntax.LKStarG12Strands

/-!
# Static tests on selections of input paths
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A B : Formula}

/-- One term has a demand with no witness among the other admissible
terms. The target is just the external context and a frontier of
subformulas of the input formula. -/
def Defect (T : Table κ) (Γ : ASeq) (w : Word κ) (x : Strand κ) : Prop :=
  ∃ b y, (raw Γ).Adj (x.site T b) y ∧
    ∀ z, Strand.fits T w z → ∀ d, x.near T b z d = true → (raw Γ).Adj (z.site T d) y

def Covered (T : Table κ) (Γ : ASeq) (w : Word κ) : Prop :=
  ∀ x, Strand.fits T w x → ¬ Defect T Γ w x

/-- The underlying order is a linear extension of ancestry in the
cut formula, with one sign at each leaf. The additional entries rank
excluded terms. A rank must be justified by a missing neighbour among
the terms not excluded at smaller ranks. With `full` the exclusions
are exhaustive before every formula node. No graph is carried by a word. -/
inductive Ranked (T : Table κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool) :
    Word κ → ASeq → Finset Addr → Prop where
  | nil : Ranked T Ω c A full [] (Function.update Ω c (some (conj A A.dual))) {c}
  | omitPath {w Γ K} {x : Strand κ} :
      Ranked T Ω c A full w Γ K → Strand.fits T w x → Defect T Γ w x →
      Ranked T Ω c A full (.veto x :: w) Γ K
  | branch {w Γ K z o D E} :
      Ranked T Ω c A full w Γ K → z ∈ K →
      Γ z = some (conj (cond o (conj D E) (disj D E)) (cond o (disj D.dual E.dual)
        (conj D.dual E.dual))) → (full = true → Covered T Γ w) →
      Ranked T Ω c A full (.fork z o :: w)
        (split Γ z (conj D D.dual) (conj E E.dual))
        (insert (0::z) (insert (1::z) (K.erase z)))
  | leaf {w Γ K z a s} (b : Bool) :
      Ranked T Ω c A full w Γ K → z ∈ K →
      Γ z = some (conj (lit a s) (lit a (!s))) → (full = true → Covered T Γ w) →
      Ranked T Ω c A full (.point z (cond b (!s) s) :: w) (Function.update Γ z none) (K.erase z)

def Complete (T : Table κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool) (w : Word κ) :
    Prop := Ranked T Ω c A full w Ω ∅ ∧ Covered T Ω w

abbrev Language (T : Table κ) (w : Word κ) := {x // Strand.fits T w x}

/-- A bijection on input terms preserving the unary and binary tests. -/
def Match (T : Table κ) (w v : Word κ) : Prop :=
  ∃ e : Language T w ≃ Language T v,
    (∀ x b, (e x).val.site T b = x.val.site T b) ∧
    ∀ x b y d, (e x).val.near T b (e y).val d = x.val.near T b y.val d

/-- Every admissible ranking has a saturated ranking with the same
incidence tests on paths. Both quantifiers are on words over the inputs. -/
def Saturates (T : Table κ) (Ω : ASeq) (c : Addr) (A : Formula) : Prop :=
  ∀ w, Complete T Ω c A false w → ∃ v, Complete T Ω c A true v ∧ Match T w v

end PWS.LKStar.G12.Fibres
