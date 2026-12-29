import ProofsWithoutSyntax.LKStarUnitImageReject
import ProofsWithoutSyntax.LKStarUnitImageRules
import ProofsWithoutSyntax.LKStarUnitExample

/-! Positive G7c controls, including the two proof classes of G7. -/

namespace PWS.LKStar.Units.Image.Examples

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Deriv
open PWS.LKStar.Units.Examples (P Q)
open PWS.LKStar.Image (iso_refl)

def Profile {Δ : Seq} (p : Deriv Δ) (a b j k : ℕ) : Prop :=
  let X := toCombinatorialProof p
  ListCovers X ∧ ListJoinOK X ∧ ListUnitOK X ∧
    pairs (address X) = a ∧ singles (address X) = b ∧ joins (address X) = j ∧
    Perm.derivMixes p = k ∧
    ∀ q : Deriv Δ, X.toData.Iso (toCombinatorialProof q).toData → Perm.derivMixes q = k

lemma profile {Δ : Seq} (p : Deriv Δ) {a b j k : ℕ}
    (m : nullaries p = a + b) (s : Fintype.card {w : p.Wire // p.varOf w = none} = b)
    (h : tensorsIn p = j) (l : Perm.derivMixes p = k) : Profile p a b j k := by
  have r := iso_refl (toCombinatorialProof p).toData
  obtain ⟨c,d,e⟩ := (list_image_iff _).mp ⟨p,r⟩
  obtain ⟨w,f⟩ := rule_counts (p := p) (X := toCombinatorialProof p) r
  have b := (singles_eq p).trans s
  exact ⟨c,d,e,by omega,b,f.trans h,l,
    fun q i => (list_mixes_unique (X := toCombinatorialProof p) (p := q) (q := p) i r).trans l⟩

def twice : Deriv [tensorTop] :=
  ctr .tensor (mix (and one one) (and one one))

theorem disjoint_edges : Profile twice 0 4 2 1 :=
  profile _ rfl (by decide) rfl rfl

theorem distinct_roots : Profile (mix one one) 0 2 0 1 :=
  profile _ rfl (by decide) rfl rfl

theorem omitted_zero : Profile (or₀ bot one) 0 1 0 0 :=
  profile _ rfl (by decide) rfl rfl

theorem first_profile : Profile P 2 2 2 1 :=
  profile _ rfl (by decide) rfl rfl

theorem second_profile : Profile Q 2 1 1 1 :=
  profile _ rfl (by decide) rfl rfl

end PWS.LKStar.Units.Image.Examples
