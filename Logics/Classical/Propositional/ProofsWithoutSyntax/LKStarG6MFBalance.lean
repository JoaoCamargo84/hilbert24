import ProofsWithoutSyntax.LKStarG6MFMass

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image
open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (WPT WProves WGood)

variable {V W ι κ : Type} {Γ : ASeq} {A B : Formula} {x y z : Addr}
  {G : SimpleGraph V} {P Q : V → Path → Prop} {D S : Set V}
  {N : NetAt ι} {t : PT} {p : WPT} {X Y : Annals Γ}

/-! ## Exact Mix counts over the original Annals target -/

/-- Comparison with the actual core, even if some roots were restored
by weakening. -/
theorem joins_core (hp : WProves p Γ) :
    joins (Weak.toCombinatorialProof hp) = total (coreNet p) := by
  apply finsum_congr
  intro z
  change ((Γ z).map (fun A => localJoins (Weak.source hp.gc.good) A
    (row (Weak.tip hp.gc) z))).getD 0 = mass (coreNet p z)
  cases e : coreNet p z with
  | some a =>
    have r := piece_at_core hp e
    rw [core_types hp e,← r.eq]
    exact count_extract r.piece
  | none =>
    cases Γ z with
    | none => rfl
    | some A =>
      apply localJoins_empty
      intro u m
      exact ((core_decode hp).live z).mpr ⟨u,hit_row.mp m⟩ e

lemma annals_card (i : X.toData.Iso Y.toData) : Nat.card X.W = Nat.card Y.W := by
  obtain ⟨e,_⟩ := i
  exact Nat.card_congr e

theorem weak_balance (hp : WProves p Γ) (i : X.toData.Iso (Weak.toCombinatorialProof hp).toData) :
    Nat.card X.W = 2 * (1 + joins X + MixFree.coreMixes p) := by
  rw [annals_card i,joins_iso i,joins_core hp]
  change Nat.card ((Weak.gc p).Wire × Bool) =
    2 * (1 + total (Perm.annotate (Weak.core p) (Weak.gcWire p).symm) +
    MixFree.mixes (Weak.core p))
  rw [Nat.card_prod, Nat.card_congr (Weak.gcWire p), wire_balance (Weak.core_proves hp.good).1
    (Weak.gcWire p).symm, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

theorem strong_balance (h : Perm.Proves t Γ) (i : X.toData.Iso (strongProof h).toData) :
    Nat.card X.W = 2 * (1 + joins X + MixFree.mixes t) := by
  have m := weak_balance (strong_proves h) i
  rwa [MixFree.coreMixes,core_strong h.1] at m

theorem strong_image_mixes_iff (hi : Perm.Incomp Γ) (X : Annals Γ) (k : ℕ) :
    (∃ (t : Perm.PT) (ht : Perm.Proves t Γ),
       MixFree.mixes t = k ∧ X.toData.Iso (strongProof ht).toData) ↔
    Covers X ∧ JoinOK X ∧ Nat.card X.W = 2 * (1 + joins X + k) := by
  constructor
  · rintro ⟨t,h,rfl,i⟩
    have b := (strong_image_iff hi X).mp ⟨t,h,i⟩
    exact ⟨b.1,b.2,strong_balance h i⟩
  · rintro ⟨c,j,m⟩
    obtain ⟨t,h,i⟩ := (strong_image_iff hi X).mpr ⟨c,j⟩
    have b := strong_balance h i
    exact ⟨t,h,by omega,i⟩

variable {Δ : Seq}

theorem list_balance {X : Listed Δ} {p : Deriv Δ}
    (i : X.toData.Iso (toCombinatorialProof p).toData) :
    Nat.card X.W = 2 * (1 + joins (address X) + MixFree.derivMixes p) := by
  have a := strong_balance (X := address X) (erase_proves p)
    (iso_trans ((address_iso_iff _ _).mpr i) (erase_data p))
  rw [MixFree.mixes_erase] at a
  exact a

theorem list_image_mixes_iff (X : Listed Δ) (k : ℕ) :
    (∃ p : Deriv Δ, MixFree.derivMixes p = k ∧
       X.toData.Iso (toCombinatorialProof p).toData) ↔
    ListCovers X ∧ ListJoinOK X ∧ Nat.card X.W = 2 * (1 + joins (address X) + k) := by
  constructor
  · rintro ⟨p,rfl,i⟩
    have b := (list_image_iff X).mp ⟨p,i⟩
    exact ⟨b.1,b.2,list_balance i⟩
  · rintro ⟨c,j,m⟩
    obtain ⟨p,i⟩ := (list_image_iff X).mpr ⟨c,j⟩
    have b := list_balance i
    exact ⟨p,by omega,i⟩

theorem strong_image_mixfree_iff (hi : Perm.Incomp Γ) (X : Annals Γ) :
    (∃ (t : PT) (ht : Perm.Proves t Γ),
      MixFree.mixes t = 0 ∧ X.toData.Iso (strongProof ht).toData) ↔
    Covers X ∧ JoinOK X ∧ Nat.card X.W = 2 * (1 + joins X) :=
  strong_image_mixes_iff hi X 0

theorem list_image_mixfree_iff (X : Listed Δ) :
    (∃ p : Deriv Δ, MixFree.derivMixes p = 0 ∧
      X.toData.Iso (toCombinatorialProof p).toData) ↔
    ListCovers X ∧ ListJoinOK X ∧ Nat.card X.W = 2 * (1 + joins (address X)) :=
  list_image_mixes_iff X 0

end PWS.LKStar.Image
