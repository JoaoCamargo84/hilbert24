import ProofsWithoutSyntax.LKStarUnitImageMass
import ProofsWithoutSyntax.LKStarUnitImageStrong

/-! G7c. Count one representative per colour. A singleton has label 1,
and each pair has exactly one positive representative by axiomaticity. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit hit_recs recs Represents Legal localJoins Piece)
open Weak (Edge Record)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {A : Formula}
  {N : NetAt ι} {a : Val ι} {u v : Token ι} {s : Path}


noncomputable section
open scoped Classical

def countLabel (X : Annals Γ) (f : Atom ℕ → Prop) : ℕ :=
  {x | f (X.h x).label}.ncard

def pairs (X : Annals Γ) := countLabel X (fun l => ∃ a, l = .pos a)
def singles (X : Annals Γ) := countLabel X (fun l => l = .one)

theorem countLabel_iso (i : X.toData.Iso Y.toData) (f : Atom ℕ → Prop) :
    countLabel X f = countLabel Y f := by
  obtain ⟨e,_,_,c⟩ := i
  let g : X.W ≃ Y.W := e
  have p (x : X.W) : Y.h (g x) = X.h x := c x
  refine Set.ncard_congr (fun x _ => g x) ?_ (fun _ _ _ _ k => g.injective k) ?_
  · intro x h
    change f (Y.h (g x)).label
    rwa [p]
  · intro y h
    obtain ⟨x,rfl⟩ := g.surjective y
    change f (Y.h (g x)).label at h
    rw [p] at h
    exact ⟨x,h,rfl⟩

theorem pairs_iso (i : X.toData.Iso Y.toData) : pairs X = pairs Y := countLabel_iso i _
theorem singles_iso (i : X.toData.Iso Y.toData) : singles X = singles Y := countLabel_iso i _

theorem Signing.card (d : Signing X ι) : pairs X + singles X = Nat.card ι := by
  let P := {x | ∃ a, (X.h x).label = .pos a}
  let S := {x | (X.h x).label = .one}
  have dis : Disjoint P S := by
    apply Set.disjoint_left.mpr
    rintro x ⟨n,h⟩ (k : (X.h x).label = .one)
    cases h.symm.trans k
  have eq (x) : x ∈ P ∪ S ↔ (d.e x).2 = false := by
    have m := (d.live _).mp (Set.mem_range_self (f := d.e) x)
    change (∃ a, (X.h x).label = .pos a) ∨ (X.h x).label = .one ↔ _
    rw [d.label]
    cases n : d.name (d.e x).1 <;> cases b : (d.e x).2 <;>
      simp [unitLabel,n,b,hasEnd] at m ⊢
  change P.ncard + S.ncard = _
  rw [← Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _),← Set.ncard_univ]
  refine Set.ncard_congr (fun x _ => (d.e x).1) (fun _ _ => trivial) ?_ ?_
  · intro x y hx hy h
    exact d.e.injective (Prod.ext h (((eq _).mp hx).trans ((eq _).mp hy).symm))
  · intro i _
    obtain ⟨x,k⟩ := d.representative i
    exact ⟨x,(eq x).mpr (congrArg Prod.snd k),congrArg Prod.fst k⟩

theorem colour_count (X : Annals Γ) :
    pairs X + singles X = Nat.card (Quotient X.colouring) := by
  obtain ⟨d⟩ := signing X
  exact d.card

theorem Decodes.joins_eq [Finite ι] {d : Signing X ι} (r : Decodes d N) :
    joins X = total N := by
  apply finsum_congr
  intro z
  cases e : N z with
  | none =>
    have eq : Γ z = none := by rw [← r.target,targetOf,e]; rfl
    rw [eq]
    rfl
  | some a =>
    rw [r.type e]
    change localJoins X.C (shape a.1) (row X.h z) = _
    rw [(d.transfer z).count,← (r.exactAt e).eq]
    exact count_extract (r.exactAt e).piece

variable {t : PT}

theorem strong_balance (ht : Perm.Proves t Γ) (h : Realizes t X) :
    pairs X + singles X = 1 + joins X + Perm.mixes t := by
  obtain ⟨ι,d,f,r⟩ := (realizes_iff ht).mp h
  have := wires_finite t
  have := Finite.of_surjective _ f.surjective
  rw [d.card,← Nat.card_congr f,wire_balance ht.1 f,r.joins_eq]

theorem strong_image_mixes_iff (hi : Perm.Incomp Γ) (X : Annals Γ) (k : ℕ) :
    (∃ t, Perm.Proves t Γ ∧ Perm.mixes t = k ∧ Realizes t X) ↔
    Covers X ∧ JoinOK X ∧ UnitOK X ∧ pairs X + singles X = 1 + joins X + k := by
  constructor
  · rintro ⟨t,h,rfl,r⟩
    obtain ⟨c,j,u⟩ := (strong_image_iff hi X).mp ⟨t,h,r⟩
    exact ⟨c,j,u,strong_balance h r⟩
  · rintro ⟨c,j,u,k⟩
    obtain ⟨t,h,r⟩ := (strong_image_iff hi X).mpr ⟨c,j,u⟩
    have b := strong_balance h r
    exact ⟨t,h,by omega,r⟩

theorem strong_image_mixfree_iff (hi : Perm.Incomp Γ) (X : Annals Γ) :
    (∃ t, Perm.Proves t Γ ∧ Perm.mixes t = 0 ∧ Realizes t X) ↔
    Covers X ∧ JoinOK X ∧ UnitOK X ∧ pairs X + singles X = 1 + joins X :=
  strong_image_mixes_iff hi X 0

theorem strong_mixes_unique {u : PT} (ht : Perm.Proves t Γ) (rt : Realizes t X)
    (hu : Perm.Proves u Γ) (ru : Realizes u X) : Perm.mixes t = Perm.mixes u :=
  Nat.add_left_cancel ((strong_balance ht rt).symm.trans (strong_balance hu ru))

end

end PWS.LKStar.Units.Image
