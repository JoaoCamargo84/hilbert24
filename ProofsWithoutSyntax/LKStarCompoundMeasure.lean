import ProofsWithoutSyntax.LKStarCompoundImage

noncomputable section
open scoped Classical

namespace PWS.LKStar.Compound

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val NetAt)

/-! ## Numeric and coverage checks directly on slots -/

variable {Γ : ASeq} {X : Annals Γ} {N : NetAt ℕ} {zs : List Addr} {l : Rows}

def weight (l : Rows) := ((l.map Cell.val).map mass).sum
def AllLive (l : Rows) := ∀ x ∈ l, x.val ≠ none

lemma Layout.vertices (d : Layout zs l N) (n : zs.Nodup) (u : Token ℕ) :
    Used N u ↔ u ∈ ends l := by
  rw [← (d.active_enum n).bag,d.active_live]; rfl

theorem View.card (v : View X zs l) (n : zs.Nodup) (s : Sound l) :
    Nat.card X.W = (ends l).card := by
  obtain ⟨_,N,d,e,_⟩ := v
  let j : Vertices N ≃ ↥(ends l).toFinset :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun u => by simpa using d.vertices n u)
  rw [← Nat.card_congr e,Nat.card_congr j,Nat.card_eq_fintype_card,Fintype.card_coe,
    Multiset.toFinset_card_of_nodup s.nd]

lemma Layout.total (d : Layout zs l N) (n : zs.Nodup) : Image.total N = weight l := by
  unfold Image.total weight
  rw [← d.slots,List.map_map,← List.sum_toFinset _ n]
  apply finsum_eq_sum_of_support_subset
  intro z h
  by_contra g
  apply h
  change mass (N z) = 0
  rw [d.off z (by simpa using g)]; rfl

theorem View.joins (v : View X zs l) (a : Perm.Incomp Γ) (e : Enumerates Γ zs) (s : Sound l) :
    Image.joins X = weight l := by
  obtain ⟨t,N,d,pic⟩ := v
  obtain ⟨_,r⟩ := d.ready e.1 (d.incomp t a) s
  obtain ⟨u,f,h,i,b,_⟩ := sequentialize_at r
  have sub (z) : u.concl z = none ∨ u.concl z = Γ z := by
    rw [h.2.1,targetOf]
    cases m : N z with
    | none => exact .inl rfl
    | some v => exact .inr (d.sub t m).symm
  obtain ⟨p,hp,k⟩ := restore_core a (finite_of_enum e) h.1 sub
  have eq := pic.iso (b ▸ picture_core hp k i)
  rw [joins_iso eq,joins_core hp,← d.total e.1,← b]
  have w := wire_balance h.1 f
  subst u
  have g := wire_balance (Weak.core_proves hp.good).1 (Weak.gcWire p).symm
  unfold coreNet
  omega

lemma Picture.hit (v : Picture X N) (z : Addr) :
    (∃ x, (X.h x).z = z) ↔ N z ≠ none := by
  obtain ⟨e,_,_,k⟩ := v
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨g,a,_⟩ := (k u _ _).mpr ⟨rfl,rfl⟩
    intro n
    simp [Perm.E,n] at a
  · intro h
    obtain ⟨v,b⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨u,h⟩ := extract_nonempty v.1 v.2
    obtain ⟨s,g⟩ := mem_support.mp h
    let w : Vertices N := ⟨u,used_iff.mpr ⟨z,v,b,h⟩⟩
    exact ⟨e w,((k w z s).mp ⟨graph v,by rw [Perm.E,b]; rfl,g⟩).1⟩

theorem View.covered (v : View X zs l) (e : Enumerates Γ zs) : Covers X ↔ AllLive l := by
  obtain ⟨_,N,d,h⟩ := v
  have a : Covers X ↔ none ∉ zs.map N := by
    simp only [Covers,h.hit,← e.2,List.mem_map,not_exists,not_and]
  rw [a,d.slots]
  simp [AllLive]

end PWS.LKStar.Compound
