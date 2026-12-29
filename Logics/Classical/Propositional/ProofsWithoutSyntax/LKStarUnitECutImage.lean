import ProofsWithoutSyntax.LKStarUnitECutCounts

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Image (HasConj HasTensor FiniteRoots Realizable FullRealizable
  MixFreeRealizable FullMixFreeRealizable)
open Ports (flip)
open PWS.LKStar.Atomic (pull Copies many)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## The images

WeakImage is LK\*W with contraction of literals and tensors. WideImage
adds contraction of ⊤, and has the same graphs as ordinary full LK. -/

variable {Γ : ASeq} {k l : ℕ}

def StrongAt (X : Annals Γ) (k : ℕ) :=
  ∃ t, @Perm.Proves wide t Γ ∧ Wide.mixes t = k ∧ Wide.Realizes t X
def Strong (X : Annals Γ) := ∃ t, @Perm.Proves wide t Γ ∧ Wide.Realizes t X
def WideImage (X : Annals Γ) := @Realizable Γ wide X
def WideFree (X : Annals Γ) := @MixFreeRealizable Γ wide X
def WeakImage (X : Annals Γ) := @Realizable Γ narrow X
def WeakFree (X : Annals Γ) := @MixFreeRealizable Γ narrow X
def FullImage (X : Annals Γ) := FullRealizable X
def FullFree (X : Annals Γ) := FullMixFreeRealizable X

theorem wide_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    WideImage X ↔ JoinOK X :=
  (Structural.Image.full_iff_wide X).symm.trans (Structural.Image.full_image_iff hi hf X)

theorem weak_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    WeakImage X ↔ JoinOK X ∧ UnitOK X := Structural.Image.weak_image_iff hi hf X

theorem full_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    FullImage X ↔ JoinOK X := Structural.Image.full_image_iff hi hf X

theorem wideFree_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    WideFree X ↔ JoinOK X ∧ (HasConj Γ ∨ pairs X + singles X = 1) :=
  (Structural.Image.full_weak_mixfree X).symm.trans
    (Structural.Image.full_image_mixfree_iff hi hf X)

theorem fullFree_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    FullFree X ↔ JoinOK X ∧ (HasConj Γ ∨ pairs X + singles X = 1) :=
  Structural.Image.full_image_mixfree_iff hi hf X

theorem weakFree_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    WeakFree X ↔ (JoinOK X ∧ UnitOK X) ∧ (HasConj Γ ∨ pairs X + singles X = 1) :=
  Structural.Image.weak_image_mixfree_iff hi hf X

/-! ## Closure of the images, including the Mix-free fragments -/

theorem StrongAt.data {X : Annals Γ} (e : StrongAt X k) :
    Covers X ∧ JoinOK X ∧ pairs X + singles X = 1 + joins X + k := by
  obtain ⟨t,p,m,i⟩ := e
  exact (Wide.strong_image_mixes_iff p.2.2 X k).mp ⟨t,p,m,i⟩

lemma strong_live (e : Strong L.X) : Nonempty L.Hit := by
  obtain ⟨t,p,i⟩ := e
  exact covers_hit ((Wide.strong_image_iff p.2.2 L.X).mp ⟨t,p,i⟩).1

private lemma arithmetic {x y z a b m k l : ℕ}
    (e : z + m = x + m * y) (u : x = 1 + a + k) (v : y = 1 + b + l) :
    z = 1 + (a + m * b) + (k + m * l) := by
  rw [u,v,Nat.mul_add m,Nat.mul_add m,Nat.mul_one] at e
  omega

/-- The exact Mix count of a strong output. It counts all colours, so a
singleton contributes to it exactly as a pair does. -/
theorem compose_mixes_iff (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (a : StrongAt L.X k) (b : StrongAt R.X l) (n : ℕ) :
    StrongAt (compose h ok) n ↔ n = k + L.mult * l := by
  obtain ⟨x,y,u⟩ := a.data
  obtain ⟨v,w,t⟩ := b.data
  have q := arithmetic (compose_colours h ok) u t
  rw [← compose_joins h ok y w] at q
  refine ⟨fun m => ?_,fun m => (Wide.strong_image_mixes_iff hi _ _).mpr
    ⟨compose_covers h ok x v,compose_joinOK h ok y w,m.symm ▸ q⟩⟩
  have e := m.data.2.2
  omega

theorem swap_mixes_iff (h : Frame L R Ω) (ok : Allowed R L) (hi : Perm.Incomp Ω)
    (a : StrongAt L.X k) (b : StrongAt R.X l) (n : ℕ) :
    StrongAt (compose h.swap ok) n ↔ n = l + R.mult * k :=
  compose_mixes_iff h.swap ok hi b a n

theorem compose_strong (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (a : Strong L.X) (b : Strong R.X) : Strong (compose h ok) := by
  obtain ⟨t,p,i⟩ := a
  obtain ⟨u,q,j⟩ := b
  obtain ⟨v,hv,_,w⟩ := (compose_mixes_iff h ok hi (k:=Wide.mixes t) (l:=Wide.mixes u)
    ⟨t,p,rfl,i⟩ ⟨u,q,rfl,j⟩ _).mpr rfl
  exact ⟨v,hv,w⟩

theorem compose_strong_free (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (a : StrongAt L.X 0) (b : StrongAt R.X 0) : StrongAt (compose h ok) 0 :=
  (compose_mixes_iff h ok hi a b 0).mpr (by simp)

lemma WideImage.join {X : Annals Γ} (e : WideImage X) : JoinOK X :=
  (Structural.Image.necessary (pol:=wide) e).1

lemma WeakImage.join {X : Annals Γ} (e : WeakImage X) : JoinOK X :=
  (Structural.Image.necessary (pol:=narrow) e).1

lemma WeakImage.unit {X : Annals Γ} (e : WeakImage X) : UnitOK X :=
  (Structural.Image.necessary (pol:=narrow) e).2 rfl

lemma FullImage.wide {X : Annals Γ} (e : FullImage X) : WideImage X :=
  (Structural.Image.full_iff_wide X).mp e

lemma FullImage.join {X : Annals Γ} (e : FullImage X) : JoinOK X := e.wide.join

lemma FullFree.data {X : Annals Γ} (e : FullFree X) :
    JoinOK X ∧ (HasConj Γ ∨ pairs X + singles X = 1) := by
  have a := (Structural.Image.full_weak_mixfree X).mp e
  obtain ⟨r,c⟩ := (@Structural.Image.mixfree_iff Γ wide X).mp a
  exact ⟨WideImage.join r,c⟩

lemma Frame.finite (h : Frame L R Ω) (a : FiniteRoots L.Γ) (b : FiniteRoots R.Γ) :
    FiniteRoots Ω :=
  (a.union b).subset (fun _ m => (h.cover m).imp And.right And.right)

theorem compose_full (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (hf : FiniteRoots Ω) (a : FullImage L.X) (b : FullImage R.X) :
    FullImage (compose h ok) :=
  (full_iff hi hf _).mpr (compose_joinOK h ok a.join b.join)

theorem compose_full_free (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (hf : FiniteRoots Ω) (a : FullFree L.X) (b : FullFree R.X) :
    FullFree (compose h ok) := by
  refine (fullFree_iff hi hf _).mpr ⟨compose_joinOK h ok a.data.1 b.data.1,?_⟩
  rcases a.data.2 with m|l
  · exact .inl (h.left_conj m)
  rcases b.data.2 with n|r
  · exact .inl (h.swap.left_conj n)
  exact .inr (compose_one h ok l r)

/-! ## When no contraction of a constant is needed

If the left port is hit at most once, no singleton is duplicated and the
literal cut stays inside LK\*W as well. A second hit may leave LK\*W. -/

lemma left_unique {u v : Ends L R} {x : L.T} (n : L.d.name x.1 = none)
    (a : leftRel L R u x) (b : leftRel L R v x) : u = v := by
  have old_of {w : Ends L R} (e : leftRel L R w x) : ∃ i s, w = old i s ∧ x = (i.val,s) := by
    rcases w with ⟨i|⟨i,j⟩,s⟩
    · exact ⟨i,s,rfl,(Sum.inl.inj e).symm⟩
    · unfold leftRel proj at e
      dsimp only at e
      split at e
      · cases Sum.inl.inj e
        exact (Option.some_ne_none _ ((Port.hit_name i).symm.trans n)).elim
      · cases e
  obtain ⟨i,s,rfl,rfl⟩ := old_of a
  obtain ⟨j,t,rfl,h⟩ := old_of b
  obtain ⟨p,rfl⟩ := Prod.mk.inj h
  obtain rfl := Subtype.ext p
  rfl

lemma right_unique {i : L.Hit} {u v : Ends L R} {x : R.T}
    (a : rightRel L R i u x) (b : rightRel L R i v x) : u = v :=
  (proj_right a).2.trans (proj_right b).2.symm

theorem compose_unitOK (h : Frame L R Ω) (ok : Allowed L R) (one : L.mult ≤ 1)
    (l : UnitOK L.X) (r : UnitOK R.X) : UnitOK (compose h ok) := by
  rw [(signOut h ok).unitOK_iff,signOut_C]
  intro z A m
  rcases h.cover (z:=z) (by simp [m]) with ⟨n,k⟩|⟨n,k⟩
  · have a := (h.left n k).symm.trans m
    rw [h.left_row ok n k]
    exact copies_units (left_copies h ok n) (L.d.table a) (L.d.unitOK_iff.mp l z A a)
      (fun _ _ _ e a b => left_unique e a b)
  · have a := (h.right n k).symm.trans m
    rw [h.right_row ok n k]
    have sub : Subsingleton L.Hit := Fintype.card_le_one_iff_subsingleton.mp
      (by rwa [Port.mult,Nat.card_eq_fintype_card] at one)
    rcases isEmpty_or_nonempty L.Hit with e|⟨⟨i⟩⟩
    · apply UnitsOK.empty
      rintro x ⟨s,j,_⟩
      exact e.elim j
    · refine UnitsOK.mono (copies_units (right_copies n i) (R.d.table a)
        (R.d.unitOK_iff.mp r z A a) (fun _ _ _ _ a b => right_unique a b)) ?_
      rintro x s ⟨j,_,q⟩
      exact Subsingleton.elim j i ▸ q

theorem compose_weak (h : Frame L R Ω) (ok : Allowed L R) (one : L.mult ≤ 1)
    (hi : Perm.Incomp Ω) (hf : FiniteRoots Ω) (a : WeakImage L.X) (b : WeakImage R.X) :
    WeakImage (compose h ok) :=
  (weak_iff hi hf _).mpr ⟨compose_joinOK h ok a.join b.join,compose_unitOK h ok one a.unit b.unit⟩

end PWS.LKStar.Units.Structural.Atomic
