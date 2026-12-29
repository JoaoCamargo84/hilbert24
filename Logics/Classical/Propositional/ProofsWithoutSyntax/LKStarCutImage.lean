import ProofsWithoutSyntax.LKStarCutCounts

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Closure of all three images, including the Mix-free fragments -/

variable {Γ : ASeq} {k l : ℕ}

def StrongAt (X : Annals Γ) (k : ℕ) :=
  ∃ (t : Perm.PT) (p : Perm.Proves t Γ),
    MixFree.mixes t = k ∧ X.toData.Iso (strongProof p).toData

def Strong (X : Annals Γ) :=
  ∃ (t : Perm.PT) (p : Perm.Proves t Γ), X.toData.Iso (strongProof p).toData

def WeakImage (X : Annals Γ) :=
  ∃ (t : Weak.WPT) (p : Weak.WProves t Γ), X.toData.Iso (Weak.toCombinatorialProof p).toData

def WeakFree (X : Annals Γ) :=
  ∃ (t : Weak.WPT) (p : Weak.WProves t Γ),
    MixFree.wMixes t = 0 ∧ X.toData.Iso (Weak.toCombinatorialProof p).toData

def FullImage (X : Annals Γ) :=
  ∃ (t : Weak.Full.FPT) (p : Weak.Full.FProves t Γ) (o : t.Ordinary),
    X.toData.Iso (Weak.Full.toCombinatorialProof p o).toData

def FullFree (X : Annals Γ) :=
  ∃ (t : Weak.Full.FPT) (p : Weak.Full.FProves t Γ) (o : t.Ordinary),
    Weak.Full.fMixes t = 0 ∧ X.toData.Iso (Weak.Full.toCombinatorialProof p o).toData

theorem StrongAt.data {X : Annals Γ} (e : StrongAt X k) :
    Covers X ∧ JoinOK X ∧ Nat.card X.W = 2 * (1 + joins X + k) := by
  obtain ⟨t,p,m,i⟩ := e
  exact (strong_image_mixes_iff p.2.2 X k).mp ⟨t,p,m,i⟩

lemma strong_live (e : Strong L.X) : Nonempty L.Hit := by
  obtain ⟨t,p,i⟩ := e
  exact covers_hit ((strong_image_iff p.2.2 L.X).mp ⟨t,p,i⟩).1

private lemma arithmetic {x y z a b m k l : ℕ}
    (e : z + 2 * m = x + m * y) (u : x = 2 * (1 + a + k)) (v : y = 2 * (1 + b + l)) :
    z = 2 * (1 + (a + m * b) + (k + m * l)) := by
  rw [u,v,Nat.mul_left_comm m 2,Nat.mul_add m,Nat.mul_add m,Nat.mul_one] at e
  omega

theorem compose_mixes_iff (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (a : StrongAt L.X k) (b : StrongAt R.X l) (n : ℕ) :
    StrongAt (compose h ok) n ↔ n = k + L.mult * l := by
  obtain ⟨x,y,u⟩ := a.data
  obtain ⟨v,w,t⟩ := b.data
  have q := arithmetic (compose_card h ok) u t
  rw [← compose_joins h ok y w] at q
  refine ⟨fun m => ?_,fun m => (strong_image_mixes_iff hi _ _).mpr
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
  obtain ⟨v,hv,_,w⟩ := (compose_mixes_iff h ok hi (k:=MixFree.mixes t) (l:=MixFree.mixes u)
    ⟨t,p,rfl,i⟩ ⟨u,q,rfl,j⟩ _).mpr rfl
  exact ⟨v,hv,w⟩

theorem compose_strong_free (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (a : StrongAt L.X 0) (b : StrongAt R.X 0) : StrongAt (compose h ok) 0 :=
  (compose_mixes_iff h ok hi a b 0).mpr (by simp)

lemma WeakImage.join {X : Annals Γ} (e : WeakImage X) : JoinOK X := by
  obtain ⟨t,p,i⟩ := e
  exact (joinOK_iff_of_iso i).mpr (weak_test p)

lemma FullImage.weak {X : Annals Γ} (e : FullImage X) : WeakImage X := by
  obtain ⟨t,p,o,i⟩ := e
  exact ⟨_,(Weak.Full.normalForm_spec p o).1,i⟩

lemma WeakFree.data {X : Annals Γ} (e : WeakFree X) :
    JoinOK X ∧ (HasConj Γ ∨ Nat.card X.W = 2) := by
  obtain ⟨t,p,m,i⟩ := e
  exact ⟨WeakImage.join ⟨t,p,i⟩,or_iff_not_imp_left.mpr (fun d => two_vertices p d m i)⟩

lemma Frame.finite (h : Frame L R Ω) (a : (rootsOf L.Γ).Finite) (b : (rootsOf R.Γ).Finite) :
    (rootsOf Ω).Finite :=
  (a.union b).subset (fun _ m => (h.cover m).imp And.right And.right)

theorem compose_weak (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (hf : (rootsOf Ω).Finite) (a : WeakImage L.X) (b : WeakImage R.X) :
    WeakImage (compose h ok) :=
  (weak_image_iff hi hf _).mpr (compose_joinOK h ok a.join b.join)

theorem compose_full (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (hf : (rootsOf Ω).Finite) (a : FullImage L.X) (b : FullImage R.X) :
    FullImage (compose h ok) :=
  (full_image_iff hi hf _).mpr (compose_joinOK h ok a.weak.join b.weak.join)

theorem compose_weak_free (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (hf : (rootsOf Ω).Finite) (a : WeakFree L.X) (b : WeakFree R.X) :
    WeakFree (compose h ok) := by
  refine (weak_image_mixfree_iff hi hf _).mpr ⟨compose_joinOK h ok a.data.1 b.data.1,?_⟩
  rcases a.data.2 with m|l
  · exact .inl (h.left_conj m)
  rcases b.data.2 with n|r
  · exact .inl (h.swap.left_conj n)
  exact .inr (compose_two h ok l r)

theorem compose_full_free (h : Frame L R Ω) (ok : Allowed L R) (hi : Perm.Incomp Ω)
    (hf : (rootsOf Ω).Finite) (a : FullFree L.X) (b : FullFree R.X) :
    FullFree (compose h ok) :=
  (full_weak_mixfree _).mpr (compose_weak_free h ok hi hf
    ((full_weak_mixfree _).mp a) ((full_weak_mixfree _).mp b))

end PWS.LKStar.Atomic
