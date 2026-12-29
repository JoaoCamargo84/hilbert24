import ProofsWithoutSyntax.LKStarUnitDEliminate

/-! Ordinary Mix-free realization. When the whole target is tensor-free,
a proof without Mix has just one wire, which may have one or two ends. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (PT ASeq Addr)
open PWS.LKStar.Units.Structural.Weak (WPT WProves WGood)
open PWS.LKStar.Units.Image (Annals Site target target_here Signing Matches row
  JoinOK UnitOK Covers pairs singles shape UnitsOK)
open PWS.LKStar.Image (hit Test)
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable {ι κ : Type} {Γ Δ : ASeq} {X Y : Annals Γ} {t : PT} {p : WPT}
  {z : Addr} {A : Formula} {u v : Token ι} {s : Path}

open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
variable [pol : Policy]

lemma wires_bound (p : WPT) : MixFree.wMixes p + 1 ≤ Nat.card p.Wire := by
  induction p with
  | one | ax => exact le_of_eq (Nat.card_unique (α := Unit)).symm
  | un _ _ _ ih | wk _ _ _ ih => exact ih
  | mix a b i j | and _ a b i j =>
    simp only [MixFree.wMixes,WPT.Wire,Nat.card_sum]
    omega

theorem colours (h : WProves p Γ) (i : X.toData.Iso (Weak.toCombinatorialProof h).toData) :
    pairs X + singles X = Nat.card (Weak.gc p).Wire := by
  obtain ⟨d,m⟩ := matched_trace h.gc (Weak.closed_gc h.good) (Equiv.refl _)
  obtain ⟨k,_⟩ := along_iso i m
  exact k.card

def MixFreeRealizable (X : Annals Γ) : Prop :=
  ∃ (p : WPT) (hp : WProves p Γ), MixFree.wMixes p = 0 ∧
    X.toData.Iso (Weak.toCombinatorialProof hp).toData

theorem mixfree_iff (X : Annals Γ) :
    MixFreeRealizable X ↔ Realizable X ∧ (HasConj Γ ∨ pairs X + singles X = 1) := by
  constructor
  · rintro ⟨p,h,m,i⟩
    refine ⟨⟨p,h,i⟩,or_iff_not_imp_left.mpr fun n => ?_⟩
    have w := single_wire h.1 (by rw [h.2.1]; exact n) m
    obtain ⟨j,_⟩ := Weak.corollaryA'' h.good
    have u := Nat.card_le_card_of_injective j j.injective
    rw [colours h i]
    have b := wires_bound (Weak.gc p)
    omega
  rintro ⟨⟨p,h,i⟩,d|c⟩
  · obtain ⟨q,g,m,k⟩ := eliminate_mixes h d
    exact ⟨q,g,m,iso_trans i k⟩
  rw [colours h i] at c
  have b := wires_bound (Weak.gc p)
  exact ⟨_,h.gc,by omega,iso_trans i ((Weak.annalsIso_iff_excEq h h.gc).mpr
    (.rel _ _ (.gc h.good)))⟩

end PWS.LKStar.Units.Structural.Image

namespace PWS.LKStar.Units.Structural.Image
open PWS.LKStar.Units.Structural.Perm (ASeq)
open PWS.LKStar.Units.Structural.Weak (WPT WProves)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK pairs singles)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
variable {Γ : ASeq}

theorem weak_image_mixfree_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    @MixFreeRealizable Γ narrow X ↔
      (JoinOK X ∧ UnitOK X) ∧ (HasConj Γ ∨ pairs X + singles X = 1) := by
  let _ : Policy := narrow
  rw [mixfree_iff,weak_image_iff hi hf]

open PWS.LKStar.Units.Structural.Weak.Full

def FullMixFreeRealizable (X : Annals Γ) : Prop :=
  ∃ (p : FPT) (hp : FProves p Γ) (op : p.Ordinary),
    fMixes p = 0 ∧ X.toData.Iso (Weak.Full.toCombinatorialProof hp op).toData

theorem full_weak_mixfree (X : Annals Γ) :
    FullMixFreeRealizable X ↔ MixFreeRealizable X := by
  constructor
  · rintro ⟨p,h,o,m,i⟩
    obtain ⟨w,hw,u,e,_⟩ := Weak.Full.normalize h o
    exact ⟨w,hw,u.trans m,iso_trans i (Weak.Full.toCombinatorialProof_indep h o hw e)⟩
  · rintro ⟨p,h,m,i⟩
    have hw : Weak.Full.FProves (Weak.Full.ofW p) Γ :=
      ⟨Weak.Full.ofW_wf h.1,(Weak.Full.ofW_concl h.1).trans h.2.1,h.2.2⟩
    exact ⟨_,hw,Weak.Full.ofW_ordinary p,(Weak.Full.fMixes_ofW _).trans m,iso_trans i
      (iso_symm (Weak.Full.toCombinatorialProof_indep hw (Weak.Full.ofW_ordinary _) h
        (Weak.Full.LaxEq.refl _)))⟩

theorem full_image_mixfree_iff (hi : Perm.Incomp Γ) (hf : FiniteRoots Γ) (X : Annals Γ) :
    FullMixFreeRealizable X ↔ JoinOK X ∧ (HasConj Γ ∨ pairs X + singles X = 1) := by
  rw [full_weak_mixfree,mixfree_iff,← full_iff_wide,full_image_iff hi hf]

end PWS.LKStar.Units.Structural.Image
