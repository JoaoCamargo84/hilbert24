import ProofsWithoutSyntax.LKStarUnitDExamples
import ProofsWithoutSyntax.LKStarUnitDFreeF

/-! Direct full excision and normalization agree for all forced erasures. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Structural.Perm (ASeq Addr)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
variable {ι : Type} {Γ : ASeq} {p : FPT} {w : WPT}

/-- A single wire identification works simultaneously for all forced sets
and all fresh choices of labels. Equality retains even the empty slots. -/
theorem direct_normalized (h : FProves p Γ) (hw : WProves w Γ)
    (n : LaxEq p (ofW w)) :
    ∃ e : p.Wire ≃ w.Wire, ∀ (ι : Type) (f : w.Wire → ι), Function.Injective f →
      ∀ S : Set Addr, Weak.pad Γ (prune p (f ∘ e) S).draw =
        Weak.pad Γ (Weak.prune w f S).draw := by
  obtain ⟨e,a⟩ := n
  let j := e.trans (ofWWire w)
  refine ⟨j,fun ι f i S => ?_⟩
  have m : lax p (f ∘ j) = Weak.lax w f :=
    (a ι (f ∘ ofWWire w)).symm.trans (ofW_lax w f)
  have u := (prune_result h.good (i.comp j.injective) S).pad h.good (i.comp j.injective)
  have v := (Weak.prune_result hw.good i S).pad hw.good i
  rw [collected,m,h.2.1] at u
  rw [Weak.collected,hw.2.1] at v
  exact u.symm.trans v

theorem gc_at (h : FProves p Γ) (o : p.Ordinary) : FProves (gc p) Γ := by
  rw [← h.2.1]
  exact gc_proves h.good o

/-- Compare the ordinary outputs of direct collection and collection after
any admissible normalization using the actual Annals proofs on Γ. -/
theorem collected_annals (h : FProves p Γ) (o : p.Ordinary)
    (hw : WProves w Γ) (n : LaxEq p (ofW w)) :
    (toCombinatorialProof (gc_at h o) (gc_ordinary o)).toData.Iso
      (Weak.toCombinatorialProof hw.gc).toData := by
  have i := (annalsIso_iff_excEqF h (gc_at h o) o (gc_ordinary o)).mpr
    (ExcEqF.gc_self h.good o)
  exact iso_trans (iso_symm i) (iso_trans (toCombinatorialProof_indep h o hw n)
    ((Weak.annalsIso_iff_excEq hw hw.gc).mpr (.rel _ _ (.gc hw.good))))

end PWS.LKStar.Units.Structural.Weak.Full

namespace PWS.LKStar.Units.Structural.FromFree
open PWS.LKStar.Units.Structural.Weak.Full

/-- The raw and collected drawings both commute with unit-free inclusion,
including partial erasure inside compound identities. -/
theorem collected_full {ι : Type} (p : LKStar.Weak.Full.FPT) (f : p.Wire → ι)
    (S : Set Perm.Addr) :
    Weak.Full.collected (full p) (f ∘ fullWire p) S =
      LKStar.Weak.cut (LKStar.Weak.Full.lax p f) (LKStar.Weak.Hub p.concl
        (LKStar.Weak.Full.lax p f) S) := by
  rw [Weak.Full.collected,full_lax,full_concl,hub]
  rfl

end PWS.LKStar.Units.Structural.FromFree

namespace PWS.LKStar.Units.Structural.Image.Examples
open PWS.LKStar.Units.Structural.Weak.Full
open PWS.LKStar.Units.Image (listTarget address)
open PWS.LKStar.Units.Image.Examples (doubled)
open PWS.LKStar.Image (iso_trans iso_symm)

def fullTwo : FPT := ofW (Weak.strong two)

theorem fullTwo_proves : FProves fullTwo (listTarget [.top]) := by
  have a := strong_proves two_proves
  exact ⟨ofW_wf a.1,(ofW_concl a.1).trans a.2.1,a.2.2⟩

theorem contracted_full :
    (address doubled).toData.Iso
      (Weak.Full.toCombinatorialProof fullTwo_proves (ofW_ordinary _)).toData :=
  iso_trans contracted_truth (iso_symm (toCombinatorialProof_indep
    fullTwo_proves _ (strong_proves two_proves) (LaxEq.refl _)))

end PWS.LKStar.Units.Structural.Image.Examples
