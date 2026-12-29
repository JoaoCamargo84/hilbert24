import ProofsWithoutSyntax.LKStarUnitMFReflect
import ProofsWithoutSyntax.LKStarUnitMFOpen

/-! # Marked local canonicity without Mix

Ordinary LK*W proofs with units of the same addressed sequent. The
intermediate trees may have marks and the empty proof. All vertices,
including the endpoints, must be Mix-free and retain the whole target.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}


lemma Walk.mixes_eq (e : Walk p q) : mMixes p = mMixes q := by
  induction e with
  | rel _ _ a => exact a.2
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem walk_of_iso {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0) : Walk (embed a) (embed b) := by
  by_cases l : Literals (embed a).concl
  · exact walk_literals hp hq d e ma mb l
  unfold Literals at l
  push Not at l
  obtain ⟨x,D,m,n⟩ := l
  cases D with
  | lit | top | bot => exact (n trivial).elim
  | conj A B => exact walk_conj hp hq d e ma mb m
  | disj A B =>
    obtain ⟨a',u,k⟩ := open_or hp ma m
    obtain ⟨b',v,_⟩ := open_or hq mb (d ▸ m)
    have h := u.good hp
    have w := v.good hq
    have eq := u.concl.symm.trans (d.trans v.concl)
    have iso := (u.sound.sound hp).symm.trans (e.trans (v.sound.sound hq))
    obtain ⟨c,f⟩ := reflect_or h w eq iso
    have j := walk_of_iso (a:=a') (b:=b') h.un w.un c f
      (u.mixes_eq.symm.trans ma) (v.mixes_eq.symm.trans mb)
    exact u.trans (j.un.trans v.symm)
termination_by cost a

/-- G5-MF over the full sequent, comparing just the surviving wires. -/
theorem hubIso_iff_mfPath {p q : WPT} (hp : WProves p Γ) (hq : WProves q Γ)
    (mp : wMixes p = 0) (mq : wMixes q = 0) :
    HubIso p q ↔ MFPath Γ (embed p) (embed q) := by
  rw [theoremC hp hq]
  refine ⟨fun e => ?_,MFPath.sound⟩
  have a := embed_proves.mpr hp
  have b := embed_proves.mpr hq
  have m := (mMixes_embed p).trans mp
  exact (walk_of_iso a.good b.good (a.2.1.trans b.2.1.symm) (e.sound a.good) m
    ((mMixes_embed q).trans mq)).path a m

/-- Hughes's Annals isomorphism over the fixed target of the entire
addressed sequent, including every weakened occurrence. -/
theorem annalsIso_iff_mfPath {p q : WPT} (hp : WProves p Γ) (hq : WProves q Γ)
    (mp : wMixes p = 0) (mq : wMixes q = 0) :
    (toCombinatorialProof hp).toData.Iso (toCombinatorialProof hq).toData ↔
      MFPath Γ (embed p) (embed q) :=
  (annalsIso_iff_hubIso hp hq).trans (hubIso_iff_mfPath hp hq mp mq)

end PWS.LKStar.Units.Structural.Weak.Marked
