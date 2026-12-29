import ProofsWithoutSyntax.LKStarFHub

/-! # Marked local canonicity for full unit-free LK (G5e, milestone C)

Ordinary proofs `p, q` of the same addressed sequent `Γ`, with contraction and
identity on every formula. Intermediate trees may use marks and the empty proof.
Completeness composes the normalization of `p`, the lifted G5d (with Mix) or G5-MF
(without Mix) path between the normal forms, and the reversed normalization of `q`.
Every lifted edge is a single full step. Soundness uses `Step.law` in arbitrary
marked contexts. The endpoints are the original proof trees.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {Γ : ASeq} {p q : FPT}

lemma normPath_markedEq {w : WPT}
    (e : PathIn (NormVertex Γ p) Step p (ofW w)) : MarkedEq p (ofW w) := PathIn.forget e

/-- From marked equivalence of the normal forms to hub isomorphism. -/
lemma hubIso_of_iso {wp wq : WPT} (hp : FProves p Γ) (hq : FProves q Γ)
    (np : WProves wp Γ) (nq : WProves wq Γ) (lp : LaxEq p (ofW wp)) (lq : LaxEq q (ofW wq))
    (a : Iso (ofW wp) (ofW wq)) : HubIso p q := by
  have b := (iso_ofM ((Marked.embed_wf wp).mpr np.1) ((Marked.embed_wf wq).mpr nq.1)).mp a
  exact (hubIso_iff_normal hp hq np nq lp lq).mpr (b.ordinary np.good nq.good)

/-- **Theorem C‡_F.** Two ordinary full proofs of `Γ` have isomorphic hubs iff
they are related by single contextual marked steps. -/
theorem hubIso_iff_markedEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) : HubIso p q ↔ MarkedEq p q := by
  obtain ⟨wp, np, -, lp, ep⟩ := normalize hp op
  obtain ⟨wq, nq, -, lq, eq⟩ := normalize hq oq
  have Ep := normPath_markedEq ep
  have Eq := normPath_markedEq eq
  constructor
  · intro h
    have m := (Marked.theoremC np nq).mp ((hubIso_iff_normal hp hq np nq lp lq).mp h)
    exact Ep.trans ((lift_steps m).trans Eq.symm)
  · intro m
    have a := (Ep.symm.trans (m.trans Eq)).sound (Ep.good hp.good)
    exact hubIso_of_iso hp hq np nq lp lq a

/-- The same with every vertex a proof of `Γ`. -/
theorem hubIso_iff_fPath (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) : HubIso p q ↔ FPath Γ p q :=
  (hubIso_iff_markedEq hp hq op oq).trans ⟨fun m => m.path hp, FPath.sound⟩

/-- **Fixed-target Annals version with Mix.** -/
theorem annalsIso_iff_markedEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      MarkedEq p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (hubIso_iff_markedEq hp hq op oq)

theorem annalsIso_iff_fPath (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      FPath Γ p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (hubIso_iff_fPath hp hq op oq)

/-- A Mix-free normalization path is a Mix-free marked path. -/
lemma normPath_mf {w : WPT} (m : fMixes p = 0)
    (e : PathIn (NormVertex Γ p) Step p (ofW w)) : MFPath Γ p (ofW w) :=
  e.map _root_.id (fun _ k => ⟨k.1, k.2.2.1.trans m⟩) (fun s => .old s)

/-- **G5e without Mix.** Every vertex of the path is a Mix-free proof of `Γ`. -/
theorem hubIso_iff_mfPath (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (mp : fMixes p = 0) (mq : fMixes q = 0) :
    HubIso p q ↔ MFPath Γ p q := by
  obtain ⟨wp, np, cp, lp, ep⟩ := normalize hp op
  obtain ⟨wq, nq, cq, lq, eq⟩ := normalize hq oq
  constructor
  · intro h
    have w := (Marked.hubIso_iff_mfPath np nq (cp.trans mp) (cq.trans mq)).mp
      ((hubIso_iff_normal hp hq np nq lp lq).mp h)
    exact (normPath_mf mp ep).trans ((lift_mfPath w).trans (normPath_mf mq eq).symm)
  · intro e
    exact (hubIso_iff_markedEq hp hq op oq).mpr e.sound

/-- **Fixed-target Annals version without Mix.** -/
theorem annalsIso_iff_mfPath (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (mp : fMixes p = 0) (mq : fMixes q = 0) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      MFPath Γ p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (hubIso_iff_mfPath hp hq op oq mp mq)

lemma DIso.refl {ι : Type} (N : Drawing ι) : DIso Γ N N :=
  ⟨_root_.id, Set.bijOn_id _, fun z => by cases cut N (Hub Γ N ∅) z <;> simp [rename_id]⟩

/-- Equal lax drawings, up to a bijection of wires, give isomorphic hubs. -/
theorem hubIso_of_laxEq (hp : FProves p Γ) (hq : FProves q Γ) (l : LaxEq p q) : HubIso p q := by
  obtain ⟨e, d⟩ := l.ilax
  rw [hubIso_iff_dIso (hq.2.1.trans hp.2.1.symm), d]
  exact (DIso.renameR e).mpr (DIso.refl _)

/-- Every ordinary move preserving the lax drawing is derivable, in particular each
of the four ordered shapes of D in G5_FULL §2 between ordinary proofs. Only the binary
instance of D is a primitive. -/
theorem markedEq_of_laxEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (l : LaxEq p q) : MarkedEq p q :=
  (hubIso_iff_markedEq hp hq op oq).mp (hubIso_of_laxEq hp hq l)

theorem mfPath_of_laxEq (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) (mp : fMixes p = 0) (mq : fMixes q = 0)
    (l : LaxEq p q) : MFPath Γ p q :=
  (hubIso_iff_mfPath hp hq op oq mp mq).mp (hubIso_of_laxEq hp hq l)

end PWS.LKStar.Weak.Full
