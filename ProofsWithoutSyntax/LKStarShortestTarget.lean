import ProofsWithoutSyntax.LKStarShortestCell

/-!
# Comparing a table state to a decoded target, with no proof as input
-/
namespace PWS.LKStar.Shortest.DP
open Perm Weak Weak.Full Image

variable {Γ : ASeq} {X : Annals Γ} {ι : Type} {N : NetAt ι} {p : FPT} {c : Cell}

/-- Compare the induced hubs. Labels in either drawing may be chosen
freely. Both drawings retain all target roots, even the blank ones. -/
def Matches (Γ : ASeq) (N : NetAt ι) (c : Cell) :=
  c.seq = Γ ∧ DIso Γ (Weak.pad Γ (Perm.E N)) c.ink

lemma target_witness [Finite ι] (hi : Incomp Γ) (hf : (rootsOf Γ).Finite)
    (d : Signing X ι) (r : Decodes d.C d.tips N) :
    ∃ (v : WPT) (hv : WProves v Γ),
      X.toData.Iso (Weak.toCombinatorialProof hv).toData ∧
      ∃ e : v.Wire ≃ ι, Weak.lax v e = Weak.pad Γ (Perm.E N) := by
  obtain ⟨t,f,h,m⟩ := sequentialize_all (d.ready hi r) r.used
  have sub (z) : t.concl z = none ∨ t.concl z = Γ z := by
    rw [h.2.1,targetOf]
    cases n : N z with
    | none => exact .inl rfl
    | some a => exact .inr (r.type n).symm
  obtain ⟨u,hu,k⟩ := restore_core hi hf h.1 sub
  subst t
  have i := iso_of_core hu rfl d f (m.symm ▸ r)
  refine ⟨_,hu.gc,iso_trans i (gc_iso hu),(gcWire u).trans f,?_⟩
  have b := (gc_spec hu.good f).2
  rw [hu.2.1,Perm.direct_eq_E h.1,m] at b
  exact b

lemma weak_rename (v : WPT) (f : v.Wire ≃ ι) :
    Weak.lax v f = renameD f (Weak.Ilax v) := by
  funext z
  exact Weak.lax_comp v id f z

lemma compare {v : WPT} (hv : WProves v Γ) (hp : FProves p Γ) (o : p.Ordinary) :
    DIso Γ (Weak.Ilax v) (Full.Ilax p) ↔
      (Weak.toCombinatorialProof hv).toData.Iso (Full.toCombinatorialProof hp o).toData := by
  obtain ⟨k,l⟩ := Full.normalForm_spec hp o
  obtain ⟨e,de⟩ := l.ilax
  change _ ↔ (Weak.toCombinatorialProof hv).toData.Iso (Weak.toCombinatorialProof k).toData
  have a := weak_hubIso_iff_dIso (k.2.1.trans hv.2.1.symm)
  rw [hv.2.1] at a
  rw [Weak.annalsIso_iff_hubIso hv k,a,ofW_ilax (normalForm hp o),de,DIso.renameR,DIso.renameR]

theorem matches_iff [Finite ι] (hi : Incomp Γ) (hf : (rootsOf Γ).Finite)
    (d : Signing X ι) (r : Decodes d.C d.tips N)
    (hp : FProves p Γ) (o : p.Ordinary) (a : Shows p c) :
    Matches Γ N c ↔ X.toData.Iso (Full.toCombinatorialProof hp o).toData := by
  obtain ⟨v,hv,i,e,de⟩ := target_witness hi hf d r
  obtain ⟨b,f,g⟩ := a
  have m : Full.lax p f = renameD f (Full.Ilax p) := funext (Full.lax_comp p id f)
  rw [Matches,← b,hp.2.1,← de,weak_rename,← g,m,DIso.renameL,DIso.renameR,compare hv hp o]
  exact ⟨fun t => iso_trans i t.2,fun t => ⟨rfl,iso_trans (iso_symm i) t⟩⟩

end PWS.LKStar.Shortest.DP
