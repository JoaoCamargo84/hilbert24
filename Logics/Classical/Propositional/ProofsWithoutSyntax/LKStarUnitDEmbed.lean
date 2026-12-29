import ProofsWithoutSyntax.LKStarUnitDImage
import ProofsWithoutSyntax.LKStarUnitImageErase

/-! The strong-to-weak and weak-to-full embeddings, over the very same sites. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Image.Narrow
open PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak
open PWS.LKStar.Units.Image (listTarget address)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
local instance : Policy := narrow

def embedG7 {Δ : Seq} (p : Units.Deriv Δ) : WPT :=
  strong (includePT (Units.Perm.erase p))

theorem provesG7 {Δ : Seq} (p : Units.Deriv Δ) : WProves (embedG7 p) (listTarget Δ) :=
  strong_proves ((include_proves _).mpr (Units.Image.erase_proves p))

theorem annalsG7 {Δ : Seq} (p : Units.Deriv Δ) :
    (address (Units.toCombinatorialProof p)).toData.Iso
      (Weak.toCombinatorialProof (provesG7 p)).toData :=
  (strong_iso_iff ((include_proves _).mpr (Units.Image.erase_proves p)) _).mpr
    ((include_realizes _).mpr (Units.Image.realizes_of_iso (iso_refl _)))

variable {Γ : ASeq} {p : WPT}

lemma wide_rule (r : URule) (x : Addr) (h : r.seq x Γ ≠ none) :
    @URule.seq wide x Γ r = r.seq x Γ := by
  cases r with
  | or₀ | or₁ | or₂ => rfl
  | ctr =>
    obtain ⟨A,a,b,c⟩ := ctr_seq_ne_none h
    have d : @contractible wide A = true := by
      cases A <;> first | rfl | contradiction
    exact (@ctr_seq_eq wide _ _ _ a b d).trans (ctr_seq_eq a b c).symm

theorem widen (h : p.WF) : @WPT.WF wide p ∧ @WPT.concl wide p = p.concl := by
  induction p with
  | one | ax => exact ⟨h,rfl⟩
  | wk x D p i =>
    obtain ⟨w,c⟩ := i h.1
    simp only [WPT.WF,WPT.concl,c]
    exact ⟨⟨w,h.2⟩,trivial⟩
  | un r x p i =>
    obtain ⟨w,c⟩ := i h.1
    simp only [WPT.WF,WPT.concl,c,wide_rule r x h.2.1]
    exact ⟨⟨w,h.2⟩,trivial⟩
  | mix p q i j | and _ p q i j =>
    obtain ⟨w,c⟩ := i h.1
    obtain ⟨v,b⟩ := j h.2.1
    simp only [WPT.WF,WPT.concl,c,b]
    exact ⟨⟨w,v,h.2.2⟩,trivial⟩

lemma proves_wide (h : WProves p Γ) : @WProves wide p Γ :=
  ⟨(widen h.1).1,(widen h.1).2.trans h.2.1,h.2.2⟩

theorem annals_wide (h : WProves p Γ) :
    (Weak.toCombinatorialProof h).toData.Iso
      (@Weak.toCombinatorialProof wide Γ p (proves_wide h)).toData := by
  have k := proves_wide h
  have d : @Weak.CP wide p = Weak.CP p := by
    unfold Weak.CP
    rw [(widen h.1).2]
  obtain ⟨j,_,a⟩ := corollaryA'' h.good
  have hn := proves_wide h.gc
  have sn := fun (ι : Type) (f : (gc p).Wire ≃ ι) => matched_trace h.gc (closed_gc h.good) f
  let _ : Policy := wide
  obtain ⟨l,_,b⟩ := @corollaryA'' wide _ k.good
  have i := @iso_of_lax wide _ _ _ j l hn.good k.gc.good
    j.injective l.injective (a.symm.trans (d.symm.trans b))
  obtain ⟨f,e⟩ := iso_lax_eq i
  obtain ⟨n,m⟩ := sn _ f
  obtain ⟨v,u⟩ := matched_trace k.gc (closed_gc k.good) (Equiv.refl _)
  rw [e] at m
  exact same_drawing m u

theorem proves_full (h : WProves p Γ) : Full.FProves (Full.ofW p) Γ :=
  ⟨Full.ofW_wf (proves_wide h).1,(Full.ofW_concl (proves_wide h).1).trans (proves_wide h).2.1,h.2.2⟩

theorem annals_full (h : WProves p Γ) :
    (Weak.toCombinatorialProof h).toData.Iso
      (Full.toCombinatorialProof (proves_full h) (Full.ofW_ordinary _)).toData :=
  iso_trans (annals_wide h) (iso_symm
    (Full.toCombinatorialProof_indep (proves_full h) _ (proves_wide h) (Full.LaxEq.refl _)))

end PWS.LKStar.Units.Structural.Image.Narrow
