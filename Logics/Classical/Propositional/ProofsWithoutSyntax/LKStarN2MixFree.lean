import ProofsWithoutSyntax.LKStarN2Schemes

/-!
# The obstruction to finite families without Mix

Both endpoints of `theoremNDE_finite` have no Mix. A path through proofs without Mix is a path,
so the obstruction holds for the Mix-free calculus.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar.Perm YTower

variable {s : ℕ}

lemma restore_mixes (Γ : ASeq) (l : List Addr) (t : FPT) : fMixes (restore Γ l t) = fMixes t := by
  induction l generalizing t with
  | nil => rfl
  | cons z l i => exact i (put Γ z t)

lemma kap_mixes (x : Addr) (q a k : ℕ) : fMixes (kap x q a k) = 0 := by
  induction k generalizing x q a with
  | zero => rfl
  | succ k i => simp [kap,fMixes,i]

lemma rho_mixes (x : Addr) (c k : ℕ) (t : FPT) : fMixes (rho x c k t) = fMixes t := by
  induction k generalizing x c with
  | zero => rfl
  | succ k i => simp [rho,fMixes,i]

theorem piY_mixes (s : ℕ) : fMixes (piY s) = 0 := by
  simp [piY,left,tower,YTower.core,fMixes,rho_mixes,kap_mixes]

theorem gc_piY_mixes (s : ℕ) : fMixes (gc (piY s)) = 0 := by
  rw [gc,restore_mixes,core_piY]; rfl

/-- **No finite family of schemes under transport is complete without Mix.** The endpoints have
no Mix, and no path joins them even when Mix is allowed on it. -/
theorem free_incomplete (𝓜 : List Scheme) : ∃ (Γ : ASeq) (a b : FPT)
    (ha : FProves a Γ) (hb : FProves b Γ) (oa : a.Ordinary) (ob : b.Ordinary),
    fMixes a = 0 ∧ fMixes b = 0 ∧
      (toCombinatorialProof ha oa).toData.Iso (toCombinatorialProof hb ob).toData ∧
      ¬MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree) (SchemeMove 𝓜) a b := by
  let s := schemeBound 𝓜
  exact ⟨SigmaY s,piY s,gc (piY s),piY_proves s,gc_piY_proves s,piY_ordinary s,gc_piY_ordinary s,
    piY_mixes s,gc_piY_mixes s,piY_annalsIso s,
    (theoremNDE_finite 𝓜 (four_le_schemeBound 𝓜) fun _ h => size_le_schemeBound h).2⟩

/-- The same for paths of Mix-free proofs. -/
theorem mixfree_incomplete (𝓜 : List Scheme) : ∃ (Γ : ASeq) (a b : FPT)
    (ha : FProves a Γ) (hb : FProves b Γ) (oa : a.Ordinary) (ob : b.Ordinary),
    fMixes a = 0 ∧ fMixes b = 0 ∧
      (toCombinatorialProof ha oa).toData.Iso (toCombinatorialProof hb ob).toData ∧
      ¬MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree ∧ fMixes t = 0) (SchemeMove 𝓜) a b := by
  obtain ⟨Γ,a,b,ha,hb,oa,ob,ma,mb,e,n⟩ := free_incomplete 𝓜
  exact ⟨Γ,a,b,ha,hb,oa,ob,ma,mb,e,fun h => n (h.map _root_.id (fun _ k => ⟨k.1,k.2.1⟩) fun k => k)⟩

end PWS.LKStar.Weak.Full
