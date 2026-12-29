import ProofsWithoutSyntax.LKStarUnitCanon
import ProofsWithoutSyntax.LKStarMixFree

/-! Keep both the addressed sequent and exact Mix count at every vertex of the path. Reuse the unrestricted G4 path restriction lemma. -/

namespace PWS.LKStar.Units.Perm

open PWS.LKStar.MixFree (PathIn)

/-- Number of occurrences of Mix anywhere in an addressed proof. -/
def mixes : PT → ℕ
  | .one _ | .ax .. => 0
  | .un _ _ p => mixes p
  | .and _ p q => mixes p + mixes q
  | .mix p q => mixes p + mixes q + 1

/-- The same count before absorbing the exchanges into the addressing. -/
def derivMixes : {Δ : Seq} → Deriv Δ → ℕ
  | _, .one | _, .ax _ => 0
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => derivMixes p
  | _, .and p q => derivMixes p + derivMixes q
  | _, .mix p q => derivMixes p + derivMixes q + 1

/-- Every intermediate proof uses exactly k Mix rules and proves Γ. -/
def StarPath (Γ : ASeq) (k : ℕ) : PT → PT → Prop :=
  PathIn (fun t => Proves t Γ ∧ mixes t = k) Step

variable {Γ : ASeq} {t u : PT} {k : ℕ}

lemma mixes_readdress (σ : Addr → Addr) (p : PT) : mixes (p.readdress σ) = mixes p := by
  induction p <;> simp [PT.readdress, mixes, *]

lemma rotation_mixes (h : RStep t u) : mixes t = mixes u := by
  cases h <;> simp only [mixes, mixes_readdress] <;> omega

theorem step_mixes (h : Step t u) : mixes t = mixes u := by
  induction h with
  | root d => exact rotation_mixes d
  | un _ ih | andL _ ih | andR _ ih | mixL _ ih | mixR _ ih => simp only [mixes, ih]

theorem permEq_mixes (h : PermEq t u) : mixes t = mixes u := by
  induction h with
  | rel _ _ d => exact step_mixes d
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem permEq_iff_starPath (ht : Proves t Γ) (mt : mixes t = k) :
    PermEq t u ↔ StarPath Γ k t u := by
  refine ⟨fun h => PathIn.of_eqvGen h ?_ ⟨ht, mt⟩, PathIn.forget⟩
  intro a b e
  exact and_congr e.proves_iff (by rw [step_mixes e])

theorem netIso_iff_starPath (ht : Proves t Γ) (hu : Proves u Γ) (mt : mixes t = k) :
    NetIso (EN t) (EN u) ↔ StarPath Γ k t u := by
  exact (netIso_iff_permEq ht hu).trans (permEq_iff_starPath ht mt)

/-- G4 at every Mix count. The source count alone fixes the entire path. -/
theorem cpIso_iff_starPath (ht : Proves t Γ) (hu : Proves u Γ) (mt : mixes t = k) :
    CPIso (I t) (I u) ↔ StarPath Γ k t u := by
  exact (cpIso_iff_permEq ht hu).trans (permEq_iff_starPath ht mt)

variable {Δ : Seq}

theorem mixes_erase (p : Deriv Δ) : mixes (erase p) = derivMixes p := by
  suffices ∀ as, mixes (toPT p as) = derivMixes p from this _
  induction p <;> intro as <;> simp [toPT, mixes, derivMixes, *]

/-- Hughes's fixed-target isomorphism for list derivations at every Mix count. -/
theorem annalsIso_iff_starPath (p q : Deriv Δ) (mp : derivMixes p = k) :
    (toCombinatorialProof p).toData.Iso (toCombinatorialProof q).toData ↔
      StarPath (erase p).concl k (erase p) (erase q) := by
  have hp : Proves (erase p) (erase p).concl := by
    have h := proves_erase p
    exact ⟨h.1, rfl, h.2.1.symm ▸ h.2.2⟩
  exact (annalsIso_iff_permEq p q).trans
    (permEq_iff_starPath hp ((mixes_erase p).trans mp))

end PWS.LKStar.Units.Perm
