import ProofsWithoutSyntax.LKStarCanon

/-!
# Permutation paths with a fixed number of Mix rules

The equivalence closure is taken on proofs of a fixed addressed sequent
satisfying the stated restriction. In particular zero gives Mix-free paths.
See MIXFREE.md §§1–2 for the paper argument.
-/

namespace PWS.LKStar.MixFree

open PWS.LKStar.Perm

/-- Restrict vertices before taking the equivalence closure of the edges. -/
def PathIn {α : Type} (ok : α → Prop) (edge : α → α → Prop) (p q : α) : Prop :=
  ∃ (hp : ok p) (hq : ok q),
    Relation.EqvGen (fun a b : Subtype ok => edge a.val b.val) ⟨p, hp⟩ ⟨q, hq⟩

namespace PathIn

variable {α β : Type} {ok : α → Prop} {edge : α → α → Prop} {x y z : α}

lemma single (hx : ok x) (hy : ok y) (e : edge x y) : PathIn ok edge x y :=
  ⟨hx, hy, .rel _ _ e⟩

lemma symm (h : PathIn ok edge x y) : PathIn ok edge y x := by
  obtain ⟨hx, hy, e⟩ := h
  exact ⟨hy, hx, .symm _ _ e⟩

lemma trans (h : PathIn ok edge x y) (k : PathIn ok edge y z) : PathIn ok edge x z := by
  obtain ⟨hx, _, e⟩ := h
  obtain ⟨_, hz, d⟩ := k
  exact ⟨hx, hz, .trans _ _ _ e d⟩

lemma forget (h : PathIn ok edge x y) : Relation.EqvGen edge x y := by
  suffices ∀ a b : Subtype ok, Relation.EqvGen (fun u v : Subtype ok => edge u.val v.val) a b →
      Relation.EqvGen edge a.val b.val by
    obtain ⟨hx, hy, e⟩ := h
    exact this _ _ e
  intro a b e
  induction e with
  | rel _ _ d => exact .rel _ _ d
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

/-- A map defined on the allowed vertices only needs to carry individual steps. -/
lemma map {ok' : β → Prop} {edge' : β → β → Prop}
    (h : PathIn ok edge x y) (f : α → β) (hf : ∀ a, ok a → ok' (f a))
    (he : ∀ {a b}, edge a b → edge' (f a) (f b)) : PathIn ok' edge' (f x) (f y) := by
  suffices ∀ a b : Subtype ok, Relation.EqvGen (fun u v : Subtype ok => edge u.val v.val) a b →
      PathIn ok' edge' (f a.val) (f b.val) by
    obtain ⟨hx, hy, e⟩ := h
    exact this _ _ e
  intro a b e
  induction e with
  | rel u v d => exact single (hf _ u.property) (hf _ v.property) (he d)
  | refl u => exact ⟨hf _ u.property, hf _ u.property, .refl _⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- Restrict an entire equivalence class when each edge preserves membership both ways. -/
lemma of_eqvGen (h : Relation.EqvGen edge x y)
    (step : ∀ {a b}, edge a b → (ok a ↔ ok b)) (hx : ok x) : PathIn ok edge x y := by
  suffices (ok x ↔ ok y) ∧ (ok x → PathIn ok edge x y) from this.2 hx
  clear hx
  induction h with
  | rel _ _ d => exact ⟨step d, fun ha => single ha ((step d).mp ha) d⟩
  | refl _ => exact ⟨Iff.rfl, fun ha => ⟨ha, ha, .refl _⟩⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.mpr hb)).symm⟩
  | trans _ _ _ _ _ i j =>
    exact ⟨i.1.trans j.1, fun ha => (i.2 ha).trans (j.2 (i.1.mp ha))⟩

end PathIn

/-- Number of occurrences of Mix anywhere in an addressed proof. -/
def mixes : PT → ℕ
  | .ax .. => 0
  | .un _ _ p => mixes p
  | .and _ p q => mixes p + mixes q
  | .mix p q => mixes p + mixes q + 1

/-- The same count before absorbing the exchanges into the addressing. -/
def derivMixes : {Δ : Seq} → Deriv Δ → ℕ
  | _, .ax _ => 0
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => derivMixes p
  | _, .and p q => derivMixes p + derivMixes q
  | _, .mix p q => derivMixes p + derivMixes q + 1

/-- Every intermediate proof uses exactly k Mix rules and proves Γ. -/
def StarPath (Γ : ASeq) (k : ℕ) : PT → PT → Prop :=
  PathIn (fun t => Proves t Γ ∧ mixes t = k) Perm.Step

variable {Γ : ASeq} {t u : PT} {k : ℕ}

lemma mixes_readdress (σ : Addr → Addr) (p : PT) : mixes (p.readdress σ) = mixes p := by
  induction p <;> simp [PT.readdress, mixes, *]

lemma rotation_mixes (h : RStep t u) : mixes t = mixes u := by
  cases h <;> simp only [mixes, mixes_readdress] <;> omega

theorem step_mixes (h : Perm.Step t u) : mixes t = mixes u := by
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
    Perm.NetIso (Perm.EN t) (Perm.EN u) ↔ StarPath Γ k t u := by
  exact (netIso_iff_permEq ht hu).trans (permEq_iff_starPath ht mt)

/-- G4 at every Mix count. The source count alone fixes the entire path. -/
theorem cpIso_iff_starPath (ht : Proves t Γ) (hu : Proves u Γ) (mt : mixes t = k) :
    Perm.CPIso (Perm.I t) (Perm.I u) ↔ StarPath Γ k t u := by
  exact (cpIso_iff_permEq ht hu).trans (permEq_iff_starPath ht mt)

variable {Δ : Seq}

theorem mixes_erase (p : Deriv Δ) : mixes (erase p) = derivMixes p := by
  suffices ∀ as, mixes (toPT p as) = derivMixes p from this _
  induction p <;> intro as <;> simp [toPT, mixes, derivMixes, *]

/-- Hughes's fixed-target isomorphism for the original list derivations. -/
theorem annalsIso_iff_starPath (p q : Deriv Δ) (mp : derivMixes p = 0) :
    (toCombinatorialProof p).toData.Iso (toCombinatorialProof q).toData ↔
      StarPath (erase p).concl 0 (erase p) (erase q) := by
  have hp : Proves (erase p) (erase p).concl := by
    have h := proves_erase p
    exact ⟨h.1, rfl, h.2.1.symm ▸ h.2.2⟩
  exact (annalsIso_iff_permEq p q).trans
    (permEq_iff_starPath hp ((mixes_erase p).trans mp))

end PWS.LKStar.MixFree
