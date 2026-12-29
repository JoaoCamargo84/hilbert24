import ProofsWithoutSyntax.LKStarN2Context

/-! # G5n2, milestone 5a: Theorem N_DE for bounded replacements

`G5_OBSTRUCTION.md` §4. Along any fixed-target path of bounded replacements, traversed in
either direction, the invariant `Clq s` is constant (`clq_path_of`, `clq_path`). The
endpoints `π^Y_s` and `gc(π^Y_s)` are ordinary derivations of `Σ^Y_s` with isomorphic
combinatorial proofs (`HubIso`, `ExcEqF` and fixed-target Annals isomorphism), but `Clq s`
holds at the first and fails at the second.

* `theoremNDE`: no path of `BRep s` edges joins them, `s ≥ 2`.
* `theoremNDE_iso`: the same for the comparison relation `BRepIso s`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {s : ℕ}

/-- The vertices of the paths in Theorem N_DE: mark-free derivations of `Σ^Y_s`. -/
abbrev NVertex (s : ℕ) (σ : FPT) : Prop := FProves σ (SigmaY s) ∧ σ.MarkFree

/-- **The invariant is constant along paths** whose edges are bounded replacements with
`Iso` in (S3), in either direction. -/
theorem clq_path_of (hs : 2 ≤ s) {E : FPT → FPT → Prop}
    (hE : ∀ {a b : FPT}, NVertex s a → NVertex s b → E a b → BRepIso s a b ∨ BRepIso s b a)
    {p q : FPT} (h : MixFree.PathIn (NVertex s) E p q) : Clq s p ↔ Clq s q := by
  obtain ⟨hp, hq, e⟩ := h
  suffices ∀ a b : Subtype (NVertex s),
      Relation.EqvGen (fun u v : Subtype (NVertex s) => E u.val v.val) a b →
      (Clq s a.val ↔ Clq s b.val) from this _ _ e
  intro a b e
  induction e with
  | rel u v d =>
    have st := hE u.2 v.2 d
    exact ⟨lemmaN2_iso hs st u.2.1 v.2.1, lemmaN2_iso hs st.symm v.2.1 u.2.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- The invariant along `BRep` paths. -/
theorem clq_path (hs : 2 ≤ s) {p q : FPT} (h : MixFree.PathIn (NVertex s) (BRep s) p q) :
    Clq s p ↔ Clq s q :=
  clq_path_of hs (fun _ _ d => .inl d.toIso) h

/-! ## The endpoints -/

theorem gc_piY_proves (s : ℕ) : FProves (gc (piY s)) (SigmaY s) :=
  gc_proves (piY_good s) (piY_ordinary s)

theorem gc_piY_ordinary (s : ℕ) : (gc (piY s)).Ordinary := gc_ordinary (piY_ordinary s)

/-- The endpoints are excision equivalent. -/
theorem piY_excEqF (s : ℕ) : ExcEqF (piY s) (gc (piY s)) :=
  ExcEqF.gc_self (piY_good s) (piY_ordinary s)

/-- The endpoints have isomorphic hubs (Theorem B_F). -/
theorem piY_hubIso (s : ℕ) : HubIso (piY s) (gc (piY s)) :=
  (theoremBF (piY_proves s) (gc_piY_proves s) (piY_ordinary s) (gc_piY_ordinary s)).mpr
    (piY_excEqF s)

/-- The endpoints have isomorphic combinatorial proofs over the fixed target `Σ^Y_s`, in
the sense of the Annals. -/
theorem piY_annalsIso (s : ℕ) :
    (toCombinatorialProof (piY_proves s) (piY_ordinary s)).toData.Iso
      (toCombinatorialProof (gc_piY_proves s) (gc_piY_ordinary s)).toData :=
  (annalsIso_iff_excEqF (piY_proves s) (gc_piY_proves s) (piY_ordinary s)
    (gc_piY_ordinary s)).mpr (piY_excEqF s)

/-- No path whose edges are bounded replacements with `Iso` in (S3), in either direction,
joins the endpoints. -/
theorem no_path_of (hs : 2 ≤ s) {E : FPT → FPT → Prop}
    (hE : ∀ {a b : FPT}, NVertex s a → NVertex s b → E a b → BRepIso s a b ∨ BRepIso s b a) :
    ¬ MixFree.PathIn (NVertex s) E (piY s) (gc (piY s)) :=
  fun h => not_clq_gc hs ((clq_path_of hs hE h).mp (clq_piY hs))

/-- **Theorem N_DE for bounded replacements.** `π^Y_s` and its garbage collection have
isomorphic hubs, but no fixed-target path of `BRep s` steps joins them. -/
theorem theoremNDE (hs : 2 ≤ s) :
    HubIso (piY s) (gc (piY s)) ∧
      ¬ MixFree.PathIn (fun σ => FProves σ (SigmaY s) ∧ σ.MarkFree)
          (BRep s) (piY s) (gc (piY s)) :=
  ⟨piY_hubIso s, no_path_of hs (fun _ _ d => .inl d.toIso)⟩

/-- Theorem N_DE for the comparison relation `BRepIso s`. -/
theorem theoremNDE_iso (hs : 2 ≤ s) :
    HubIso (piY s) (gc (piY s)) ∧
      ¬ MixFree.PathIn (fun σ => FProves σ (SigmaY s) ∧ σ.MarkFree)
          (BRepIso s) (piY s) (gc (piY s)) :=
  ⟨piY_hubIso s, no_path_of hs (fun _ _ d => .inl d)⟩

end PWS.LKStar.Weak.Full
