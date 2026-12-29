import ProofsWithoutSyntax.Completeness

/-!
# Main results of *Proofs without syntax*

D. J. D. Hughes, *Proofs without syntax*, Annals of Mathematics **164** (2006), 1065–1076.

* `PWS.combinatorial_soundness` — **Theorem 5.1** (Combinatorial Soundness)
* `PWS.combinatorial_completeness` — **Theorem 5.2** (Combinatorial Completeness)
* `PWS.combinatorial_soundness_and_completeness` — **Theorem 4.1**
* `PWS.Formula.isTrue_iff_graphTrue` — **Lemma 4.1** (in `Propositions.lean`)
* `PWS.soundness_and_completeness` — **Theorem 3.1** (Soundness and Completeness):
  a proposition is true if and only if it has a combinatorial proof.
-/

namespace PWS

universe u

variable {ι : Type*} {V : Type*}

/-- A combinatorial proof of `P` is a combinatorial proof of `P[univ]`. -/
def CombinatorialProof.toCombProofOn {P : SimpleGraph V} {ℓ : V → Atom ι}
    (π : CombinatorialProof P ℓ) : CombProofOn P ℓ Set.univ where
  W := π.W
  C := π.C
  colouring := π.colouring
  h := π.h
  isCograph := π.isCograph
  isColouring := π.isColouring
  isNice := π.isNice
  isSkewOn := isSkewOn_univ_iff.mpr π.isSkewFibration
  axiomatic := π.axiomatic

/-- A combinatorial proof of `P[univ]` is a combinatorial proof of `P`. -/
def CombProofOn.toCombinatorialProof {P : SimpleGraph V} {ℓ : V → Atom ι}
    (π : CombProofOn P ℓ Set.univ) : CombinatorialProof P ℓ where
  W := π.W
  C := π.C
  colouring := π.colouring
  h := π.h
  isCograph := π.isCograph
  isColouring := π.isColouring
  isNice := π.isNice
  isSkewFibration := isSkewOn_univ_iff.mp π.isSkewOn
  axiomatic := π.axiomatic

/-- **Theorem 5.1 (Combinatorial Soundness).** If a combinatorial proposition has a
combinatorial proof, it is true. -/
theorem combinatorial_soundness [Finite V] {P : SimpleGraph V} {ℓ : V → Atom ι}
    (hP : IsCograph P) (π : CombinatorialProof P ℓ) : GraphTrue P ℓ := by
  rw [graphTrue_iff_trueOn_univ]
  exact trueOn_of_combProofOn (isCograph_iff.mp hP).2 π.toCombProofOn

/-- **Theorem 5.2 (Combinatorial Completeness).** Every true combinatorial proposition has a
combinatorial proof. -/
theorem combinatorial_completeness [Finite V] {P : SimpleGraph V} {ℓ : V → Atom ι}
    (hP : IsCograph P) (hT : GraphTrue P ℓ) : Nonempty (CombinatorialProof P ℓ) := by
  rw [graphTrue_iff_trueOn_univ] at hT
  obtain ⟨π⟩ := combProofOn_of_trueOn (isCograph_iff.mp hP).2 _ Set.univ rfl hT
  exact ⟨π.toCombinatorialProof⟩

/-- **Theorem 4.1 (Combinatorial Soundness and Completeness).** A combinatorial proposition
(an `𝒜`-labelled cograph) is true if and only if it has a combinatorial proof. -/
theorem combinatorial_soundness_and_completeness [Finite V] {P : SimpleGraph V}
    {ℓ : V → Atom ι} (hP : IsCograph P) :
    GraphTrue P ℓ ↔ Nonempty (CombinatorialProof P ℓ) :=
  ⟨combinatorial_completeness hP, fun ⟨π⟩ => combinatorial_soundness hP π⟩

/-- **Definition 3.1.** A *combinatorial proof* of a proposition `φ` is a skew fibration
`h : C → G(φ)` from a nicely coloured cograph `C` to the graph `G(φ)` of `φ`, such that every
colour class of `C` is axiomatic. -/
abbrev Formula.CombinatorialProof {ι : Type u} (φ : Formula ι) : Type 1 :=
  PWS.CombinatorialProof φ.toGraph.G φ.toGraph.label

/-- **Theorem 3.1 (Soundness and Completeness).** A proposition is true if and only if it has a
combinatorial proof. -/
theorem soundness_and_completeness {ι : Type u} (φ : Formula ι) :
    φ.IsTrue ↔ Nonempty φ.CombinatorialProof := by
  rw [φ.isTrue_iff_graphTrue]
  exact combinatorial_soundness_and_completeness φ.isCograph_toGraph

/-! ## Examples from the paper -/

section Examples

variable {ι : Type u}

/-- Peirce's law `((p ⇒ q) ⇒ p) ⇒ p`. -/
def peirce (p q : ι) : Formula ι :=
  .imp (.imp (.imp (.var p) (.var q)) (.var p)) (.var p)

theorem peirce_isTrue (p q : ι) : (peirce p q).IsTrue := by
  intro f
  simp only [peirce, Formula.eval]
  cases f p <;> cases f q <;> rfl

/-- Peirce's law has a combinatorial proof. -/
theorem peirce_nonempty_combinatorialProof (p q : ι) :
    Nonempty (peirce p q).CombinatorialProof :=
  (soundness_and_completeness _).mp (peirce_isTrue p q)

/-- "The reader may find it instructive to consider why `p ∧ ¬p` has no combinatorial proof." -/
theorem and_not_isEmpty_combinatorialProof (p : ι) :
    IsEmpty (Formula.and (.var p) (.not (.var p))).CombinatorialProof := by
  rw [← not_nonempty_iff, ← soundness_and_completeness]
  intro h
  have := h fun _ => true
  simp [Formula.eval] at this

end Examples

end PWS
