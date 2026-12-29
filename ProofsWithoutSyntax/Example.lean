import ProofsWithoutSyntax.Main

/-!
# The combinatorial proof of Peirce's law from the introduction

The introduction of the paper draws `G(((p ⇒ q) ⇒ p) ⇒ p)`, a graph on four vertices labelled
`p̄, q, p̄, p` with edges `p̄ — p̄` and `q — p̄`, and a combinatorial proof `h : C → G(φ)` where
`C` is a white–grey edge together with an isolated white and an isolated grey vertex.  We check
that this `h` satisfies Definition 3.1.
-/

namespace PWS

section PeirceExample

variable {ι : Type*} (p q : ι)

/-- The vertex type of `G(((p ⇒ q) ⇒ p) ⇒ p)`. -/
abbrev PV := ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit

/-- The first vertex labelled `p̄`. -/
abbrev pa : PV := .inl (.inl (.inl ()))
/-- The vertex labelled `q`. -/
abbrev pb : PV := .inl (.inl (.inr ()))
/-- The second vertex labelled `p̄`. -/
abbrev pc : PV := .inl (.inr ())
/-- The vertex labelled `p`. -/
abbrev pd : PV := .inr ()

/-- The edges of `G(((p ⇒ q) ⇒ p) ⇒ p)` are `pa — pc` and `pb — pc`. -/
lemma peirce_adj (x y : PV) :
    (peirce p q).toGraph.G.Adj x y ↔
      (x = pa ∧ y = pc) ∨ (x = pc ∧ y = pa) ∨ (x = pb ∧ y = pc) ∨ (x = pc ∧ y = pb) := by
  show (gUnion (gUnion (gUnion (⊥ : SimpleGraph Unit)ᶜ (⊥ : SimpleGraph Unit))ᶜ
    (⊥ : SimpleGraph Unit))ᶜ (⊥ : SimpleGraph Unit)).Adj x y ↔ _
  rcases x with ((⟨⟩ | ⟨⟩) | ⟨⟩) | ⟨⟩ <;> rcases y with ((⟨⟩ | ⟨⟩) | ⟨⟩) | ⟨⟩ <;>
    simp [SimpleGraph.compl_adj, pa, pb, pc]

lemma peirce_labels :
    (peirce p q).toGraph.label pa = .neg p ∧ (peirce p q).toGraph.label pb = .pos q ∧
      (peirce p q).toGraph.label pc = .neg p ∧ (peirce p q).toGraph.label pd = .pos p :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The coloured graph `C`: vertices `(colour, inEdge)` with `false` = white, `true` = grey;
the only edge joins the white and the grey vertex with `inEdge = true`. -/
def peirceC : SimpleGraph (Bool × Bool) where
  Adj x y := x.2 = true ∧ y.2 = true ∧ x.1 ≠ y.1
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

/-- Two colour classes: white and grey. -/
def peirceColouring : Setoid (Bool × Bool) where
  r x y := x.1 = y.1
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

lemma mem_colourClass_peirce {v x : Bool × Bool} :
    x ∈ colourClass peirceColouring v ↔ v.1 = x.1 := Iff.rfl

/-- The map `h`: the white–grey edge goes to the edge `p̄ — p̄`, the isolated vertices to `p`. -/
def peirceH : Bool × Bool → PV
  | (false, true) => pa
  | (true, true) => pc
  | (_, false) => pd

lemma peirceC_isCograph : IsCograph peirceC := by
  refine isCograph_iff.mpr ⟨⟨(true, true)⟩, fun v w x y hp => ?_⟩
  have hvx := hp.ne.2.1
  obtain ⟨⟨hv2, -, hvw⟩, ⟨-, hx2, hwx⟩, -⟩ := hp
  have key : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
  exact hvx (Prod.ext (key _ _ _ hvw hwx) (hv2.trans hx2.symm))

lemma peirce_isNice : IsNice peirceC peirceColouring := by
  refine ⟨fun v => ?_, fun U hU hM => ?_⟩
  · have hsub : colourClass peirceColouring v ⊆ {(v.1, true), (v.1, false)} := by
      rintro ⟨a, b⟩ hab
      rw [mem_colourClass_peirce] at hab
      subst hab
      cases b <;> simp
    calc (colourClass peirceColouring v).ncard
        ≤ ({(v.1, true), (v.1, false)} : Set (Bool × Bool)).ncard := Set.ncard_le_ncard hsub
      _ = 2 := Set.ncard_pair (by simp)
  · obtain ⟨⟨u, hu⟩, hm⟩ := hM
    have hmem : (u.1, false) ∈ U := (hU u hu).2 (mem_colourClass_peirce.mpr rfl)
    obtain ⟨w, ⟨-, hw⟩, -⟩ := hm _ hmem
    exact Bool.false_ne_true hw.1

lemma peirce_isSkewFibration : IsSkewFibration peirceC (peirce p q).toGraph.G peirceH := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ ⟨h1, h2, h3⟩ <;>
      simp_all [peirce_adj, peirceH, pa, pb, pc]
  · rintro ⟨_ | _, _ | _⟩ (w : PV) h <;> rw [peirce_adj] at h
    · simp [peirceH] at h
    · refine ⟨(true, true), ⟨rfl, rfl, by decide⟩, ?_⟩
      rw [peirce_adj]
      rcases w with ((⟨⟩ | ⟨⟩) | ⟨⟩) | ⟨⟩ <;> simp [peirceH] at h ⊢
    · simp [peirceH] at h
    · refine ⟨(false, true), ⟨rfl, rfl, by decide⟩, ?_⟩
      rw [peirce_adj]
      rcases w with ((⟨⟩ | ⟨⟩) | ⟨⟩) | ⟨⟩ <;> simp [peirceH] at h ⊢

lemma peirce_axiomatic (v : Bool × Bool) :
    IsAxiomatic (peirce p q).toGraph.label peirceH (colourClass peirceColouring v) := by
  right
  refine ⟨v, (v.1, !v.2), ?_, ?_, ?_⟩
  · rcases v with ⟨_ | _, _ | _⟩ <;> decide
  · ext x
    rw [mem_colourClass_peirce]
    rcases v with ⟨_ | _, _ | _⟩ <;> rcases x with ⟨_ | _, _ | _⟩ <;> simp
  · rcases v with ⟨_ | _, _ | _⟩
    · exact ⟨p, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨p, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨p, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨p, Or.inr ⟨rfl, rfl⟩⟩

/-- **The combinatorial proof of Peirce's law** `((p ⇒ q) ⇒ p) ⇒ p` drawn in the introduction. -/
def peirceProof : (peirce p q).CombinatorialProof where
  W := Bool × Bool
  C := peirceC
  colouring := peirceColouring
  h := peirceH
  isCograph := peirceC_isCograph
  isColouring := fun _ _ hxy hadj => hadj.2.2 hxy
  isNice := peirce_isNice
  isSkewFibration := peirce_isSkewFibration p q
  axiomatic := peirce_axiomatic p q

end PeirceExample

end PWS
