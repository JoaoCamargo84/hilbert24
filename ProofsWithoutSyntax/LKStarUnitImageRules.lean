import ProofsWithoutSyntax.LKStarUnitImageListed

/-! G7c. Count the three kinds of rule occurrence directly on the original
list derivation. The two disjuncts of or₂ come from the same premise. -/

namespace PWS.LKStar.Units.Image

variable {Δ : Seq}

def nullaries : {Δ : Seq} → Deriv Δ → ℕ
  | _, .one | _, .ax _ => 1
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => nullaries p
  | _, .and p q | _, .mix p q => nullaries p + nullaries q

def tensorsIn : {Δ : Seq} → Deriv Δ → ℕ
  | _, .one | _, .ax _ => 0
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => tensorsIn p
  | _, .and p q => tensorsIn p + tensorsIn q + 1
  | _, .mix p q => tensorsIn p + tensorsIn q

lemma syntax_balance (p : Deriv Δ) :
    nullaries p = 1 + tensorsIn p + Perm.derivMixes p := by
  induction p <;> simp only [nullaries,tensorsIn,Perm.derivMixes] at * <;> omega

lemma nullaries_eq (p : Deriv Δ) : nullaries p = Nat.card p.Wire := by
  induction p with
  | ax | one => exact (Nat.card_unique (α := Unit)).symm
  | ex _ _ ih | or₀ _ _ ih | or₁ _ _ ih | or₂ _ ih | ctr _ _ ih => exact ih
  | and p q i j | mix p q i j =>
    change nullaries p + nullaries q = Nat.card (p.Wire ⊕ q.Wire)
    rw [i,j,Nat.card_sum]

theorem rule_counts {X : Listed Δ} {p : Deriv Δ}
    (i : X.toData.Iso (toCombinatorialProof p).toData) :
    pairs (address X) + singles (address X) = nullaries p ∧
    joins (address X) = tensorsIn p := by
  obtain ⟨_,d,f,_⟩ := realizes_of_iso i
  have a : pairs (address X) + singles (address X) = nullaries p := by
    rw [nullaries_eq,d.card,← Nat.card_congr f]
    exact Nat.card_congr (Perm.toPTWire p (Perm.roots Δ.length))
  have b := list_balance i
  have c := syntax_balance p
  exact ⟨a,by omega⟩

lemma singles_eq (p : Deriv Δ) :
    singles (address (toCombinatorialProof p)) =
    Fintype.card {w : p.Wire // p.varOf w = none} := by
  let S := {u : Vertex p | (slotsEquiv Δ (leaf p u)).label = .one}
  have eq (x : Vertex p) : x ∈ S ↔ p.varOf x.val.1 = none := by
    change (slotsEquiv Δ (leaf p x)).label = .one ↔ _
    rw [slots_label,leaf_label]
    cases h : p.varOf x.val.1 <;> cases b : x.val.2 <;> simp [Graph.unitLabel,h,b]
  change S.ncard = _
  rw [← Nat.card_eq_fintype_card,← Set.ncard_univ]
  refine Set.ncard_congr (fun x m => ⟨x.val.1,(eq x).mp m⟩) (fun _ _ => trivial) ?_ ?_
  · have sign (x : Vertex p) (m : x ∈ S) : x.val.2 = false := by
      have k : hasEnd (p.varOf x.val.1) x.val.2 := x.property
      rw [(eq x).mp m] at k
      simpa [hasEnd] using k
    intro x y a b h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h) ((sign x a).trans (sign y b).symm))
  · rintro ⟨w,h⟩ _
    exact ⟨first p.varOf w,(eq _).mpr h,rfl⟩

theorem counted_path {X : Listed Δ} {p q : Deriv Δ}
    (a : X.toData.Iso (toCombinatorialProof p).toData)
    (b : X.toData.Iso (toCombinatorialProof q).toData) :
    Perm.StarPath (Perm.erase p).concl (Perm.derivMixes p) (Perm.erase p) (Perm.erase q) :=
  (Perm.annalsIso_iff_starPath p q rfl).mp
    (LKStar.Image.iso_trans (LKStar.Image.iso_symm a) b)

end PWS.LKStar.Units.Image
