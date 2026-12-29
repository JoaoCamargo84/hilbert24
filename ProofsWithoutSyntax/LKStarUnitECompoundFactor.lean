import ProofsWithoutSyntax.LKStarUnitECompoundPrincipal

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Existence of finite local factorizations

A factor mentions only cells. No proof tree is a parameter to a cut.
An axiom requires the very same name at its two sites, and a truth axiom
has one name at one site. Tensor introduces one cross join. The two sum
inputs keep their original names. -/

open Cell
variable {x y z : Slot} {l m : Rows} {Γ Δ : Seq}

inductive Factor : Rows → Prop
  | one (i : ℕ) : Factor [hit (truth i)]
  | ax (a i : ℕ) : Factor [hit (atom a false i),hit (atom a true i)]
  | perm {l m : Rows} : l.Perm m → Factor l → Factor m
  | gap (A : Formula) {l : Rows} : Factor l → Factor (.gap A :: l)
  | par {x y : Slot} {l : Rows} : Factor (x :: y :: l) → Factor (par x y :: l)
  | sum {x y z : Slot} {l : Rows} : AddCell x y z → x.val ≠ none → y.val ≠ none →
      Factor (x :: y :: l) → Factor (z :: l)
  | tensor (a b : Val ℕ) {l m : Rows} : Factor (hit a :: l) → Factor (hit b :: m) →
      Factor (hit (Perm.andVal a b) :: (l ++ m))
  | mix {l m : Rows} : Factor l → Factor m → Factor (l ++ m)

lemma exchange_vals (s : Swap Γ Δ) (n : Net ℕ Γ) :
    (vals n).Perm (vals (Forest.exchange s n)) := by
  induction s with
  | here => exact .swap ..
  | keep _ ih => exact .cons _ (ih n.2)

theorem factor_annotate (p : Deriv Γ) (f : p.Wire → ℕ) :
    Factor ((vals (annotate p f)).map hit) := by
  induction p with
  | one => exact .one (f ())
  | ax a => exact .ax a (f ())
  | ex s p ih => exact .perm ((exchange_vals s (annotate p f)).map hit) (ih f)
  | or₀ B p ih =>
    exact .par (.perm (.swap ..) (.gap B (ih f)))
  | or₁ A p ih => exact .par (.gap A (ih f))
  | or₂ p ih => exact .par (ih f)
  | and p q l r =>
    simp only [annotate,vals,vals_append,List.map_cons,List.map_append]
    exact .tensor _ _ (l (f ∘ Sum.inl)) (r (f ∘ Sum.inr))
  | mix p q l r =>
    simp only [annotate,vals_append,List.map_append]
    exact .mix (l (f ∘ Sum.inl)) (r (f ∘ Sum.inr))
  | ctr c p ih =>
    cases c <;> exact .sum (.plus _ _ _) (by simp [Cell.val]) (by simp [Cell.val]) (ih f)

lemma factor_fill (l p : Rows) (h : Factor (p ++ (live l).map hit)) : Factor (p ++ l) := by
  induction l generalizing p with
  | nil => exact h
  | cons x l ih =>
    cases x with
    | gap A => exact .perm List.perm_middle.symm (.gap A (ih p h))
    | hit v =>
      rw [live_hit,List.map_cons] at h
      simpa using ih (p ++ [hit v]) (by simpa using h)

theorem Sound.factor (s : Sound l) : Factor l := by
  obtain ⟨p,f,e⟩ := s.build
  have h := factor_annotate p f
  rw [e,vals_pack] at h
  exact factor_fill l [] h

end PWS.LKStar.Units.Structural.Compound
