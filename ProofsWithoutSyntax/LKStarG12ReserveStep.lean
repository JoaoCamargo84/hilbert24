import ProofsWithoutSyntax.LKStarG12Reserve

/-!
# A witness from an untouched sibling

A reserve in one projection suffices. The other projection can be
arbitrary. For a literal step with the reserve on the guest side, one
host is needed to make a copy.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ : ASeq} {A B D E : Formula} {c d : Addr} {s t : State}

lemma split_ctx :
    ∀ z, Elsewhere c z → split Γ c A B z = split Γ c D E z :=
  fun _ e => (split_off e.1 e.2).trans (split_off e.1 e.2).symm

lemma split_project_ctx :
    ∀ z, Elsewhere c z → split Γ c A B z =
      Function.update (Function.update Γ c (some D)) c (some E) z := by
  intro z e
  rw [split_off e.1 e.2,Function.update_of_ne e.1,Function.update_of_ne e.1]

theorem reserve_or (X : Linking Γ) (f : Fresh Γ c)
    (h : Γ c = some (conj (disj A B) (conj D E))) (b : Bool)
    (a : Reserve (Elsewhere c) (X.project h b) d) :
    Reserve (Elsewhere c) (X.reduceOr f h) d := by
  unfold reduceOr
  cases b
  · refine Reserve.transfer ?_ (transfer_left _ _ _ _ (elsewhere_high c) split_ctx)
    refine Reserve.transfer ?_ (transfer_left _ _ _ _ (elsewhere_low c) split_ctx)
    exact a.transfer (transfer_open X f h false rfl
      (elsewhere_self c) (elsewhere_low c) (elsewhere_high c))
  · refine Reserve.transfer ?_ (transfer_right _ _ _ _ (elsewhere_self c) split_project_ctx)
    exact a.transfer (transfer_project _ _ _ (elsewhere_self c))

theorem reserve_and (X : Linking Γ) (f : Fresh Γ c)
    (h : Γ c = some (conj (conj A B) (disj D E))) (b : Bool)
    (a : Reserve (Elsewhere c) (X.project h b) d) :
    Reserve (Elsewhere c) (X.reduceAnd f h) d := by
  unfold reduceAnd
  cases b
  · refine Reserve.transfer ?_ (transfer_left _ _ _ _ (elsewhere_self c) split_project_ctx)
    exact a.transfer (transfer_project _ _ _ (elsewhere_self c))
  · refine Reserve.transfer ?_ (transfer_right _ _ _ _ (elsewhere_high c) split_ctx)
    refine Reserve.transfer ?_ (transfer_right _ _ _ _ (elsewhere_low c) split_ctx)
    exact a.transfer (transfer_open X f h true rfl
      (elsewhere_self c) (elsewhere_low c) (elsewhere_high c))

/-- Generic second step, before any collection. -/
theorem reserve_step (h : s.Γ c = some (conj A B)) (m : d ∈ s.cuts) (ne : d ≠ c)
    (b : Bool) (a : Reserve (Elsewhere c) (s.X.project h b) d)
    (hit : ∀ x p, A = lit x p → ∀ q, ∃ u, ((s.X.project h q).loc u).1 = c)
    (r : Cut s c t) : GapAt t.X t.cuts := by
  have mem := Finset.mem_erase.mpr ⟨ne,m⟩
  obtain ⟨Θ,K,V⟩ := t
  cases r with
  | orAnd U W f h' out cuts iso =>
    cases Option.some.inj (h.symm.trans h')
    cases out
    exact ((reserve_or _ f h' b a).gap (cuts.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem mem))).iso iso
  | andOr U W f h' out cuts iso =>
    cases Option.some.inj (h.symm.trans h')
    cases out
    exact ((reserve_and _ f h' b a).gap (cuts.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem mem))).iso iso
  | literal x p q h' out cuts iso =>
    cases Option.some.inj (h.symm.trans h')
    cases out
    exact ((reserve_literal _ h' q b a (hit x p rfl q)).gap (cuts.symm ▸ mem)).iso iso

end PWS.LKStar.G12.Outer
