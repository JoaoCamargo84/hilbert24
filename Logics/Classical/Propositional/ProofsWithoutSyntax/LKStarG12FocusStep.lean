import ProofsWithoutSyntax.LKStarG12Focused

/-!
# The other child remains unsupported in the selected layer
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ : ASeq} {A B D E : Formula} {c d : Addr} {s t : State} {x : ℕ} {b : Bool}
  {X : Linking Γ} {K : Finset Addr}

lemma Focus.project (a : Focus (· ≠ c) X d (X.avoids c (!b))) (h : Γ c = some (conj A B))
    (fr : Fresh Γ c) : Focus (Elsewhere c) (X.project h b) d Set.univ := by
  have w : Focus (· ≠ c) (X.project h b) d Set.univ :=
    a.move (transfer_project X h b (fun m => m rfl))
      (fun _ k e _ => e.symm ▸ k.property)
  obtain ⟨M,i,f,u⟩ := w
  have fixed {z} (n : Function.update Γ c (some (cond b B A)) z ≠ none) (p : z ≠ c) :
      Elsewhere c z := by
    rw [Function.update_of_ne p] at n
    exact ⟨p,fr.off n⟩
  refine ⟨M,fun t m => fixed ((X.project h b).leaf t).live (i t m),f,fun N o _ => u N ?_
    (Set.subset_univ _)⟩
  intro t m y p r
  exact o m (fixed (raw_leaf r).2.choose_spec.live p) r

theorem focus_literal (X : Linking Γ) {s : Bool}
    (h : Γ c = some (conj (lit x s) (lit x (!s)))) (q b : Bool)
    (a : Focus (Elsewhere c) (X.project h b) d Set.univ)
    (k : ∃ u, ((X.project h q).loc u).1 = c) :
    Focus (Elsewhere c) (X.literal h q) d Set.univ := by
  obtain ⟨v,p⟩ := k
  cases q <;> cases b
  · exact a.transfer (transfer_host _ _ facing_first (elsewhere_self c) update_ctx)
  · exact a.transfer (transfer_guest _ _ facing_first (elsewhere_self c) update_ctx
      ⟨v.1,(X.project h false).hits_complete facing_first.first v p⟩)
  · exact a.transfer (transfer_guest _ _ facing_second (elsewhere_self c) update_ctx
      ⟨v.1,(X.project h true).hits_complete facing_second.first v p⟩)
  · exact a.transfer (transfer_host _ _ facing_second (elsewhere_self c) update_ctx)

theorem focus_or (X : Linking Γ) (f : Fresh Γ c)
    (h : Γ c = some (conj (disj A B) (conj D E))) (b : Bool)
    (a : Focus (Elsewhere c) (X.project h b) d Set.univ) :
    Focus (Elsewhere c) (X.reduceOr f h) d Set.univ := by
  unfold reduceOr
  cases b
  · refine Focus.transfer ?_ (transfer_left _ _ _ _ (elsewhere_high c) split_ctx)
    refine Focus.transfer ?_ (transfer_left _ _ _ _ (elsewhere_low c) split_ctx)
    exact a.transfer (transfer_open X f h false rfl
      (elsewhere_self c) (elsewhere_low c) (elsewhere_high c))
  · refine Focus.transfer ?_ (transfer_right _ _ _ _ (elsewhere_self c) split_project_ctx)
    exact a.transfer (transfer_project _ _ _ (elsewhere_self c))

theorem focus_and (X : Linking Γ) (f : Fresh Γ c)
    (h : Γ c = some (conj (conj A B) (disj D E))) (b : Bool)
    (a : Focus (Elsewhere c) (X.project h b) d Set.univ) :
    Focus (Elsewhere c) (X.reduceAnd f h) d Set.univ := by
  unfold reduceAnd
  cases b
  · refine Focus.transfer ?_ (transfer_left _ _ _ _ (elsewhere_self c) split_project_ctx)
    exact a.transfer (transfer_project _ _ _ (elsewhere_self c))
  · refine Focus.transfer ?_ (transfer_right _ _ _ _ (elsewhere_high c) split_ctx)
    refine Focus.transfer ?_ (transfer_right _ _ _ _ (elsewhere_low c) split_ctx)
    exact a.transfer (transfer_open X f h true rfl
      (elsewhere_self c) (elsewhere_low c) (elsewhere_high c))

/-- Generic second step, before any collection. -/
theorem focus_step (h : s.Γ c = some (conj A B)) (m : d ∈ s.cuts) (ne : d ≠ c)
    (b : Bool) (a : Focus (Elsewhere c) (s.X.project h b) d Set.univ)
    (hit : ∀ x p, A = lit x p → ∀ q, ∃ u, ((s.X.project h q).loc u).1 = c)
    (only : ∀ z ∈ s.cuts, z ≠ c → z = d)
    (r : Cut s c t) : Missing t.X t.cuts := by
  have sm (z) (m : z ∈ s.cuts.erase c) (_ : Elsewhere c z) : z = d :=
    only z (Finset.mem_of_mem_erase m) (Finset.ne_of_mem_erase m)
  have big (z) (m : z ∈ insert (0::c) (insert (1::c) (s.cuts.erase c))) (e : Elsewhere c z) :
      z = d := by
    rcases Finset.mem_insert.mp m with h|k
    · exact (e.2.1 h).elim
    rcases Finset.mem_insert.mp k with h|k
    · exact (e.2.2 h).elim
    exact sm z k e
  have mem := Finset.mem_erase.mpr ⟨ne,m⟩
  obtain ⟨Θ,K,V⟩ := t
  cases r with
  | orAnd U W f h' out cuts iso =>
    cases Option.some.inj (h.symm.trans h')
    cases out
    exact ((focus_or _ f h' b a).missing (cuts.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem mem)) (cuts.symm ▸ big)).iso iso
  | andOr U W f h' out cuts iso =>
    cases Option.some.inj (h.symm.trans h')
    cases out
    exact ((focus_and _ f h' b a).missing (cuts.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem mem)) (cuts.symm ▸ big)).iso iso
  | literal x p q h' out cuts iso =>
    cases Option.some.inj (h.symm.trans h')
    cases out
    exact ((focus_literal _ h' q b a (hit x p rfl q)).missing (cuts.symm ▸ mem) (cuts.symm ▸ sm)).iso iso

lemma focus_child (h : Γ c = some (conj A B)) (k : Fresh Γ c)
    (m : d ∈ K) (ne : d ≠ c) (only : ∀ z ∈ K, z ≠ c → z = d)
    (b : Bool) (a : Focus (· ≠ c) X d (X.avoids c (!b)))
    (o : Occupied X c) (s : Cut ⟨Γ,K,X⟩ c t) : Missing t.X t.cuts :=
  focus_step h m ne b (a.project h k) (fun _ _ _ => o.hit h) only s

end PWS.LKStar.G12.Outer
