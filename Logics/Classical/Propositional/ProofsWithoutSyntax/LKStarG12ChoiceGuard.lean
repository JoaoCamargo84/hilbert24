import ProofsWithoutSyntax.LKStarG12Last

/-!
# Prescribed choices and a literal that cannot be bypassed
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {X : Linking Γ} {Y : Linking Δ} {P : Addr → Prop}
  {c : Addr} {S : Set Loc} {x : ℕ} {s : Bool} {p : X.ι → Bool} {q : Y.ι → Bool}

/-- Fix any finite stable prescription on the other roots. -/
structure Prescription (Ω : ASeq) (c : Addr) (S : Set Loc) : Prop where
  fin : S.Finite
  stable : IsStable (raw Ω) S
  away : ∀ a ∈ S, a.1 ≠ c

def RedAt (P : Addr → Prop) (X : Linking Γ) (p : X.ι → Bool) (c : Addr) (S : Set Loc) :=
  ∃ M, Resolved P X M ∧ restSites P X M c ⊆ S ∧ ∃ i ∈ M, p i = true

def SkipAt (P : Addr → Prop) (X : Linking Γ) (c : Addr) (S : Set Loc) :=
  ∃ M, M.Nonempty ∧ Resolved P X M ∧ ¬ X.Reaches M c ∧
    IsStable (raw Γ) (boundary P X M ∪ S)

lemma Prescription.force (a : Prescription Ω c S) (u : SameOff c Γ Ω)
    (l : X.Lax) (no : ¬ SkipAt P X c S) :
    ∃ M, Resolved P X M ∧ X.Reaches M c ∧ IsStable (raw Ω) (restSites P X M c ∪ S) := by
  obtain ⟨M,n,g,b⟩ := resolve_lax l P a.fin (fun i m j k h =>
    a.stable m k ((raw_congr (u i.1 (a.away i m))).mp h))
  refine ⟨M,g,by_contra fun d => no ⟨M,n,g,d,b⟩,?_⟩
  have sub : restSites P X M c ∪ S ⊆ boundary P X M ∪ S :=
    fun _ m => m.imp (fun h => h.1) id
  exact fun i m _ k e => b (sub m) (sub k)
    ((raw_congr (u i.1 (m.elim (·.2) (a.away i)))).mpr e)

theorem guarded_insert (f : Facing Γ Δ Ω c c x s)
    (u : SameOff c Γ Ω) (v : SameOff c Δ Ω) (a : Prescription Ω c S)
    (l : X.Lax) (r : Y.Lax) (need : Needed P Y c q)
    (k : (RedAt P X p c S ∧ ¬ SkipAt P Y c S) ∨ (RedAt P Y q c S ∧ ¬ SkipAt P X c S)) :
    Extra P (X.insert Y f) (joint X Y c s p q) := by
  rcases k with ⟨⟨M,g,t,w⟩,d⟩ | ⟨⟨N,g,t,w⟩,d⟩
  · obtain ⟨N,b,j,h⟩ := a.force v r d
    refine blend_host f g b ?_ j w
    rw [Set.union_comm]
    have sub := Set.union_subset_union (Set.Subset.refl (restSites P Y N c)) t
    exact fun _ m _ n => h (sub m) (sub n)
  · obtain ⟨M,b,j,h⟩ := a.force u l d
    refine blend_guest f b g ?_ j (need _ g w) w
    have sub := Set.union_subset_union (Set.Subset.refl (restSites P X M c)) t
    exact fun _ m _ n => h (sub m) (sub n)

variable {U V : Linking Γ} {b : Bool} {t : V.ι → Bool}

/-- A loss requires a bypass on the opposite projection for *every*
prescription supporting a late-only couple. -/
theorem loss_bypass (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (l : V.Lax) (k : Block P U V t c b)
    (loss : ¬ Ahead P (U.literal h b).core (V.literal h b))
    (a : Prescription (Function.update Γ c none) c S)
    (d : Bool) (w : RedAt P (V.project h d) (fun i => t i.val) c S) :
    SkipAt P (V.project h (!d)) c S := by
  by_contra n
  have e := k.image.tagged
  apply loss
  suffices Ahead P (U.literal h b) (V.literal h b) from this.keep _
  cases b
  · refine ⟨_,(e.project h false).insert_with (· || ·) rfl (e.project h true) facing_first,?_⟩
    refine guarded_insert (p:=fun i : (V.project h false).ι => t i.val) facing_first update_same update_same a
      (project_lax l h false) (project_lax l h true) (needed_project h true k.confined) ?_
    cases d
    · exact .inl ⟨w,n⟩
    · exact .inr ⟨w,n⟩
  · refine ⟨_,(e.project h true).insert_with (· || ·) rfl (e.project h false) facing_second,?_⟩
    refine guarded_insert (p:=fun i : (V.project h true).ι => t i.val) facing_second update_same update_same a
      (project_lax l h true) (project_lax l h false) (needed_project h false k.confined) ?_
    cases d
    · exact .inr ⟨w,n⟩
    · exact .inl ⟨w,n⟩

end PWS.LKStar.G12.Outer
