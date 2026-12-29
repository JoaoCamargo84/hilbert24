import ProofsWithoutSyntax.LKStarG12LastSupport

/-!
# A resolved discrepancy persists at the last active literal
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ : ASeq} {U V : Linking Γ} {P : Addr → Prop} {c : Addr} {x : ℕ} {d b : Bool}
  {p : V.ι → Bool}

theorem last_literal (h : Γ c = some (conj (lit x d) (lit x (!d))))
    (n : ¬ P c) (last : LastAt P Γ c) (l : U.Lifts Set.univ)
    (hit : U.Reaches Set.univ c) (k : Block P U V p c b) :
    Ahead P (U.literal h b).core (V.literal h b) := by
  have a := k.image.tagged
  have t (q : Bool) : Touch P (V.project h q) c := by
    have lit : Function.update Γ c (some (cond q (lit x (!d)) (lit x d))) c =
        some (lit x (cond q (!d) d)) := by rw [Function.update_self]; cases q <;> rfl
    exact (last_touch (last.update _) lit (active_projection l hit h q)).image (a.project h q)
  have w := k.extra.project h n
  suffices Ahead P (U.literal h b) (V.literal h b) from this.keep _
  cases b
  · refine ⟨_,(a.project h false).insert_with (· || ·) rfl (a.project h true) facing_first,?_⟩
    exact last_insert facing_first (last.update _) (last.update _) (t false) (t true)
      (needed_project h true k.confined) w
  · refine ⟨_,(a.project h true).insert_with (· || ·) rfl (a.project h false) facing_second,?_⟩
    exact last_insert facing_second (last.update _) (last.update _) (t true) (t false)
      (needed_project h false k.confined) w.symm

/-- A loss cannot occur at a singleton set of pending cuts. -/
theorem loss_has_other {r : State} (loss : Loss r) (o : r.Ok) (l : r.X.Lax) :
    ∃ (Γ : ASeq) (K : Finset Addr) (U V : Linking Γ) (c : Addr) (x : ℕ) (d b : Bool)
      (h : Γ c = some (conj (lit x d) (lit x (!d)))) (p : V.ι → Bool) (u w : State),
    Matched r ⟨Γ,K,U⟩ ⟨Γ,K,V⟩ ∧ c ∈ K ∧ (∃ z ∈ K, z ≠ c) ∧ U.Lifts Set.univ ∧
    Block (fixed r) U V p c b ∧ (∀ q, Uses U c q) ∧
    u.Γ = Function.update Γ c none ∧ u.cuts = K.erase c ∧ (U.literal h b).Iso u.X ∧
    Relation.ReflTransGen Eager u w ∧ Final w ∧ 0 < count w.X ∧ Ceiling r (count w.X) ∧
    ¬ Ahead (fixed r) (U.literal h b).core (V.literal h b) := by
  obtain ⟨Γ,K,U,V,c,x,d,b,h,p,u,w,g,m,f,k,a,tail⟩ := loss
  refine ⟨Γ,K,U,V,c,x,d,b,h,p,u,w,g,m,?_,f,k,a,tail⟩
  by_contra no
  have e := (g.sound o l).2.1
  have n : ¬ fixed r c := fun r => (fixed_off e m c r).1 rfl
  have last : LastAt (fixed r) Γ c :=
    fun z j y => (fixed_iff e j).mpr (fun t => no ⟨z,t,y⟩)
  obtain ⟨v,hit⟩ := a false
  exact tail.2.2.2.2.2.2.2 (last_literal h n last f ⟨v,Set.mem_univ _,hit.1⟩ k)

end PWS.LKStar.G12.Outer
