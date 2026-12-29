import ProofsWithoutSyntax.LKStarG12Bound

/-!
# The maximum over all results

The maximum is over *all* final runs. Its upper bound descends along
arbitrary prefixes, including a different choice of host. If the maximum
is attained early, any matching late run has exactly that many live links.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Image (Annals)
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A : Formula} {c i j : Addr} {s t u : State} {n : ℕ}

/-- An upper bound on the number of couples at *every* final state. -/
def Ceiling (s : State) (n : ℕ) : Prop :=
  ∀ ⦃t⦄, Run s t → Final t → count t.X ≤ n

theorem peak (o : s.Ok) : ∃ t, Run s t ∧ Final t ∧ Ceiling s (count t.X) := by
  let P (m : ℕ) := ∃ t, Run s t ∧ Final t ∧ count t.X = m
  obtain ⟨u,r,f⟩ := run_extends o
  have hu : P (count u.X) := ⟨u,r,f,rfl⟩
  obtain ⟨t,a,b,k⟩ := Nat.findGreatest_spec (run_bound o r) hu
  refine ⟨t,a,b,fun v p q => ?_⟩
  rw [k]
  exact Nat.le_findGreatest (run_bound o p) (show P (count v.X) from ⟨v,p,q,rfl⟩)

lemma Ceiling.along (h : Ceiling s n) (r : Run s t) : Ceiling t n :=
  fun _ p => h (r.trans p)

lemma Ceiling.reduce (h : Ceiling s n) (r : Relation.ReflTransGen Reduce s t) :
    Ceiling t n :=
  h.along (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r)

lemma Ceiling.core (h : Ceiling s n) (e : s.cuts = ∅) : count s.X.core ≤ n := by
  obtain ⟨u,r,_,k,l,i⟩ := collect_run s
  exact i.card.le.trans (h (Relation.ReflTransGen.mono (p:=Step)
    (fun _ _ => Or.inr) _ _ r) ⟨k.trans e,l⟩)

/-- This form allows arbitrary pair invariants to be carried along the early run. -/
theorem early_peak (o : s.Ok) (l : s.X.Lax) (e : s.rest = Ω)
    (h : ∀ Z : Annals Ω, Outcome s Z → Early s Z) :
    ∃ t, Relation.ReflTransGen Eager s t ∧ Final t ∧ Ceiling s (count t.X) := by
  obtain ⟨u,r,f,b⟩ := peak o
  obtain ⟨Z,i,p⟩ := maximal_run o l e r ((normal_iff (r.sound o l).1).mpr f)
  obtain ⟨t,q,k,j⟩ := h Z p
  have eq : count u.X = count t.X := i.card.trans j.card.symm
  exact ⟨t,q,k,eq ▸ b⟩

end PWS.LKStar.G12.Outer
