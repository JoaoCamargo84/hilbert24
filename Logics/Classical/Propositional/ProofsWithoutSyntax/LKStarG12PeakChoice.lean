import ProofsWithoutSyntax.LKStarG12Permanent

/-!
# A maximal early run has a clean choice at every matched prefix
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {r s t u v w : State}

theorem Permanent.next (o : r.Ok) (l : r.X.Lax) (g : Matched r s t)
    (a : Permanent (fixed r) s.X.core t.X) (f : s.X.Lifts Set.univ)
    (k : Together s t u v) : Permanent (fixed r) u.X.core v.X := by
  obtain ⟨_,ctx,_⟩ := g.sound o l
  have e := a.pre (core_self f).symm
  cases k with
  | orAnd m A B fr h out _ iso =>
    have b := e.reduceOr fr h (fixed_away ctx m fr)
    obtain ⟨Θ,J,Z⟩ := u
    cases out
    exact (b.pre iso.symm).keep _
  | andOr m A B fr h out _ iso =>
    have b := e.reduceAnd fr h (fixed_away ctx m fr)
    obtain ⟨Θ,J,Z⟩ := u
    cases out
    exact (b.pre iso.symm).keep _
  | @literal Γ K U V c y m x d b h out _ iso =>
    have n : ¬ fixed r c := fun k => (fixed_off ctx m c k).1 rfl
    have a := e.literal n h b
    obtain ⟨Θ,J,Z⟩ := u
    cases out
    exact (a.pre iso.symm).keep _

theorem Permanent.not_peak (o : r.Ok) (l : r.X.Lax) (a : Permanent (fixed r) s.X.core t.X)
    (g : Matched r s t) (path : Relation.ReflTransGen Eager s w)
    (f : Final w) (hi : Ceiling r (count w.X)) : False := by
  induction path using Relation.ReflTransGen.head_induction_on generalizing t with
  | refl =>
    have n : t.cuts = ∅ := g.embeds.2.1.symm.trans f.1
    obtain ⟨_,ctx,_⟩ := g.sound o l
    have all (z) (k : t.Γ z ≠ none) : fixed r z :=
      (fixed_iff ctx k).mpr (by rw [n]; exact Finset.notMem_empty _)
    have bound := (hi.reduce g.late).core n
    obtain ⟨Γ,J,X⟩ := w
    obtain ⟨Δ,K,Y⟩ := t
    have eq : Γ = Δ := g.embeds.1
    subst Δ
    exact (not_lt.mpr bound) ((a.pre (core_self f.2).symm).finish all f.2)
  | @head s u k z ih =>
    rcases k with m|⟨f',k⟩
    · refine ih ?_ (g.collect m)
      obtain ⟨Γ,K,X⟩ := s
      obtain ⟨Δ,J,Y⟩ := u
      have e := m.1
      cases e
      exact a.pre m.core.symm
    obtain ⟨v,b⟩ := together g.embeds k
    exact ih (a.next o l g f' b) (g.next f' b)

theorem peak_choice (o : r.Ok) (l : r.X.Lax) (g : Matched r s t)
    (path : Relation.ReflTransGen Eager s w) (f : Final w) (hi : Ceiling r (count w.X))
    (p : t.X.ι → Bool) (e : Tagged s.X.core t.X p false) :
    ∃ S, Allows (fixed r) t.Γ S ∧ ¬ Coloured (fixed r) t.X p S := by
  by_contra! n
  exact Permanent.not_peak o l ⟨p,e,n⟩ g path f hi

end PWS.LKStar.G12.Outer
