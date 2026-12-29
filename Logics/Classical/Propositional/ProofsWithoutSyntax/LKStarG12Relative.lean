import ProofsWithoutSyntax.LKStarG12Chase

/-!
# Choosing a maximal clique outside a given set of couples
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ : ASeq} {X : Linking Γ} {H : Set X.ι}

/-- Choose the tokens on all couples outside H. Some full maximal
clique contains a chosen token outside H and no unchosen token there. -/
lemma choice_outside (ne : Hᶜ.Nonempty) (d : X.ι → Bool) :
    ∃ Q, IsClause X.Cᶜ Q ∧ (∃ u ∈ Q, u.1 ∉ H) ∧ ∀ u ∈ Q, u.1 ∉ H → u.2 = d u.1 := by
  let Y := X.keep Hᶜ
  have : Nonempty Y.ι := ne.to_subtype
  obtain ⟨I,k,p⟩ := choice_clique Y.p4 Y.col Y.nice (fun i => d i.val)
  let f (u : Token Y.ι) : Token X.ι := (u.1.val,u.2)
  have inj : Function.Injective f := fun _ _ e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : Token X.ι => z.2) e)
  have a (u v) : X.Cᶜ.Adj (f u) (f v) ↔ Y.Cᶜ.Adj u v := by
    rw [SimpleGraph.compl_adj,SimpleGraph.compl_adj,inj.ne_iff]
    rfl
  obtain ⟨Q,s,max⟩ := extend_clause (G:=X.Cᶜ) (S:=f '' I) (by
    rintro _ ⟨u,m,rfl⟩ _ ⟨v,n,rfl⟩ e
    exact k.1 m n ((a u v).mp e))
  obtain ⟨u,m⟩ := k.nonempty
  refine ⟨Q,max,⟨f u,s ⟨u,m,rfl⟩,u.1.property⟩,?_⟩
  rintro ⟨i,b⟩ n t
  let v : Token Y.ι := (⟨i,t⟩,b)
  have inI : v ∈ I := by
    by_contra no
    obtain ⟨w,h,e⟩ := (isClause_iff.mp k).2 v no
    exact max.1 n (s ⟨w,h,rfl⟩) ((a v w).mpr e)
  exact p v inI

end PWS.LKStar.G12.Outer
