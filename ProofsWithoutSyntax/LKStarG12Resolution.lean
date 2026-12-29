import ProofsWithoutSyntax.LKStarG12Initial

/-!
# Simultaneous choice at every pending conjunction

Choose a stable set of leaves at pending roots. A resolution lifts at
the other roots and uses only mutually nonadjacent pending leaves.
Any prescribed finite stable set is compatible with some nonempty
resolution. The peeling argument uses just one maximal clique, even
when several pending formulas have internal conjunctions.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ : ASeq} {X : Linking Γ} {P : Addr → Prop} {M : Set X.ι} {S : Set Loc}

/-- Locations of the tokens outside the specified context. -/
def boundary (P : Addr → Prop) (X : Linking Γ) (M : Set X.ι) : Set Loc :=
  X.loc '' {u | u.1 ∈ M ∧ ¬ P (X.loc u).1}

lemma boundary_finite (P : Addr → Prop) (X : Linking Γ) (M : Set X.ι) :
    (boundary P X M).Finite := (Set.toFinite _).image _

/-- Only the context needs lifting. At all other roots the chosen
locations form a stable set in the target. -/
structure Resolved (P : Addr → Prop) (X : Linking Γ) (M : Set X.ι) : Prop where
  lift : Off P X M
  stable : IsStable (raw Γ) (boundary P X M)

/-- The discrepancy can be witnessed within a resolution. -/
def Extra (P : Addr → Prop) (X : Linking Γ) (p : X.ι → Bool) : Prop :=
  ∃ M, Resolved P X M ∧ ∃ i ∈ M, p i = true

/-- Choose a nonempty part lifting on the context, with every other
token in a fixed set that meets the image of every maximal clique. -/
theorem peel_context [Nonempty X.ι] (h : X.Lifts Set.univ) (P : Addr → Prop)
    (meet : ∀ Q, IsClause X.Cᶜ Q → ∃ u ∈ Q, X.loc u ∈ S) :
    ∃ M, M.Nonempty ∧ Off P X M ∧ boundary P X M ⊆ S := by
  by_contra no
  push Not at no
  let ok (u : Token X.ι) := P (X.loc u).1 ∨ X.loc u ∈ S
  let N : Set X.ι := {i | ∀ s, ok (i,s)}
  let bad (J : Set X.ι) (i : X.ι) := ∃ s y, P y.1 ∧ (raw Γ).Adj (X.loc (i,s)) y ∧
    ∀ v : Token X.ι, v.1 ∈ J → X.C.Adj (i,s) v → (raw Γ).Adj (X.loc v) y
  obtain ⟨r,rank⟩ := peel bad _ N rfl fun J sub ne => by
    have k : ¬ Off P X J := by
      intro l
      apply no J ne l
      rintro _ ⟨u,⟨m,n⟩,rfl⟩
      exact (sub m u.2).resolve_left n
    unfold Off LiftsIn at k
    push Not at k
    obtain ⟨u,m,y,d,e,f⟩ := k
    exact ⟨u.1,m,u.2,y,d,e,f⟩
  have pick (i : X.ι) : ∃ s, (i ∈ N → ∃ y, P y.1 ∧ (raw Γ).Adj (X.loc (i,s)) y ∧
      ∀ v : Token X.ι, v.1 ∈ {j | j ∈ N ∧ r i ≤ r j} → X.C.Adj (i,s) v →
        (raw Γ).Adj (X.loc v) y) ∧ (i ∉ N → ¬ ok (i,s)) := by
    by_cases m : i ∈ N
    · obtain ⟨s,k⟩ := rank i m
      exact ⟨s,fun _ => k,fun n => (n m).elim⟩
    · have k : ¬ ∀ s, ok (i,s) := m
      push Not at k
      obtain ⟨s,k⟩ := k
      exact ⟨s,fun n => (m n).elim,fun _ => k⟩
  choose d low high using pick
  obtain ⟨Q,max,sel⟩ := choice_clique X.p4 X.col X.nice d
  have esc := clique_escapes X.p4 (raw_p4 Γ) (h:=X.loc)
    ⟨fun _ _ => X.hom,fun u y a => by
      obtain ⟨v,_,e⟩ := h (Set.mem_univ u.1) a
      exact ⟨v,e⟩⟩ max
  have token {u : Token X.ι} (m : u ∈ Q) : u = (u.1,d u.1) := Prod.ext rfl (sel u m)
  have inN {u} (m : u ∈ Q) (n : ok u) : u.1 ∈ N := by
    by_contra k
    have z := high u.1 k
    rw [← token m] at z
    exact z n
  obtain ⟨u,mu,good⟩ := meet Q max
  obtain ⟨i,⟨mi,qi⟩,least⟩ := Set.exists_min_image {i | i ∈ N ∧ (i,d i) ∈ Q} r (Set.toFinite _)
    ⟨u.1,inN mu (.inr good),token mu ▸ mu⟩
  obtain ⟨y,py,e,f⟩ := low i mi
  obtain ⟨v,mv,nv⟩ := esc y
  have dif : (i,d i) ≠ v := by rintro rfl; exact nv e
  have link : X.C.Adj (i,d i) v := by
    by_contra k
    exact (isClause_iff.mp max).1 qi mv ((SimpleGraph.compl_adj _ _ _).mpr ⟨dif,k⟩)
  have eq := (X.hom link).1.symm.trans e.1
  have n := inN mv (.inl (eq.symm ▸ py))
  exact nv (f v ⟨n,least v.1 ⟨n,token mv ▸ mv⟩⟩ link)

/-- The prescribed set need not be in the image of the linking. -/
theorem resolve [Nonempty X.ι] (h : X.Lifts Set.univ) (P : Addr → Prop)
    (fin : S.Finite) (stable : IsStable (raw Γ) S) :
    ∃ M, M.Nonempty ∧ Resolved P X M ∧ IsStable (raw Γ) (boundary P X M ∪ S) := by
  let T := S ∪ Set.range X.loc
  have : Finite T := (fin.union (Set.finite_range _)).to_subtype
  let R : SimpleGraph T := along (raw Γ) Subtype.val
  let k (u : Token X.ι) : T := ⟨X.loc u,.inr ⟨u,rfl⟩⟩
  have hR : P4Free R := along_p4 (raw_p4 Γ) _
  have hk : IsSkewFibration X.C R k := by
    refine ⟨fun _ _ => X.hom,fun u y a => ?_⟩
    obtain ⟨v,_,e⟩ := h (Set.mem_univ u.1) a
    exact ⟨v,e⟩
  obtain ⟨I,sub,cl⟩ := extend_clause (G:=R) (S:=Subtype.val ⁻¹' S)
    (fun _ m _ n => stable m n)
  let J := Subtype.val '' I
  have a : IsStable (raw Γ) J := by
    rintro _ ⟨u,m,rfl⟩ _ ⟨v,n,rfl⟩
    exact cl.1 m n
  have b : S ⊆ J := fun l m => ⟨⟨l,.inl m⟩,sub m,rfl⟩
  have meet (Q) (q : IsClause X.Cᶜ Q) : ∃ u ∈ Q, X.loc u ∈ J := by
    obtain ⟨u,m,n⟩ := clique_meets X.p4 q
      (isClause_preimage X.p4 hR (isSkewOn_univ_iff.mpr hk) (isClause_iff_isClauseIn_univ.mp cl))
    exact ⟨u,m,k u,n,rfl⟩
  obtain ⟨M,n,g,w⟩ := peel_context h P meet
  have d := Set.union_subset w b
  exact ⟨M,n,⟨g,fun _ m _ t => a (w m) (w t)⟩,fun _ m _ t => a (d m) (d t)⟩

end PWS.LKStar.G12.Outer
