import ProofsWithoutSyntax.LKStarG12Relative

/-!
# Projection relative to a lifting part
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ : ASeq} {X : Linking Γ} {H : Set X.ι}

/-- With a protected set H already lifting after deletion, one can
retain another couple whenever H misses the entire conjunction. -/
theorem escape_beyond (h : X.Lifts Set.univ) {P D : Set Loc} (ne : P.Nonempty)
    (join : ∀ l ∈ P, ∀ m ∈ D, (raw Γ).Adj l m)
    (out : ∀ l, l ∈ P ∪ D → ∀ m, (raw Γ).Adj l m → m ∈ P ∪ D)
    (proper : Hᶜ.Nonempty) (lift : X.LiftsIn Dᶜ H)
    (away : ∀ u, u.1 ∈ H → X.loc u ∉ P ∪ D) :
    ∃ K : Set X.ι, (∃ i ∈ K, i ∉ H) ∧ (∀ u, u.1 ∈ K → X.loc u ∉ D) ∧ X.LiftsIn Dᶜ K := by
  by_contra no
  push Not at no
  let N : Set X.ι := {i | i ∉ H ∧ ∀ s, X.loc (i,s) ∉ D}
  let bad (J : Set X.ι) (i : X.ι) := ∃ s y, y ∉ D ∧ (raw Γ).Adj (X.loc (i,s)) y ∧
    ∀ v : Token X.ι, v.1 ∈ J ∪ H → X.C.Adj (i,s) v → (raw Γ).Adj (X.loc v) y
  obtain ⟨r,rank⟩ := peel bad _ N rfl fun J s ne => by
    obtain ⟨i,m⟩ := ne
    have k := no (J ∪ H) ⟨i,.inl m,(s m).1⟩ (fun u p => p.elim
      (fun q => (s q).2 u.2) (fun q e => away u q (.inr e)))
    unfold LiftsIn at k
    push Not at k
    obtain ⟨u,m,y,d,e,f⟩ := k
    rcases m with m|m
    · exact ⟨u.1,m,u.2,y,d,e,f⟩
    · obtain ⟨v,n,a,b⟩ := lift m d e
      exact (b (f v (.inr n) a)).elim
  have pick (i : X.ι) : ∃ s, (i ∈ N → ∃ y, y ∉ D ∧ (raw Γ).Adj (X.loc (i,s)) y ∧
      ∀ v : Token X.ι, v.1 ∈ {j | j ∈ N ∧ r i ≤ r j} ∪ H → X.C.Adj (i,s) v →
        (raw Γ).Adj (X.loc v) y) ∧ (i ∉ H → i ∉ N → X.loc (i,s) ∈ D) := by
    by_cases m : i ∈ N
    · obtain ⟨s,k⟩ := rank i m
      exact ⟨s,fun _ => k,fun _ n => (n m).elim⟩
    by_cases q : i ∈ H
    · exact ⟨false,fun n => (m n).elim,fun t => (t q).elim⟩
    have k : ¬ ∀ s, X.loc (i,s) ∉ D := fun a => m ⟨q,a⟩
    push Not at k
    obtain ⟨s,k⟩ := k
    exact ⟨s,fun n => (m n).elim,fun _ _ => k⟩
  choose d low high using pick
  obtain ⟨Q,max,⟨z,mz,hz⟩,sel⟩ := choice_outside proper d
  have : Nonempty X.ι := ⟨z.1⟩
  have esc := clique_escapes X.p4 (raw_p4 Γ) (h:=X.loc)
    ⟨fun _ _ => X.hom,fun u y a => by
      obtain ⟨v,_,e⟩ := h (Set.mem_univ u.1) a
      exact ⟨v,e⟩⟩ max
  have adj {u v} (m : u ∈ Q) (n : v ∈ Q) (dif : u ≠ v) : X.C.Adj u v := by
    by_contra k
    exact max.1 m n ((SimpleGraph.compl_adj _ _ _).mpr ⟨dif,k⟩)
  have ok {u} (m : u ∈ Q) (t : u.1 ∉ H) (n : X.loc u ∉ D) :
      u.1 ∈ N ∧ (u.1,d u.1) ∈ Q := by
    have e : u = (u.1,d u.1) := Prod.ext rfl (sel u m t)
    refine ⟨?_,e ▸ m⟩
    by_contra k
    have a := high u.1 t k
    rw [← e] at a
    exact n a
  have start : {i | i ∈ N ∧ (i,d i) ∈ Q}.Nonempty := by
    by_cases mem : X.loc z ∈ D
    · obtain ⟨g,mg⟩ := ne
      obtain ⟨u,mu,nu⟩ := esc g
      have d' : X.loc u ∉ D := fun a => nu (join g mg _ a).symm
      have t : u.1 ∉ H := fun a => away u a (out _ (.inr mem) _
        (X.hom (adj mz mu (by rintro rfl; exact d' mem))))
      exact ⟨u.1,ok mu t d'⟩
    exact ⟨z.1,ok mz hz mem⟩
  obtain ⟨i,⟨mi,qi⟩,least⟩ := Set.exists_min_image _ r (Set.toFinite _) start
  obtain ⟨y,ny,e,f⟩ := low i mi
  obtain ⟨v,mv,nv⟩ := esc y
  have link := adj qi mv (by rintro rfl; exact nv e)
  have t : v.1 ∉ H := fun a => nv (f v (.inr a) link)
  by_cases dz : X.loc v ∈ D
  · have w := out _ (.inr dz) _ (X.hom link).symm
    exact nv (join y ((out _ w _ e).resolve_right ny) _ dz).symm
  · have a := ok mv t dz
    exact nv (f v (.inl ⟨a.1,least _ a⟩) link)

end PWS.LKStar.G12.Outer
