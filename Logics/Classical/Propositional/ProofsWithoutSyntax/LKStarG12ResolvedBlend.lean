import ProofsWithoutSyntax.LKStarG12ResolvedSplit

/-!
# Combining compatible choices through a literal

The host and guest resolutions need only agree away from the literal.
A fused couple is late-only if either of its two ancestors is late-only.
The same rule marks a copy indexed by a late-only host.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {X : Linking Γ} {Y : Linking Δ} {P : Addr → Prop}
  {c : Addr} {x : ℕ} {s : Bool} {M : Set X.ι} {N : Set Y.ι}
  {p : X.ι → Bool} {q : Y.ι → Bool}

def restSites (P : Addr → Prop) (X : Linking Γ) (M : Set X.ι) (c : Addr) : Set Loc :=
  {l | l ∈ boundary P X M ∧ l.1 ≠ c}

def joint (X : Linking Γ) (Y : Linking Δ) (c : Addr) (s : Bool)
    (p : X.ι → Bool) (q : Y.ι → Bool) : Slots X Y (X.hits c s) → Bool :=
  Sum.elim (fun k => p k.val) (fun z => p z.1.val || q z.2)

theorem blend_off (f : Facing Γ Δ Ω c c x s) (a : Off P X M) (b : Off P Y N)
    (live : ∀ k ∈ M, k ∈ X.hits c s → Y.Reaches N c) :
    Off P (X.insert Y f) (blend (X.hits c s) M N) := by
  let h := f.graft X
  change Off P (X.graft Y h) _
  intro w m y py r
  cases e : origin Y (X.hits c s) c w with
  | inl u =>
    rw [graft_loc_left e] at r
    have lo := h.origin_left e
    have off : (X.loc u).1 ≠ c := fun k => lo (X.hits_complete f.first u k) (X.over_literal f.first k).2
    obtain ⟨v,mv,g,n⟩ := a (blend_origin_left m e) py ((raw_congr (h.left u lo)).mp r)
    have off' : (X.loc v).1 ≠ c := fun k => off ((X.hom g).1.trans k)
    have sign : v.1 ∈ X.hits c s → v.2 ≠ s := by
      intro k z
      exact off' (by rw [← h.hits _ k,← z])
    obtain ⟨w',mw,ow⟩ : ∃ w', w'.1 ∈ blend (Y:=Y) (X.hits c s) M N ∧
        origin Y (X.hits c s) c w' = .inl v := by
      by_cases k : v.1 ∈ X.hits c s
      · obtain ⟨z,mz,ez⟩ := live _ mv k
        refine ⟨copy ⟨v.1,k⟩ z,⟨mv,mz⟩,(origin_moved _ ez).trans ?_⟩
        have t := (Y.over_literal h.second ez).2
        have q := sign k
        exact congrArg Sum.inl (Prod.ext rfl (by rw [t]; cases f : v.2 <;> cases s <;> simp_all))
      · exact ⟨(.inl ⟨v.1,k⟩,v.2),mv,rfl⟩
    refine ⟨w',mw,(graft_adj_left e ow).mpr g,fun z => n ?_⟩
    exact (raw_congr (h.left v sign)).mp (graft_loc_left (h:=h) ow ▸ z)
  | inr pair =>
    obtain ⟨k,u⟩ := pair
    obtain ⟨off,rfl⟩ := origin_right e
    rw [graft_loc_right e,raw_congr (h.right off (Y.leaf u).live)] at r
    obtain ⟨v,mv,g,n⟩ := b m.2 py r
    have off' : (Y.loc v).1 ≠ c := fun t => off ((Y.hom g).1.trans t)
    have o := origin_kept (X:=X) k off'
    refine ⟨copy k v,⟨m.1,mv⟩,(graft_adj_right e o).mpr ⟨rfl,g⟩,fun z => n ?_⟩
    exact (raw_congr (h.right off' (Y.leaf v).live)).mp (graft_loc_right (h:=h) o ▸ z)

lemma blend_sites (f : Facing Γ Δ Ω c c x s) :
    boundary P (X.insert Y f) (blend (X.hits c s) M N) ⊆
      restSites P X M c ∪ restSites P Y N c := by
  let h := f.graft X
  change boundary P (X.graft Y h) _ ⊆ _
  rintro _ ⟨w,⟨m,n⟩,rfl⟩
  cases e : origin Y (X.hits c s) c w with
  | inl u =>
    rw [graft_loc_left e] at n ⊢
    have lo := h.origin_left e
    exact .inl ⟨⟨u,⟨blend_origin_left m e,n⟩,rfl⟩,
      fun k => lo (X.hits_complete f.first u k) (X.over_literal f.first k).2⟩
  | inr pair =>
    obtain ⟨k,u⟩ := pair
    obtain ⟨off,rfl⟩ := origin_right e
    rw [graft_loc_right e] at n ⊢
    exact .inr ⟨⟨u,⟨m.2,n⟩,rfl⟩,off⟩

theorem blend_resolved (f : Facing Γ Δ Ω c c x s)
    (a : Resolved P X M) (b : Resolved P Y N)
    (ok : IsStable (raw Ω) (restSites P X M c ∪ restSites P Y N c))
    (live : ∀ k ∈ M, k ∈ X.hits c s → Y.Reaches N c) :
    Resolved P (X.insert Y f) (blend (X.hits c s) M N) :=
  ⟨blend_off f a.lift b.lift live,
    fun _ m _ n => ok (blend_sites f m) (blend_sites f n)⟩

lemma blend_host (f : Facing Γ Δ Ω c c x s)
    (a : Resolved P X M) (b : Resolved P Y N)
    (ok : IsStable (raw Ω) (restSites P X M c ∪ restSites P Y N c))
    (live : Y.Reaches N c) (red : ∃ i ∈ M, p i = true) :
    Extra P (X.insert Y f) (joint X Y c s p q) := by
  obtain ⟨i,m,k⟩ := red
  refine ⟨_,blend_resolved f a b ok (fun _ _ _ => live),?_⟩
  by_cases t : i ∈ X.hits c s
  · obtain ⟨z,n,_⟩ := live
    exact ⟨.inr (⟨i,t⟩,z.1),⟨m,n⟩,by change (p i || q z.1) = true; simp [k]⟩
  exact ⟨.inl ⟨i,t⟩,m,k⟩

lemma blend_guest (f : Facing Γ Δ Ω c c x s)
    (a : Resolved P X M) (b : Resolved P Y N)
    (ok : IsStable (raw Ω) (restSites P X M c ∪ restSites P Y N c))
    (host : X.Reaches M c) (live : Y.Reaches N c) (red : ∃ i ∈ N, q i = true) :
    Extra P (X.insert Y f) (joint X Y c s p q) := by
  obtain ⟨i,m,k⟩ := red
  obtain ⟨v,n,h⟩ := host
  exact ⟨_,blend_resolved f a b ok (fun _ _ _ => live),
    .inr (⟨v.1,X.hits_complete f.first v h⟩,i),⟨n,m⟩,
    by change (p v.1 || q i) = true; simp [k]⟩

end PWS.LKStar.G12.Outer
