import ProofsWithoutSyntax.LKStarG12ResolvedLiteral

/-!
# A resolved witness at an untouched sibling

The witness can be chosen among the couples of one fixed projection.
Their pending locations form a stable set.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {X : Linking Γ} {Y : Linking Δ} {Z : Linking Γ}
  {c d : Addr} {P : Addr → Prop} {M K : Set X.ι} {U : Set Y.ι}
  {R : X.ι → Y.ι → Prop} {D : Finset Addr}

def Missing (X : Linking Γ) (D : Finset Addr) : Prop :=
  ∃ M, Resolved (· ∉ D) X M ∧ ¬ M ⊆ X.hub

lemma Missing.iso (g : Missing X D) (e : X.Iso Z) : Missing Z D := by
  obtain ⟨M,r,n⟩ := g
  obtain ⟨f,a,l⟩ := e
  refine ⟨_,r.image f (fun u v => (a u v).mp) l (fun _ _ => rfl),fun h => n ?_⟩
  have lift : X.Lifts (f ⁻¹' Z.hub) := by
    intro u m y k
    rw [← l u] at k
    obtain ⟨⟨j,b⟩,o,d,g⟩ := Z.lifts_hub (u:=(f u.1,u.2)) m k
    obtain ⟨j,rfl⟩ := f.surjective j
    rw [l (j,b)] at g
    exact ⟨(j,b),o,(a u (j,b)).mpr d,g⟩
  exact fun i m => lift.sub_hub (h ⟨i,m,rfl⟩)

lemma Missing.ahead (g : Missing X D) (h : Mend.Sub Z X) (l : Z.Lifts Set.univ) :
    Ahead (· ∉ D) Z X := by
  obtain ⟨M,r,n⟩ := g
  obtain ⟨i,m,k⟩ := Set.not_subset.mp n
  obtain ⟨f,a,b,u⟩ := h.core l
  refine ⟨fun j => decide (j ∉ X.hub),⟨fun j => (f j).val,?_,Subtype.val_injective.comp a,b,u⟩,
    _,r,i,m,decide_eq_true k⟩
  exact fun j => decide_eq_false (not_not.mpr (f j).property)

lemma Resolved.restrict {Q : Addr → Prop} (a : Resolved P X M)
    (h : ∀ u : Token X.ι, u.1 ∈ M → (P (X.loc u).1 ↔ Q (X.loc u).1)) :
    Resolved Q X M := by
  refine ⟨fun u m y t r => a.lift m ?_ r,?_⟩
  · have k := (h u m).mpr (r.1.symm ▸ (show Q y.1 from t))
    exact (show P y.1 from r.1 ▸ k)
  have sub : boundary Q X M ⊆ boundary P X M := by
    rintro _ ⟨u,⟨m,n⟩,rfl⟩
    exact ⟨u,⟨m,mt (h u m).mp n⟩,rfl⟩
  exact fun _ m _ n => a.stable (sub m) (sub n)

lemma Transfer.resolved (h : Transfer P X Y R) (a : Inside P X M)
    (f : Resolved (· ≠ d) X M) :
    Inside P Y {j | ∃ i ∈ M, R i j} ∧ Resolved (· ≠ d) Y {j | ∃ i ∈ M, R i j} := by
  have sub : boundary (· ≠ d) Y {j | ∃ i ∈ M, R i j} ⊆ boundary (· ≠ d) X M := by
    rintro _ ⟨⟨j,b⟩,⟨⟨i,m,k⟩,n⟩,rfl⟩
    rw [h.place k b (a (i,b) m)] at n ⊢
    exact ⟨(i,b),⟨m,n⟩,rfl⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨j,b⟩ ⟨i,m,k⟩
    rw [h.place k b (a (i,b) m)]
    exact a (i,b) m
  · rintro ⟨j,b⟩ ⟨i,m,k⟩ y w e
    have p := a (i,b) m
    rw [h.place k b p] at e
    obtain ⟨⟨v,s⟩,n,l,u⟩ := f.lift m w ((raw_congr (h.target _ p)).mp e)
    obtain ⟨t,z⟩ := h.total v (fun r => a (v,r) n)
    refine ⟨(t,s),⟨v,n,z⟩,h.edge k z b s p l,?_⟩
    rw [h.place z s (a (v,s) n)]
    exact mt (raw_congr (h.target _ (a (v,s) n))).mp u
  · intro x m y n e
    have t := sub m
    obtain ⟨u,⟨k,_⟩,rfl⟩ := t
    exact f.stable (sub m) (sub n) ((raw_congr (h.target _ (a u k))).mp e)

/-- A resolution at d unsupported even if all lifting demands outside
P are waived. Only couples of K may be used to try to support it. -/
def Focus (P : Addr → Prop) (X : Linking Γ) (d : Addr) (K : Set X.ι) : Prop :=
  ∃ M, Inside P X M ∧ Resolved (· ≠ d) X M ∧ ∀ N, Off P X N → N ⊆ K → ¬ M ⊆ N

lemma Focus.move (a : Focus P X d K) (h : Transfer P X Y R)
    (k : ∀ i j, R i j → j ∈ U → i ∈ K) : Focus P Y d U := by
  obtain ⟨M,i,f,u⟩ := a
  obtain ⟨b,p⟩ := h.resolved i f
  refine ⟨_,b,p,fun N l g t => u _ (h.pull l) ?_ ?_⟩
  · rintro j ⟨w,n,r⟩
    exact k j w r (g n)
  · intro v n
    obtain ⟨w,r⟩ := h.total v (fun s => i (v,s) n)
    exact ⟨w,t ⟨v,n,r⟩,r⟩

lemma Focus.transfer (a : Focus P X d Set.univ) (h : Transfer P X Y R) :
    Focus P Y d Set.univ := a.move h (fun _ _ _ _ => trivial)

lemma Focus.missing (a : Focus P X d Set.univ) (m : d ∈ D)
    (only : ∀ z ∈ D, P z → z = d) : Missing X D := by
  obtain ⟨M,i,f,u⟩ := a
  refine ⟨M,f.restrict ?_,u X.hub (fun _ k _ _ r => X.lifts_hub k r) (Set.subset_univ _)⟩
  exact fun v k => ⟨fun n h => n (only _ h (i v k)),fun n h => n (h.symm ▸ m)⟩

end PWS.LKStar.G12.Outer
