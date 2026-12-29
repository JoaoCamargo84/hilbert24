import ProofsWithoutSyntax.LKStarG12Diagonal
import ProofsWithoutSyntax.LKStarG12Peak

/-!
# Extra copies below a maximal run

A second, disjoint lax part suffices to pump any result. Two copies
give the stronger factor of two. Only the larger state needs an upper
bound on its final states.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Θ : ASeq} {c : Addr} {X : Linking Γ} {Y : Linking Δ} {Z : Linking Θ}
  {p : Z.ι → Bool} {b : Bool} {r s t u : State} {n : ℕ}

lemma Tagged.keep (g : Tagged Y Z p b) (K : Set Y.ι) : Tagged (Y.keep K) Z p b := by
  obtain ⟨e,t,i,a,l⟩ := g
  exact ⟨fun k => e k.val,fun k => t _,i.comp Subtype.val_injective,
    fun u v => a (u.1.val,u.2) (v.1.val,v.2),fun u => l (u.1.val,u.2)⟩

lemma Tagged.core {Y : Linking Θ} (g : Tagged Y Z p b) (h : Y.Lifts Set.univ) :
    Tagged Y Z.core (fun k => p k.val) b := by
  obtain ⟨e,t,i,a,l⟩ := g
  have lift : Z.Lifts (Set.range e) := by
    rintro ⟨_,d⟩ ⟨i,rfl⟩ y r
    rw [l (i,d)] at r
    obtain ⟨v,_,q,n⟩ := h (u:=(i,d)) trivial r
    exact ⟨(e v.1,v.2),⟨_,rfl⟩,(a (i,d) v).mp q,by rw [l v]; exact n⟩
  exact ⟨fun j => ⟨e j,lift.sub_hub ⟨j,rfl⟩⟩,
    fun j => t _,fun _ _ h => i (congrArg Subtype.val h),a,l⟩

lemma Two.card (g : Two X Y Z) : count X + count Y ≤ count Z := by
  obtain ⟨p,⟨e,a,i,_⟩,⟨f,d,j,_⟩⟩ := g
  have inj : Function.Injective (Sum.elim e f) := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (i h)
    · exact Bool.false_ne_true ((a x).symm.trans ((congrArg p h).trans (d y))) |>.elim
    · exact Bool.false_ne_true ((a y).symm.trans ((congrArg p h.symm).trans (d x))) |>.elim
    · exact congrArg Sum.inr (j h)
  have k := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_sum] at k
  exact k

lemma Pair.collect {r' : State} (a : Pair r s t) (h : Collects r r') : Pair r' s t := by
  obtain ⟨e,d,k,m,p,b,f⟩ := a
  obtain ⟨u,v,i,_,g⟩ := h
  exact ⟨u.trans e,d,v.trans k,m,p,(b.keep _).pre g.symm,f⟩

lemma Pair.live (g : Pair r s t) (l : r.X.Lifts Set.univ) :
    count r.X + count s.X.core ≤ count t.X.core := by
  obtain ⟨_,_,U⟩ := r
  obtain ⟨_,_,V⟩ := s
  obtain ⟨_,_,W⟩ := t
  obtain ⟨rfl,rfl,_,_,p,a,b⟩ := g
  exact Two.card ⟨_,a.core l,(b.keep _).core V.core_lifts⟩

/-- Run the first part, carrying the second part along by reduction alone. -/
theorem Pair.run (g : Pair r s t) (a : Run r u) (l : s.X.Lax) (k : Ceiling t n) :
    ∃ v w, Pair u v w ∧ v.X.Lax ∧ Ceiling w n ∧ Relation.ReflTransGen Reduce t w := by
  induction a using Relation.ReflTransGen.head_induction_on generalizing s t with
  | refl => exact ⟨s,t,g,l,k,.refl⟩
  | @head r r' a _ ih =>
    rcases a with ⟨c,m,h⟩|h
    · obtain ⟨s',t',e,d,g'⟩ := g.cut h
      have step : Reduce t t' := ⟨c,g.2.2.1 ▸ m,d⟩
      obtain ⟨v,w,p,q,b,z⟩ := ih g' (e.lax l) (k.reduce (.single step))
      exact ⟨v,w,p,q,b,.head step z⟩
    · exact ih (g.collect h) l k

/-- A separate lax part produces at least one more couple at the end. -/
theorem pumping (g : Pair r s t) (l : s.X.Lax) (a : Run r u) (f : Final u)
    (h : Ceiling t n) : count u.X < n := by
  obtain ⟨v,w,p,q,b,_⟩ := g.run a l h
  have bound := (p.live f.2).trans (b.core (p.2.2.1.symm.trans f.1))
  have : Nonempty v.X.core.ι := q.to_subtype
  have pos : 0 < count v.X.core := Fintype.card_pos
  omega

lemma double_cut {r' : State} (g : Pair r r t) (h : Cut r c r') :
    ∃ t', Cut t c t' ∧ Pair r' r' t' := by
  obtain ⟨_,_,U⟩ := r
  obtain ⟨_,_,W⟩ := t
  obtain ⟨_,K',U'⟩ := r'
  obtain ⟨rfl,_,rfl,_,g⟩ := g
  cases h with
  | orAnd A B f h out cuts iso =>
    cases out
    obtain ⟨p,a,b⟩ := g.reduceOr f h
    exact ⟨⟨_,K',W.reduceOr f h⟩,.orAnd A B f h rfl cuts (.refl _),
      rfl,rfl,rfl,rfl,p,a.pre iso.symm,b.pre iso.symm⟩
  | andOr A B f h out cuts iso =>
    cases out
    obtain ⟨p,a,b⟩ := g.reduceAnd f h
    exact ⟨⟨_,K',W.reduceAnd f h⟩,.andOr A B f h rfl cuts (.refl _),
      rfl,rfl,rfl,rfl,p,a.pre iso.symm,b.pre iso.symm⟩
  | literal x sign q h out cuts iso =>
    cases out
    obtain ⟨p,a,b⟩ := g.literal h q
    exact ⟨⟨_,K',W.literal h q⟩,.literal x sign q h rfl cuts (.refl _),
      rfl,rfl,rfl,rfl,p,a.pre iso.symm,b.pre iso.symm⟩

lemma double_collect {r' : State} (g : Pair r r t) (h : Collects r r') : Pair r' r' t := by
  obtain ⟨e,_,k,_,d⟩ := g
  obtain ⟨u,v,i,_,z⟩ := h
  obtain ⟨p,a,b⟩ := d
  exact ⟨u.trans e,u.trans e,v.trans k,v.trans k,p,(a.keep _).pre z.symm,(b.keep _).pre z.symm⟩

theorem double_run (g : Pair r r t) (a : Run r u) :
    ∃ w, Pair u u w ∧ Relation.ReflTransGen Reduce t w := by
  induction a generalizing t with
  | refl => exact ⟨t,g,.refl⟩
  | tail _ k ih =>
    obtain ⟨v,d,h⟩ := ih g
    rcases k with ⟨c,m,k⟩|k
    · obtain ⟨w,p,q⟩ := double_cut d k
      exact ⟨w,q,h.tail ⟨c,d.2.2.1 ▸ m,p⟩⟩
    · exact ⟨v,double_collect d k,h⟩

theorem doubling (g : Pair r r t) (a : Run r u) (f : Final u) (h : Ceiling t n) :
    2 * count u.X ≤ n := by
  obtain ⟨w,d,p⟩ := double_run g a
  have bound := (d.live f.2).trans ((h.reduce p).core (d.2.2.1.symm.trans f.1))
  rw [count_iso (core_self f.2)] at bound
  omega

end PWS.LKStar.G12.Outer
