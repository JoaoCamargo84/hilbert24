import ProofsWithoutSyntax.LKStarG12Block
import ProofsWithoutSyntax.LKStarG12FocusInitial

/-!
# Tracking the same reductions until the first loss

The late state is canonical at each reduction. The early state may be
renamed by the isomorphism of a cut, or delete any failing couple.
Both literal reductions use the same host side.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c i j : Addr}
  {U V : Linking Γ} {K : Finset Addr} {r s t u v w : State}

/-- The same reduction with no collection on the larger side. -/
inductive Together : State → State → State → State → Prop
  | orAnd {Γ : ASeq} {K : Finset Addr} {U V : Linking Γ} {c : Addr} {u : State}
      (m : c ∈ K) (A B : Formula) (f : Fresh Γ c)
      (h : Γ c = some (conj (disj A B) (conj A.dual B.dual)))
      (out : u.Γ = split Γ c (conj A A.dual) (conj B B.dual))
      (cuts : u.cuts = insert (0::c) (insert (1::c) (K.erase c)))
      (e : (U.reduceOr f h).Iso u.X) :
      Together ⟨Γ,K,U⟩ ⟨Γ,K,V⟩ u ⟨_,u.cuts,V.reduceOr f h⟩
  | andOr {Γ : ASeq} {K : Finset Addr} {U V : Linking Γ} {c : Addr} {u : State}
      (m : c ∈ K) (A B : Formula) (f : Fresh Γ c)
      (h : Γ c = some (conj (conj A B) (disj A.dual B.dual)))
      (out : u.Γ = split Γ c (conj A A.dual) (conj B B.dual))
      (cuts : u.cuts = insert (0::c) (insert (1::c) (K.erase c)))
      (e : (U.reduceAnd f h).Iso u.X) :
      Together ⟨Γ,K,U⟩ ⟨Γ,K,V⟩ u ⟨_,u.cuts,V.reduceAnd f h⟩
  | literal {Γ : ASeq} {K : Finset Addr} {U V : Linking Γ} {c : Addr} {u : State}
      (m : c ∈ K) (x : ℕ) (s b : Bool) (h : Γ c = some (conj (lit x s) (lit x (!s))))
      (out : u.Γ = Function.update Γ c none) (cuts : u.cuts = K.erase c)
      (e : (U.literal h b).Iso u.X) :
      Together ⟨Γ,K,U⟩ ⟨Γ,K,V⟩ u ⟨_,u.cuts,V.literal h b⟩

lemma together (a : Mend.Below s t) (k : Reduce s u) : ∃ v, Together s t u v := by
  obtain ⟨Γ,J,X⟩ := s
  obtain ⟨_,_,Y⟩ := t
  obtain ⟨rfl,rfl,g⟩ := a
  obtain ⟨c,m,h⟩ := k
  cases h with
  | orAnd A B f h out cuts e => exact ⟨_,.orAnd m A B f h out cuts e⟩
  | andOr A B f h out cuts e => exact ⟨_,.andOr m A B f h out cuts e⟩
  | literal x s b h out cuts e => exact ⟨_,.literal m x s b h out cuts e⟩

lemma Together.early (a : Together s t u v) : Reduce s u := by
  cases a with
  | orAnd m A B f h out cuts e => exact ⟨_,m,.orAnd A B f h out cuts e⟩
  | andOr m A B f h out cuts e => exact ⟨_,m,.andOr A B f h out cuts e⟩
  | literal m x s b h out cuts e => exact ⟨_,m,.literal x s b h out cuts e⟩

lemma Together.late (a : Together s t u v) : Reduce t v := by
  cases a with
  | orAnd m A B f h _ cuts _ => exact ⟨_,m,.orAnd A B f h rfl cuts (.refl _)⟩
  | andOr m A B f h _ cuts _ => exact ⟨_,m,.andOr A B f h rfl cuts (.refl _)⟩
  | literal m x s b h _ cuts _ => exact ⟨_,m,.literal x s b h rfl cuts (.refl _)⟩

lemma Together.below (a : Together s t u v) (g : Mend.Below s t) : Mend.Below u v := by
  have z := g.2.2
  cases a with
  | orAnd m A B f h out cuts e =>
    refine ⟨out,rfl,(Mend.Sub.of_iso e.symm).trans ?_⟩
    exact Mend.Sub.conjoin (Mend.Sub.conjoin (z.opened f h _ _) ((z.project h _).project _ _) _ _)
      ((z.project h _).project _ _) _ _
  | andOr m A B f h out cuts e =>
    refine ⟨out,rfl,(Mend.Sub.of_iso e.symm).trans ?_⟩
    exact Mend.Sub.conjoin ((z.project h _).project _ _)
      (Mend.Sub.conjoin ((z.project h _).project _ _) (z.opened f h _ _) _ _) _ _
  | literal m x s b h out cuts e =>
    refine ⟨out,rfl,(Mend.Sub.of_iso e.symm).trans ?_⟩
    cases b
    · exact Mend.Sub.insert (z.project h _) (z.project h _) facing_first
    · exact Mend.Sub.insert (z.project h _) (z.project h _) facing_second

inductive Matched (r : State) : State → State → Prop
  | start : Matched r r r
  | collect {s t u : State} : Matched r s t → Collects s u → Matched r u t
  | next {s t u v : State} : Matched r s t → s.X.Lifts Set.univ → Together s t u v → Matched r u v

theorem Matched.embeds (a : Matched r s t) : Mend.Below s t := by
  induction a with
  | start => exact .refl _
  | collect _ k ih => exact (Mend.collects_below k).trans ih
  | next _ _ k ih => exact k.below ih

theorem Matched.late (a : Matched r s t) : Relation.ReflTransGen Reduce r t := by
  induction a with
  | start => exact .refl
  | collect _ _ ih => exact ih
  | next _ _ k ih => exact ih.tail k.late

theorem Matched.early (a : Matched r s t) : Relation.ReflTransGen Eager r s := by
  induction a with
  | start => exact .refl
  | collect _ k ih => exact ih.tail (.inl k)
  | next _ l k ih => exact ih.tail (.inr ⟨l,k.early⟩)

lemma Matched.sound (a : Matched r s t) (o : r.Ok) (l : r.X.Lax) :
    t.Ok ∧ t.rest = r.rest ∧ t.X.Lax :=
  Run.sound (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ a.late) o l

end PWS.LKStar.G12.Outer
