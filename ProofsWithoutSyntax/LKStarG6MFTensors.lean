import ProofsWithoutSyntax.LKStarG6MFComponents

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image
open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (WPT WProves WGood)

variable {V W ι κ : Type} {Γ : ASeq} {A B : Formula} {x y z : Addr}
  {G : SimpleGraph V} {P Q : V → Path → Prop} {D S : Set V}
  {N : NetAt ι} {t : PT} {p : WPT} {X Y : Annals Γ}

/-! ## Counting tensor witnesses, including those in contracted copies -/

def tensorCount : (A : Formula) → Tree ι A → ℕ
  | .lit .., _ => 0
  | .disj A _, .left l => tensorCount A l
  | .disj _ B, .right r => tensorCount B r
  | .disj A B, .both l r => tensorCount A l + tensorCount B r
  | .conj A B, s => (s.terms.map fun w =>
      1 + (tensorCount A w.1 + tensorCount B w.2)).sum

variable [Finite ι] {H : SimpleGraph (Token ι)} {g k : Graph ι}

omit [Finite ι] in
lemma count_empty (A : Formula) (H : SimpleGraph (Token ι)) :
    localJoins H A (recs Graph.empty) = 0 := localJoins_empty (by simp)

lemma count_merge (a : Parts H g k false) :
    localJoins H A (recs (merge g k)) =
      localJoins H A (recs g) + localJoins H A (recs k) := by
  rw [recs_merge]
  apply localJoins_combine
  · intro u hu v hv e
    exact Bool.false_ne_true ((a.across (hit_recs.mp hu) (hit_recs.mp hv)).mp e)
  · intro u hu hv
    exact Multiset.disjoint_left.mp a.disjoint (hit_recs.mp hu) (hit_recs.mp hv)

omit [Finite ι] in
lemma count_tensor (a : Parts H g k true) (ng : g.Active) (nk : k.Active) :
    localJoins H (.conj A B) (recs (fork true g k)) =
      1 + (localJoins H A (recs g) + localJoins H B (recs k)) := by
  rw [localJoins, down_left, down_right]
  congr 1
  let U := hit (recs (fork true g k))
  have mem (u) : u ∈ U ↔ u ∈ g.support ∨ u ∈ k.support := by
    simp [U,support_fork]
  obtain ⟨u,m⟩ := ng
  obtain ⟨v,n⟩ := nk
  have cross {x y} (a₀ : x ∈ g.support) (a₁ : y ∈ k.support) : Together H U x y :=
    fun _ c => c ((mem _).mpr (.inl a₀)) ((mem _).mpr (.inr a₁)) ((a.across a₀ a₁).mpr rfl)
  apply blocks_one ⟨u,(mem _).mpr (.inl m)⟩
  intro x hx y hy
  rcases (mem _).mp hx with b|b <;> rcases (mem _).mp hy with d|d
  · exact (cross b n).trans (cross d n).symm
  · exact cross b d
  · exact (cross d b).symm
  · exact (cross m b).symm.trans (cross m d)

lemma count_collect {α : Type} {f : α → Graph ι} (cf : ∀ a, (f a).Closed) (w : α → ℕ)
    (e : ∀ a, Piece H (f a) → localJoins H A (recs (f a)) = w a)
    {s : Multiset α} (p : Piece H (collect s f)) :
    localJoins H A (recs (collect s f)) = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.sum_zero]
    exact count_empty A H
  | cons a s ih =>
    rw [collect_cons] at p ⊢
    have u := (piece_merge (cf a) (Closed.collect cf)).mp p
    rw [count_merge u,e _ u.left,ih u.right,Multiset.map_cons,Multiset.sum_cons]

/-- Every tensor witness contributes one induced component at its
occurrence. A merge adds their counts at every depth. -/
theorem count_extract {t : Tree ι A} (p : Piece H (extract A t)) :
    localJoins H A (recs (extract A t)) = tensorCount A t := by
  induction A with
  | lit => rfl
  | disj A B ih ik =>
    cases t with
    | left a =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) closed_empty).mp p
      rw [localJoins,down_left,down_right,ih l.left,count_empty,Nat.add_zero,tensorCount]
    | right b =>
      rw [extract] at p ⊢
      have l := (piece_fork closed_empty (extract_closed B b)).mp p
      rw [localJoins,down_left,down_right,ik l.right,count_empty,Nat.zero_add,tensorCount]
    | both a b =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) (extract_closed B b)).mp p
      rw [localJoins,down_left,down_right,ih l.left,ik l.right,tensorCount]
  | conj A B ih ik =>
    rw [extract] at p ⊢
    rw [tensorCount]
    refine count_collect (α := Tree ι A × Tree ι B)
      (fun w => (extract_closed A w.1).fork (extract_closed B w.2) true) _ ?_ p
    rintro ⟨a,b⟩ h
    have q := (piece_fork (extract_closed A a) (extract_closed B b)).mp h
    rw [count_tensor q (extract_nonempty A a) (extract_nonempty B b),ih q.left,ik q.right]

end PWS.LKStar.Image
