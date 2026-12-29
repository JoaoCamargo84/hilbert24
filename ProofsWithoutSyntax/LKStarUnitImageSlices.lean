import ProofsWithoutSyntax.LKStarUnitImageTest

/-! G7c. Compare the global test and count with traversal inside a
component of an ancestor. A slice need not be closed under colours. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Image

variable {V : Type} {G : SimpleGraph V} {P : V → Path → Prop}
  {D S : Set V} {A B : Formula}

lemma block_closed (u : V) : ClosedIn G D (block G D u) := by
  intro x y a b e t
  exact Together.trans t (fun _ c => c a b e)

/-- Any descendant domain contained in D has the same component at x
before and after restriction to the ancestor component of x. -/
theorem descendant_block {u x : V} (d : hit P ⊆ D) (m : x ∈ hit P)
    (s : x ∈ block G D u) :
    block G (hit P) x = block G (hit (keepOn P (block G D u))) x := by
  apply block_cut (hit_keep.mpr ⟨s,m⟩) (fun _ k => (hit_keep.mp k).2)
  intro a b ha hb e t
  exact hit_keep.mpr ⟨block_closed u (d ha) (d hb) e (hit_keep.mp t).1,hb⟩

lemma partition_row (P : V → Path → Prop) (S : Set V) :
    combine (keepOn P S) (keepOn P Sᶜ) = P := by
  funext x s
  apply propext
  simp only [combine,keepOn,Set.mem_compl_iff]
  tauto

lemma slice_separation (c : ClosedIn G (hit P) S) :
    (∀ u ∈ hit (keepOn P S), ∀ v ∈ hit (keepOn P Sᶜ), ¬ G.Adj u v) ∧
    (∀ u ∈ hit (keepOn P S), u ∉ hit (keepOn P Sᶜ)) := by
  refine ⟨?_,fun _ m n => (hit_keep.mp n).1 (hit_keep.mp m).1⟩
  intro u m v n e
  exact (hit_keep.mp n).1 (c (hit_keep.mp m).2 (hit_keep.mp n).2 e (hit_keep.mp m).1)

/-- The join test at every descendant can be performed separately
on the two slices. The same partition adds the full component sums. -/
theorem split_tests [Finite V] (A : Formula) (d : hit P ⊆ D) (c : ClosedIn G D S) :
    (Test G (shape A) P ↔ Test G (shape A) (keepOn P S) ∧
      Test G (shape A) (keepOn P Sᶜ)) ∧
    localJoins G (shape A) P = localJoins G (shape A) (keepOn P S) +
      localJoins G (shape A) (keepOn P Sᶜ) := by
  have k := c.mono d
  obtain ⟨a,b⟩ := slice_separation k
  refine ⟨⟨fun h => ⟨h.keep k,h.keep k.compl⟩,?_⟩,?_⟩
  · rintro ⟨h,g⟩
    simpa only [partition_row] using h.combine g a b
  · simpa only [partition_row] using localJoins_combine (A := shape A) a b

/-- At a conjunction the unit test also splits over a union of
components. Splitting a top slice this way would lose multiplicity. -/
theorem split_check (c : ClosedIn G (hit P) S) :
    Check G (conj A B) P ↔
      Check G (conj A B) (keepOn P S) ∧ Check G (conj A B) (keepOn P Sᶜ) := by
  refine ⟨fun h => ⟨h.keep c,h.keep c.compl⟩,?_⟩
  rintro ⟨h,g⟩
  obtain ⟨a,b⟩ := slice_separation c
  exact ⟨by simpa only [partition_row] using h.1.combine g.1 a b,
    by simpa only [partition_row] using h.2.merge g.2 a b⟩

variable {ι : Type} {H : SimpleGraph (Token ι)} {g : Graph ι} {x y : Token ι}

lemma cross_together (p : Piece H g) (c : g.Closed) (e : g.CrossConnected x y) :
    Together H (hit (recs g)) x y := by
  induction e with
  | rel u v a =>
    obtain ⟨m,n⟩ := c a.1
    exact fun _ k => k (hit_recs.mpr m) (hit_recs.mpr n) ((p.adj m n).mp (.inl a.1))
  | refl => exact Together.refl _ _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- On extracted conjunctions the full induced block agrees with the
G7 component computed from cross edges alone. It recovers every edge
of the original witness, including edges internal to either side. -/
theorem witness_block {s : Multiset (Witness ι A B)} {w : Witness ι A B}
    (p : Piece H (collect s (witnessGraph A B))) (hw : w ∈ s)
    (hx : x ∈ (witnessGraph A B w).support) :
    let g := collect s (witnessGraph A B)
    (∀ y, Together H (hit (recs g)) x y ↔ y ∈ (witnessGraph A B w).support) ∧
    g.induced (Together H (hit (recs g)) x) = witnessGraph A B w := by
  have r := witness_recovery p.nd hw hx
  have closed : ClosedIn H (hit (recs (collect s (witnessGraph A B))))
      {v | v ∈ (witnessGraph A B w).support} := by
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hw
    rw [collect_cons] at p ⊢
    have q := (piece_merge (witness_closed w) (Closed.collect witness_closed)).mp p
    intro u v _ n e m
    rw [hit_recs,support_merge,Multiset.mem_add] at n
    exact n.resolve_right (fun h => Bool.false_ne_true ((q.across m h).mp e))
  have eq (y) : Together H (hit (recs (collect s (witnessGraph A B)))) x y ↔
      y ∈ (witnessGraph A B w).support :=
    ⟨fun t => t _ closed hx,
      fun m => cross_together p (Closed.collect witness_closed) ((r.1 y).mpr m)⟩
  have same : Together H (hit (recs (collect s (witnessGraph A B)))) x =
      (collect s (witnessGraph A B)).CrossConnected x :=
    funext fun y => propext ((eq y).trans (r.1 y).symm)
  exact ⟨eq,(congrArg (collect s (witnessGraph A B)).induced same).trans r.2⟩

end PWS.LKStar.Units.Image
