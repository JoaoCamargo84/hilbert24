import ProofsWithoutSyntax.LKStarUnitEStepwiseOwner
import ProofsWithoutSyntax.LKStarUnitEStepwiseBack

/-! # Who owns a pending copy

In a literal phase the box stores a set of pending links. Each of them
lies below exactly one cut of the present code. A cut owns at least one
link, because its marked socket is hit. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing Drop Plain)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen PWS.LKStar.Units.Structural.Gentzen.Graft
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.CutTree (State Diagram Node)
open PWS.LKStar.CutTree (Touch Linked)
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Nonliteral)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (Scene)

section
variable {ι κ μ : Type} {P : Stock ι κ μ} {c : Ctl} {I : Row ι} {S T : Multiset ι}
  {α : Roster ι}

/-- The hits at the marked sockets of a row, the last socket first. -/
def loads (α : Roster ι) : List (Multiset ι) := ((α.filter (·.2)).map lot).reverse

lemma loads_sum (α : Roster ι) : (loads α).sum = lots α := by
  rw [loads,List.sum_reverse]
  induction α with
  | nil => rfl
  | cons x α i =>
    rcases x with ⟨x,_|_⟩
    · simpa using i
    · simpa [lots] using i

lemma loads_length (α : Roster ι) : (loads α).length = charges (stamp α) := by
  rw [loads,List.length_reverse,List.length_map]
  induction α with
  | nil => rfl
  | cons x α i =>
    rcases x with ⟨x,_|_⟩
    · simpa [stamp,charges] using i
    · simpa [stamp,charges] using i

lemma loads_pos (h : ∀ x ∈ α, x.2 = true → x.1.val ≠ none) : ∀ m ∈ loads α, m ≠ 0 := by
  intro m k
  obtain ⟨⟨x,b⟩,k',rfl⟩ := List.mem_map.mp (List.mem_reverse.mp k)
  obtain ⟨k',e⟩ := List.mem_filter.mp k'
  simp only at e
  subst e
  have g := h _ k' rfl
  cases x with
  | gap => exact (g rfl).elim
  | hit v =>
    obtain ⟨u,m⟩ := extract_nonempty v.1 v.2
    intro e
    simp only [lot,ite_true,Multiset.map_eq_zero] at e
    exact Multiset.notMem_zero u (e ▸ m)

lemma owners_length (c : Ctl) : c.owners.length = c.claims.length := List.length_map _

/-- Every pending link lies below one claimed cut, and every claimed
cut has a pending link below it. -/
theorem Trail.shares [Fintype ι] (h : Trail P c I S T) : ∃ m : List (Multiset ι),
    m.length = c.owners.length ∧ m.sum = T ∧ ∀ s ∈ m, s ≠ 0 := by
  induction h with
  | done e => exact ⟨[],rfl,e.symm,by simp⟩
  | @send A D Q p w α I S T _ _ _ e _ g _ _ hT =>
    subst e hT
    exact ⟨loads α,by rw [loads_length,owners_send,List.length_map,spots_length],loads_sum α,
      loads_pos g.vital⟩
  | ex _ _ _ i | wk _ _ i | par _ _ i | ctr _ _ _ i =>
    obtain ⟨m,a,b,c⟩ := i
    exact ⟨m,by rw [a]; simp [Ctl.owners,Ctl.claims],b,c⟩
  | mix _ _ _ _ _ hT _ _ i j | tensor _ _ _ _ _ hT _ _ i j =>
    obtain ⟨m,a,b,c⟩ := i
    obtain ⟨m',a',b',c'⟩ := j
    refine ⟨m ++ m',?_,by rw [List.sum_append,b,b',hT],fun s k => ?_⟩
    · rw [List.length_append,a,a']; simp [Ctl.owners,Ctl.claims]
    · rcases List.mem_append.mp k with k|k
      exacts [c s k,c' s k]
end

lemma sum_disjoint {ι : Type} {m : List (Multiset ι)} (h : m.sum.Nodup) :
    m.Pairwise Disjoint := by
  induction m with
  | nil => exact .nil
  | cons s m i =>
    rw [List.sum_cons,Multiset.nodup_add] at h
    refine .cons (fun t k => ?_) (i h.2.1)
    exact h.2.2.mono_right (List.le_sum_of_mem k)

variable {b : Batch} {xs ys : List Addr} {c : Ctl} {r : Finset b.L.Hit} {o : Bool}

/-- The cuts of the present code share out the pending links of the
box. No link is shared by two cuts and none is left out. -/
theorem Cast.shares (h : Cast b o xs ys c r) : ∃ m : List (Multiset b.L.ι),
    m.length = c.owners.length ∧ m.sum = pendingOf r ∧ (∀ s ∈ m, s ≠ 0) ∧
      m.Pairwise Disjoint := by
  have n : (pendingOf r).Nodup := r.nodup.map Subtype.val_injective
  suffices ∃ m : List (Multiset b.L.ι),
      m.length = c.owners.length ∧ m.sum = pendingOf r ∧ ∀ s ∈ m, s ≠ 0 by
    obtain ⟨m,a,b,c⟩ := this
    exact ⟨m,a,b,c,sum_disjoint (b ▸ n)⟩
  cases h with
  | straight _ _ t => exact t.shares
  | done _ e | shut _ e => exact ⟨[],rfl,(pending_zero.mpr e).symm,by simp⟩
  | turned _ _ _ _ t =>
    obtain ⟨m,a,b,c⟩ := t.shares
    exact ⟨m,by rw [a]; simp [Ctl.owners,Ctl.claims],b,c⟩

/-! ## In the whole term -/

variable {V E : Type} [Fintype V] {D : Diagram V E} {s : State D} {Γ : ASeq}

/-- The active cuts of a related pair. The claims list all cuts of the
body and none twice. In a compound phase the panel has the same owners,
and each claimed cut stands at its marked socket with its template. In
a literal phase the claimed cuts share out the pending links. -/
theorem Meets.claims {k : Core E} {C : Hole E k.Ω Γ} {c : Ctl} {h : Fine c k.L k.M}
    {e : E} {b : Box} (m : Meets (.busy k C c h) (.busy s e b)) :
    c.claims.map Prod.snd = sites c.code ∧ (c.claims.map fun t => t.2.path).Nodup ∧
      c.owners.Nodup ∧ match b with
        | .chart _ _ a => owners a = c.owners ∧ ∀ t ∈ c.claims, Owned a t
        | .copies b r => ∃ m : List (Multiset b.L.ι), m.length = c.owners.length ∧
            m.sum = pendingOf r ∧ (∀ s ∈ m, s ≠ 0) ∧ m.Pairwise Disjoint := by
  refine ⟨claims_cover h,claims_disjoint h,owners_nodup c,?_⟩
  cases m with
  | chart _ _ h => exact ⟨h.owners,h.owned⟩
  | copies _ _ h => exact h.shares

end PWS.LKStar.Units.Structural.Stepwise
