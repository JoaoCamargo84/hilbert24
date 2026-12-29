import ProofsWithoutSyntax.LKStarUnitETreeForest
import ProofsWithoutSyntax.LKStarUnitETreeIso

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers row target joins pairs singles
  joinOK_of_iso)
open PWS.LKStar.Units.Structural.Compound (Target Frame Calculation Lawful Reduce ForestReduce
  WeakReduce Images)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.CutTree (tag tag_eq Walk IsTree Linked Component links block block_eq
  blocks_finite residual Touch merge_iff merged_iff linked_initial linked_erase component_count)
open PWS.LKStar.Units.Structural.Atomic (Strong StrongAt WideImage FullImage WeakImage WideFree
  FullFree WeakFree)
open PWS.LKStar.Units.Structural.Image (HasConj)

/-! # Exact node counts and the terminal proof -/

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D} {l : List E}
  {Z Y : Annals D.Ω} {C : Calculation}

/-- Finiteness and incomparability of the preassigned boundary are
independent even of the choice of input proofs. -/
theorem Diagram.external_target (D : Diagram V E) : Target D.Ω := by
  obtain ⟨v⟩ := D.tree.inhabited
  refine ⟨by rw [← D.scope_final v]; exact D.scope_incomp _ _,?_⟩
  apply (Set.finite_iUnion (fun w => (D.target w).fin.image (tag w))).subset
  intro z m
  obtain ⟨A,g⟩ := Option.ne_none_iff_exists'.mp m
  obtain ⟨w,x,rfl,a,_⟩ := Diagram.external_spec.mp g
  exact Set.mem_iUnion.mpr ⟨w,x,Option.ne_none_iff_exists'.mpr ⟨A,a⟩,rfl⟩

/-- No two distinct components can have the same lookup entry. An
Annals graph is nonempty, so its target contains at least one site. -/
theorem State.node_eq_iff (s : State D) (u v : V) :
    s.node u = s.node v ↔ Linked D.d s.todo u v := by
  refine ⟨?_,s.same⟩
  intro h
  obtain ⟨w⟩ := (s.node u).X.isCograph.1
  let p := (s.node u).X.h w
  have k : (s.node u).Γ p.z ≠ none := Option.ne_none_iff_exists'.mpr ⟨_,p.live⟩
  apply Diagram.scope_disjoint (z:=p.z)
  · rwa [← s.owns]
  · rw [← s.owns,← h]
    exact k

theorem State.external_owner (s : State D) {z : Addr} {A : Formula}
    (g : D.Ω z = some A) :
    ∃! q : Component D.d s.todo, (s.current q).Γ z = some A := by
  obtain ⟨v,x,rfl,k,_⟩ := Diagram.external_spec.mp g
  have live := ((s.boundary _ _).mp g).1
  exact s.unique_owner k (fun i b a => (Finset.notMem_empty i (live i b a)).elim)

theorem two_components_iff :
    Nat.card (Component D.d s.todo) = 2 ↔ ∃ e, s.todo = {e} := by
  rw [component_count D.tree,← Finset.card_eq_one]
  omega

/-- One cut on the sole remaining edge, with the actual current proofs. -/
theorem two_components (K : Lawful C) (a : Nat.card (Component D.d s.todo) = 2) :
    ∃ e, ∃ m : s.todo = {e}, ∀ Z : Annals D.Ω,
      (∃ t, Move C s e t ∧ Final t Z) ↔
        C (s.last_frame m) (s.side e false).X (s.side e true).X Z := by
  obtain ⟨e,m⟩ := two_components_iff.mp a
  exact ⟨e,m,two_node_iff K m⟩

/-- Uniqueness is at a fixed terminal state. Different runs may differ. -/
theorem Final.unique (h : Final s Z) (g : Final s Y) : Z = Y := by
  obtain ⟨v⟩ := D.tree.inhabited
  obtain ⟨_,_,a⟩ := h.2 v
  obtain ⟨_,_,b⟩ := g.2 v
  have k := a.symm.trans b
  cases k
  rfl

theorem maximal_from_input [Fintype E] (K : Lawful C) {p : D.Input}
    (r : Steps C (start p) l t) (h : Terminal C t) :
    l.Perm (Finset.univ : Finset E).toList ∧ l.length = Fintype.card E ∧
    Nat.card (Component D.d t.todo) = 1 ∧ ∃! Z, Final t Z ∧ Images Z := by
  obtain ⟨k,a,Z,g,i⟩ := maximal K r h
  refine ⟨a,by simpa [start] using k,?_,Z,⟨g,i⟩,fun _ b => b.1.unique g⟩
  rw [component_count D.tree,g.1,Finset.card_empty]

/-- All realization criteria over the fixed original boundary, for any
attained representative. The number of vertices is replaced by the number
of colours, and the weak criteria carry the test on units. -/
theorem realizations (p : Attains C s l Z) :
    FullImage Z ∧ WideImage Z ∧ (WeakImage Z ↔ UnitOK Z) ∧ (Strong Z ↔ Covers Z) ∧
    (∀ k, StrongAt Z k ↔ Covers Z ∧ pairs Z + singles Z = 1 + joins Z + k) ∧
    (WideFree Z ↔ HasConj D.Ω ∨ pairs Z + singles Z = 1) ∧
    (FullFree Z ↔ HasConj D.Ω ∨ pairs Z + singles Z = 1) ∧
    (WeakFree Z ↔ UnitOK Z ∧ (HasConj D.Ω ∨ pairs Z + singles Z = 1)) := by
  have i := p.images
  exact ⟨i.full,i.wide,i.weak,i.coverage,i.count,i.wideFree,i.fullFree,i.weakFree⟩

end PWS.LKStar.Units.Structural.CutTree
