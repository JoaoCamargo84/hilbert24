import ProofsWithoutSyntax.LKStarTreeForest
import ProofsWithoutSyntax.LKStarTreeIso

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree

open Image
open Compound (Images Reduce)
open Atomic (Strong StrongAt WeakImage FullImage WeakFree FullFree)

/-! # Exact node counts and the terminal proof -/

variable {V E : Type} {d : E → Bool → V} {R : Finset E} {e : E}

/-- The natural projection on components after erasing one name. -/
def collapse (d : E → Bool → V) (R : Finset E) (e : E) :
    Component d R → Component d (R.erase e) :=
  Quotient.lift (block d (R.erase e)) (fun _ _ k => block_eq.mpr (linked_erase k e))

/-- Restrict the projection by omitting just the old second endpoint.
This gives a bijection, even when both endpoints have other incident cuts. -/
theorem collapse_bijective (t : IsTree d) (h : e ∈ R) :
    Function.Bijective (fun q : {q : Component d R // q ≠ block d R (d e true)} =>
      collapse d R e q.val) := by
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ a
    obtain ⟨u,rfl⟩ := Quotient.exists_rep x
    obtain ⟨v,rfl⟩ := Quotient.exists_rep y
    change block d (R.erase e) u = block d (R.erase e) v at a
    apply Subtype.ext
    apply block_eq.mpr
    rcases merge_iff.mp (block_eq.mp a) with p|⟨l,r⟩
    · exact p
    · have b := l.resolve_right (fun p => hx (block_eq.mpr p.symm))
      have c := r.resolve_right (fun p => hy (block_eq.mpr p.symm))
      exact b.symm.trans c
  · intro q
    obtain ⟨u,rfl⟩ := Quotient.exists_rep q
    by_cases a : block d R u = block d R (d e true)
    · have n : block d R (d e false) ≠ block d R (d e true) :=
        fun b => t.separate h (block_eq.mp b)
      exact ⟨⟨_,n⟩,block_eq.mpr (Touch.merged (.inr (block_eq.mp a).symm))⟩
    · exact ⟨⟨_,a⟩,rfl⟩

theorem component_drop [Finite V] (t : IsTree d) (h : e ∈ R) :
    Nat.card (Component d R) = Nat.card (Component d (R.erase e)) + 1 := by
  let _ := blocks_finite d R
  let p := fun q : Component d R => q = block d R (d e true)
  have one : Nat.card {q // p q} = 1 := Nat.card_eq_one_iff_exists.mpr
    ⟨⟨_,rfl⟩,fun q => Subtype.ext q.property⟩
  have rest : Nat.card {q // ¬ p q} = Nat.card (Component d (R.erase e)) :=
    Nat.card_congr (Equiv.ofBijective _ (collapse_bijective t h))
  rw [← Nat.card_congr (Equiv.sumCompl p),Nat.card_sum,one,rest,Nat.add_comm]

theorem component_count [Finite V] (t : IsTree d) (R : Finset E) :
    Nat.card (Component d R) = R.card + 1 := by
  induction R using Finset.induction_on with
  | empty =>
    obtain ⟨x,_,a⟩ := t.one_block
    exact Nat.card_eq_one_iff_exists.mpr ⟨x,fun y => a y trivial⟩
  | insert e R h ih =>
    rw [component_drop t (Finset.mem_insert_self e R),Finset.erase_insert h,ih,
      Finset.card_insert_of_notMem h]

variable [Fintype V] {D : Diagram V E} {s t : State D} {l : List E}
  {Z Y : Annals D.Ω}

/-- Finiteness and incomparability of the preassigned boundary are
independent even of the choice of input proofs. -/
theorem Diagram.external_target (D : Diagram V E) : Compound.Target D.Ω := by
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

theorem State.external_owner (s : State D) {z : Perm.Addr} {A : Formula}
    (g : D.Ω z = some A) :
    ∃! q : Component D.d s.todo, (s.current q).Γ z = some A := by
  obtain ⟨v,x,rfl,k,_⟩ := Diagram.external_spec.mp g
  have live := ((s.boundary _ _).mp g).1
  exact s.unique_owner k (fun i b a => (Finset.notMem_empty i (live i b a)).elim)

theorem two_components_iff :
    Nat.card (Component D.d s.todo) = 2 ↔ ∃ e, s.todo = {e} := by
  rw [component_count D.tree,← Finset.card_eq_one]
  omega

/-- G8b on the sole remaining edge, with the actual current proofs. -/
theorem two_components (a : Nat.card (Component D.d s.todo) = 2) :
    ∃ e, ∃ m : s.todo = {e}, ∀ Z : Annals D.Ω,
      (∃ t, Step s e t ∧ Final t Z) ↔
        Reduce (s.last_frame m) (s.side e false).X (s.side e true).X Z := by
  obtain ⟨e,m⟩ := two_components_iff.mp a
  exact ⟨e,m,two_node_iff m⟩

/-- Uniqueness is at a fixed terminal state. Different runs may differ. -/
theorem Final.unique (h : Final s Z) (g : Final s Y) : Z = Y := by
  obtain ⟨v⟩ := D.tree.inhabited
  obtain ⟨_,_,a⟩ := h.2 v
  obtain ⟨_,_,b⟩ := g.2 v
  have k := a.symm.trans b
  cases k
  rfl

theorem maximal_from_input [Fintype E] {p : D.Input}
    (r : Run (start p) l t) (h : Terminal t) :
    l.Perm (Finset.univ : Finset E).toList ∧ l.length = Fintype.card E ∧
    Nat.card (Component D.d t.todo) = 1 ∧ ∃! Z, Final t Z ∧ Images Z := by
  obtain ⟨k,a,Z,g,i⟩ := maximal r h
  refine ⟨a,by simpa [start] using k,?_,Z,⟨g,i⟩,fun _ b => b.1.unique g⟩
  rw [component_count D.tree,g.1,Finset.card_empty]

/-- All realization criteria over the fixed original boundary, for any
attained representative. J counts the induced conjunction components. -/
theorem realizations (p : Attains s l Z) :
    WeakImage Z ∧ FullImage Z ∧ (Strong Z ↔ Covers Z) ∧
    (∀ k, StrongAt Z k ↔ Covers Z ∧ Nat.card Z.W = 2 * (1 + joins Z + k)) ∧
    (WeakFree Z ↔ HasConj D.Ω ∨ Nat.card Z.W = 2) ∧
    (FullFree Z ↔ HasConj D.Ω ∨ Nat.card Z.W = 2) := by
  have i := p.images
  exact ⟨i.weak,i.full,i.coverage,i.count,i.weakFree,i.fullFree⟩

end PWS.LKStar.CutTree
