import ProofsWithoutSyntax.LKStarUnitETreeBoundary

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

/-! # A proof per current component

The node lookup table is indexed by original vertices. It factors through
the component quotient, so in particular two ends merged by a calculation
always refer to the very same proof. -/

structure Node where
  Γ : ASeq
  X : Annals Γ
  target : Target Γ
  ok : JoinOK X

namespace Node

variable {Γ : ASeq} {X : Annals Γ} {n : Node}

/-- Literal equality of the proof at the indicated target, allowing for
the dependent index. Isomorphism is a separate relation. -/
def Has (n : Node) (X : Annals Γ) := ∃ a h, n = ⟨Γ,X,a,h⟩

lemma own (n : Node) : n.Has n.X := ⟨n.target,n.ok,rfl⟩

theorem has_of_eq (a : n.Γ = Γ) : ∃ X : Annals Γ, n.Has X := by
  subst Γ
  exact ⟨_,n.own⟩

theorem Has.graph (k : n.Has X) : JoinOK X := by
  obtain ⟨_,h,_⟩ := k
  exact h

theorem Has.images (k : n.Has X) : Images X := by
  obtain ⟨a,h,_⟩ := k
  exact Compound.images a h

end Node

variable {V E : Type} [Fintype V] {D : Diagram V E}

/-- Well-formedness is indexed only by the original diagram. It imposes
no condition on the multiplicities of pending ports. -/
structure State (D : Diagram V E) where
  todo : Finset E
  node : V → Node
  same : ∀ {u v}, Linked D.d todo u v → node u = node v
  owns : ∀ v, (node v).Γ = D.scope todo v

namespace State

variable (s : State D) {e : E} {u v : V} {x z : Addr} {A : Formula}

def current : Component D.d s.todo → Node :=
  Quotient.lift s.node (fun _ _ h => s.same h)

theorem current_block (v : V) : s.current (block D.d s.todo v) = s.node v := rfl

theorem tree : IsTree (residual D.d s.todo) := D.tree.residual_tree _

theorem occurs : (s.node u).Γ z = some A ↔
    ∃ v x, tag v x = z ∧ Linked D.d s.todo u v ∧ D.Live s.todo z ∧ D.Γ v x = some A := by
  rw [s.owns,Diagram.scope_spec]

theorem unique_owner (g : D.Γ v x = some A) (m : D.Live s.todo (tag v x)) :
    ∃! q : Component D.d s.todo, (s.current q).Γ (tag v x) = some A := by
  refine ⟨block D.d s.todo v,?_,?_⟩
  · change (s.node v).Γ (tag v x) = some A
    rw [s.owns]
    exact (Diagram.owner g m).mpr rfl
  · intro q a
    obtain ⟨w,rfl⟩ := Quotient.exists_rep q
    change (s.node w).Γ _ = _ at a
    rw [s.owns] at a
    exact (Diagram.owner g m).mp a

theorem boundary (z : Addr) (A : Formula) :
    D.Ω z = some A ↔ D.Live ∅ z ∧ ∃ q, (s.current q).Γ z = some A := by
  rw [Diagram.Ω,Diagram.collect_spec]
  constructor
  · rintro ⟨v,x,rfl,_,l,g⟩
    have m : D.Live s.todo (tag v x) := fun i b k => (Finset.notMem_empty i (l i b k)).elim
    exact ⟨l,(s.unique_owner g m).exists⟩
  · rintro ⟨l,q,a⟩
    obtain ⟨u,rfl⟩ := Quotient.exists_rep q
    obtain ⟨v,x,h,_,_,g⟩ := s.occurs (u:=u) |>.mp a
    exact ⟨v,x,h,trivial,l,g⟩

/-- Lookup uses only the incidence. The graph calculation gets the entire
current Annals proof, including the current preimage of the port. A constant
or compound port can have become blank here. -/
def side (e : E) (b : Bool) := s.node (D.d e b)

theorem port (m : e ∈ s.todo) (b : Bool) :
    (s.side e b).Γ (D.port e b) = some (D.label e b) := by
  rw [side,s.owns]
  exact Diagram.port_at m b

theorem unique_port (m : e ∈ s.todo) (b : Bool) :
    ∃! q : Component D.d s.todo, (s.current q).Γ (D.port e b) = some (D.label e b) := by
  apply s.unique_owner _ (Diagram.live_port m)
  cases b
  · exact D.first e
  · exact D.second e

theorem frame (m : e ∈ s.todo) :
    Frame (s.side e false).Γ (s.side e true).Γ (D.merged s.todo e)
      (D.port e false) (D.port e true) (D.A e) := by
  rw [side,side,s.owns,s.owns]
  exact D.frame m

theorem merged_target (m : e ∈ s.todo) : Target (D.merged s.todo e) :=
  ⟨D.scope_incomp _ _, (s.frame m).finite (s.side e false).target (s.side e true).target⟩

/-- Install the new node on the union of the two incident components. -/
def install (e : E) (n : Node) (a : n.Γ = D.merged s.todo e) : State D where
  todo := s.todo.erase e
  node v := if Touch D.d s.todo e v then n else s.node v
  same := by
    intro u v k
    rcases merge_iff.mp k with p|⟨l,r⟩
    · have iff : Touch D.d s.todo e u ↔ Touch D.d s.todo e v :=
        ⟨fun h => h.along p,fun h => h.along p.symm⟩
      simp only [iff,s.same p]
    · simp [l,r]
  owns := by
    intro v
    split
    next h => exact a.trans (Diagram.scope_congr h.merged)
    next h => exact (s.owns v).trans (Diagram.scope_off h).symm

theorem installed (e : E) (n : Node) (a : n.Γ = D.merged s.todo e) :
    (s.install e n a).side e false = n :=
  ite_eq_left (Touch.left _ _ _)

theorem end_target (k : s.todo = ∅) (v : V) : (s.node v).Γ = D.Ω := by
  rw [s.owns,k,D.scope_final]

theorem end_node (k : s.todo = ∅) (u v : V) : s.node u = s.node v :=
  s.same (by rw [k]; exact D.tree.linked_final _ _)

end State

/-- Freshen once, even if every local sequent uses the same addresses. -/
def start [Fintype E] (p : D.Input) : State D where
  todo := Finset.univ
  node v := ⟨_,tagProof v (p.X v),tagged_target v (D.target v),
    (tagProof_join _ _).mpr (p.ok v)⟩
  same := by
    intro u v k
    obtain rfl := linked_initial.mp k
    rfl
  owns v := (D.scope_initial v).symm

end PWS.LKStar.Units.Structural.CutTree
