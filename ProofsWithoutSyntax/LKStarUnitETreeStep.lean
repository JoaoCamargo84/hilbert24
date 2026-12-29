import ProofsWithoutSyntax.LKStarUnitETreeState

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

/-! # Arbitrary-edge contraction

A step exhibits the actual calculation for one cut. The calculus enters
only through `Lawful`, so the full and the weak trees share every proof
below. In particular `step_iff` ranges over *all* Annals outputs, with no
hypothesis on their image.
-/

def AtCut (C : Calculation) (i j : Addr) (A : Formula) (l r n : Node) : Prop :=
  ∃ f : Frame l.Γ r.Γ n.Γ i j A, C f l.X r.X n.X

variable {V E : Type} [Fintype V] {D : Diagram V E}

structure Move (C : Calculation) (s : State D) (e : E) (t : State D) : Prop where
  pending : e ∈ s.todo
  erase : t.todo = s.todo.erase e
  result : AtCut C (D.port e false) (D.port e true) (D.A e)
    (s.side e false) (s.side e true) (t.side e false)
  off : ∀ v, ¬ Touch D.d s.todo e v → t.node v = s.node v

abbrev FullStep := Move (D:=D) (@Reduce)
abbrev WeakStep := Move (D:=D) (@WeakReduce)

def Final (s : State D) (Z : Annals D.Ω) : Prop :=
  s.todo = ∅ ∧ ∀ v, (s.node v).Has Z

variable {s t : State D} {e f : E} {C : Calculation}

theorem State.final (h : s.todo = ∅) : ∃ Z, Final s Z := by
  obtain ⟨u⟩ := D.tree.inhabited
  obtain ⟨Z,a⟩ := Node.has_of_eq (s.end_target h u)
  exact ⟨Z,h,fun v => (s.end_node h u v) ▸ a⟩

theorem Final.images {Z : Annals D.Ω} (h : Final s Z) : Images Z := by
  obtain ⟨u⟩ := D.tree.inhabited
  exact (h.2 u).images

theorem Move.names (h : Move C s e t) : f ∈ t.todo ↔ f ≠ e ∧ f ∈ s.todo := by
  rw [h.erase,Finset.mem_erase]

theorem Move.count (h : Move C s e t) : t.todo.card + 1 = s.todo.card := by
  rw [h.erase,Finset.card_erase_add_one h.pending]

theorem Move.merged (h : Move C s e t) {v : V} (p : Touch D.d s.todo e v) :
    t.node v = t.side e false := by
  apply t.same
  rw [h.erase]
  exact p.merged.symm

theorem Move.ports (h : Move C s e t) (m : f ∈ s.todo) (n : f ≠ e) (b : Bool) :
    f ∈ t.todo ∧ (t.side f b).Γ (D.port f b) = some (D.label f b) ∧
    ∃! q : Component D.d t.todo, (t.current q).Γ (D.port f b) = some (D.label f b) := by
  have a := h.names.mpr ⟨n,m⟩
  exact ⟨a,t.port a b,t.unique_port a b⟩

theorem Move.removed (h : Move C s e t) (b : Bool) (v : V) :
    (t.node v).Γ (D.port e b) = none := by
  by_contra k
  obtain ⟨_,a⟩ := Option.ne_none_iff_exists'.mp k
  obtain ⟨_,_,_,_,l,_⟩ := t.occurs.mp a
  exact (h.names.mp (l e b rfl)).1 rfl

/-- A step in which both the ports and the output are explicitly specified. -/
theorem install_move (m : e ∈ s.todo) {n : Node} (a : n.Γ = D.merged s.todo e)
    (k : AtCut C (D.port e false) (D.port e true) (D.A e)
      (s.side e false) (s.side e true) n) :
    Move C s e (s.install e n a) := by
  refine ⟨m,rfl,?_,fun v h => ite_eq_right h⟩
  rwa [s.installed]

theorem atCut_has {l r n : Node} {i j : Addr} {A : Formula} {Ω : ASeq} {Z : Annals Ω}
    (f : Frame l.Γ r.Γ Ω i j A) (h : n.Has Z) :
    AtCut C i j A l r n ↔ C f l.X r.X Z := by
  obtain ⟨a,g,rfl⟩ := h
  exact ⟨fun ⟨_,k⟩ => k,fun k => ⟨f,k⟩⟩

theorem step_iff (K : Lawful C) (m : e ∈ s.todo) (Z : Annals (D.merged s.todo e)) :
    (∃ t, Move C s e t ∧ (t.side e false).Has Z) ↔
      C (s.frame m) (s.side e false).X (s.side e true).X Z := by
  constructor
  · rintro ⟨t,r,h⟩
    exact (atCut_has (C:=C) (s.frame m) h).mp r.result
  · intro k
    let n : Node := ⟨_,Z,s.merged_target m,
      K.sound k (s.merged_target m).inc (s.side e false).ok (s.side e true).ok⟩
    refine ⟨s.install e n rfl,install_move m rfl ⟨s.frame m,k⟩,?_⟩
    rw [s.installed]
    exact n.own

/-- The selected edge may be internal. No conditions are imposed on
the two current fibres or the fibres of any other attached cuts. -/
theorem contract (K : Lawful C) (m : e ∈ s.todo) : ∃ t, Move C s e t := by
  obtain ⟨Z,k⟩ := K.total (s.frame m) (s.side e false).target
    (s.side e true).target (s.merged_target m).inc (s.side e false).ok (s.side e true).ok
  obtain ⟨t,h,_⟩ := (step_iff K m Z).mpr k
  exact ⟨t,h⟩

theorem State.last_frame (h : s.todo = {e}) :
    Frame (s.side e false).Γ (s.side e true).Γ D.Ω (D.port e false) (D.port e true) (D.A e) := by
  have k := s.frame (e:=e) (by simp [h])
  have a : D.merged s.todo e = D.Ω := by
    rw [Diagram.merged,h,Finset.erase_singleton,D.scope_final]
  rwa [a] at k

/-- With a single edge left, exact final outcomes are precisely the results
of the one cut on the chosen frame, including isomorphic representatives. -/
theorem two_node_iff (K : Lawful C) (h : s.todo = {e}) (Z : Annals D.Ω) :
    (∃ t, Move C s e t ∧ Final t Z) ↔
      C (s.last_frame h) (s.side e false).X (s.side e true).X Z := by
  constructor
  · rintro ⟨t,r,a⟩
    exact (atCut_has (C:=C) (s.last_frame h) (a.2 _)).mp r.result
  · intro k
    have m : e ∈ s.todo := by simp [h]
    have a : D.Ω = D.merged s.todo e := by
      rw [Diagram.merged,h,Finset.erase_singleton,D.scope_final]
    have i : Target D.Ω := a.symm ▸ s.merged_target m
    let n : Node := ⟨_,Z,i,K.sound k i.inc (s.side e false).ok (s.side e true).ok⟩
    let t := s.install e n a
    have step : Move C s e t := install_move m a ⟨_,k⟩
    have end' : t.todo = ∅ := by rw [step.erase,h,Finset.erase_singleton]
    refine ⟨t,step,end',fun v => ?_⟩
    rw [t.end_node end' v (D.d e false)]
    change (t.side e false).Has Z
    rw [show t.side e false = n from s.installed e n a]
    exact n.own

end PWS.LKStar.Units.Structural.CutTree
