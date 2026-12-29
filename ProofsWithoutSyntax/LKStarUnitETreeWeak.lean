import ProofsWithoutSyntax.LKStarUnitETreeExact

/-! G7e. The full and the weak trees.

Both are instances of the generic theorems. In the full calculus every
state consists of proofs in the full image. In the weak calculus the
invariant is the test on units at every component. It holds after a step
at the new component whatever the premises were, so a nonempty run ends in
the weak image. With no edges the input itself has to pass the test. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers row target joins pairs singles
  joinOK_of_iso unitOK_of_iso)
open PWS.LKStar.Units.Structural.Compound (Target Frame Calculation Lawful Reduce ForestReduce
  WeakReduce WeakForest Images full_lawful weak_lawful)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.CutTree (tag tag_eq Walk IsTree Linked Component links block block_eq
  blocks_finite residual Touch merge_iff merged_iff linked_initial linked_erase component_count)
open PWS.LKStar.Units.Structural.Atomic (Strong StrongAt WideImage FullImage WeakImage WideFree
  FullFree WeakFree)
open PWS.LKStar.Units.Structural.Image (HasConj)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D} {e : E} {l r : List E}
  {Z : Annals D.Ω} {C : Calculation}

/-- Every component passes the test on units. -/
def State.Weak (s : State D) : Prop := ∀ v, UnitOK (s.node v).X

/-- Every initial proof lies in the weak image of its own target. -/
def Diagram.Input.Weak (p : D.Input) : Prop := ∀ v, UnitOK (p.X v)

omit [Fintype V] in
theorem Diagram.Input.weak_iff (p : D.Input) : p.Weak ↔ ∀ v, WeakImage (p.X v) :=
  forall_congr' fun v => ((Compound.images (D.target v) (p.ok v)).weak).symm

theorem start_weak [Fintype E] {p : D.Input} (h : p.Weak) : (start p).Weak :=
  fun v => (tagProof_unit v _).mpr (h v)

/-- The new component passes the test for arbitrary current premises. -/
theorem weak_result (h : WeakStep s e t) : UnitOK (t.side e false).X := by
  obtain ⟨f,r⟩ := h.result
  exact (r.weak (s.side e false).target (s.side e true).target (t.side e false).target.inc
    (s.side e false).ok (s.side e true).ok).unit

theorem weak_move (h : WeakStep s e t) (a : s.Weak) : t.Weak := by
  intro v
  by_cases k : Touch D.d s.todo e v
  · rw [h.merged k]; exact weak_result h
  · rw [h.off v k]; exact a v

theorem weak_run (h : WeakRun s l t) (a : s.Weak) : t.Weak := by
  induction h with
  | nil => exact a
  | cons k _ ih => exact ih (weak_move k a)

theorem Final.unit (h : Final s Z) (a : s.Weak) : UnitOK Z := by
  obtain ⟨v⟩ := D.tree.inhabited
  obtain ⟨_,_,e⟩ := h.2 v
  have k := a v
  rw [e] at k
  exact k

/-- After the last step there is one component, so its test is the test of
the outcome. Earlier states need not pass it. -/
theorem weak_last (h : WeakStep s e t) (f : Final t Z) : UnitOK Z := by
  obtain ⟨_,_,a⟩ := f.2 (D.d e false)
  have k := weak_result h
  change UnitOK (t.node (D.d e false)).X at k
  rw [a] at k
  exact k

theorem weak_nonempty (h : WeakRun s l t) (n : l ≠ []) (f : Final t Z) : UnitOK Z := by
  induction h with
  | nil => exact (n rfl).elim
  | cons k r ih =>
    cases r with
    | nil => exact weak_last k f
    | cons => exact ih (List.cons_ne_nil _ _) f

/-- Exact condition for a weak outcome to stay in the weak image. Only the
empty run asks for anything. -/
theorem weak_outcome (h : Attains @WeakReduce s l Z) (a : l ≠ [] ∨ s.Weak) : WeakImage Z := by
  have g := h.images
  obtain ⟨X,⟨t,r,f⟩,i⟩ := h
  have u : UnitOK X := by
    rcases a with a|a
    · exact weak_nonempty r a f
    · exact f.unit (weak_run r a)
  exact g.weak.mpr (unitOK_of_iso i u)

theorem full_outcome (h : Attains C s l Z) : FullImage Z ∧ WideImage Z :=
  ⟨h.images.full,h.images.wide⟩

/-- Normalization in the full calculus, in any prescribed order. -/
theorem full_normalization [Fintype E] (p : D.Input)
    (order : l.Perm (Finset.univ : Finset E).toList) :
    ∃ log : List (E × State D), ∃ t Z, log.map Prod.fst = l ∧
      Trace @Reduce (start p) log t ∧ Trace @ForestReduce (start p) log t ∧ Final t Z ∧
      Images Z ∧ FullImage Z ∧ log.length = Fintype.card E := by
  obtain ⟨w,t,Z,a,b,c,f,i,n⟩ := normalization full_lawful full_agrees p order
  exact ⟨w,t,Z,a,b,c,f,i,i.full,n⟩

/-- Normalization in the weak calculus, from proofs in the weak image. Both
calculations, on graphs and on forests, pass through the same states. -/
theorem weak_normalization [Fintype E] (p : D.Input) (h : p.Weak)
    (order : l.Perm (Finset.univ : Finset E).toList) :
    ∃ log : List (E × State D), ∃ t Z, log.map Prod.fst = l ∧
      Trace @WeakReduce (start p) log t ∧ Trace @WeakForest (start p) log t ∧ Final t Z ∧
      Images Z ∧ WeakImage Z ∧ log.length = Fintype.card E ∧ ∀ q ∈ log, q.2.Weak := by
  obtain ⟨t,Z,r,f,i,n⟩ := cut_elimination weak_lawful p order
  obtain ⟨w,k,rfl⟩ := trace_iff.mp r
  refine ⟨w,t,Z,rfl,k,(trace_forest weak_agrees).mp k,f,i,
    i.weak.mpr (f.unit (weak_run r (start_weak h))),by simpa using n,?_⟩
  have all : ∀ {s : State D} {w t}, Trace @WeakReduce s w t → s.Weak → ∀ q ∈ w, q.2.Weak := by
    intro s w t k
    induction k with
    | nil => exact fun _ _ m => (List.not_mem_nil m).elim
    | cons a _ ih =>
      intro b
      have c := weak_move a b
      exact List.forall_mem_cons.mpr ⟨c,ih c⟩
  exact all k (start_weak h)

/-- Continuation from any reachable weak state. -/
theorem weak_continue (p : WeakRun s l t) (a : s.Weak) (o : Order t.todo r) :
    ∃ u Z, WeakRun t r u ∧ WeakRun s (l ++ r) u ∧ Final u Z ∧ Images Z ∧ WeakImage Z := by
  obtain ⟨u,Z,q,b,f,i⟩ := continue_run weak_lawful p o
  exact ⟨u,Z,q,b,f,i,i.weak.mpr (f.unit (weak_run b a))⟩

/-- The zero-edge tree, in the weak calculus. -/
theorem weak_zero (a : s.todo = ∅) :
    ∃ Z, WeakRun s [] s ∧ Final s Z ∧ (WeakImage Z ↔ s.Weak) := by
  obtain ⟨_,Z,r,f,i⟩ := zero_edges weak_lawful a
  refine ⟨Z,r,f,i.weak.trans ⟨fun h v => ?_,f.unit⟩⟩
  obtain ⟨_,_,e⟩ := f.2 v
  rw [e]
  exact h

end PWS.LKStar.Units.Structural.CutTree
