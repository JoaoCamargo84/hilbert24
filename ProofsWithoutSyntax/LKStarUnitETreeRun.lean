import ProofsWithoutSyntax.LKStarUnitETreeStep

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

/-! # Prescribed schedules, legal prefixes and exact termination -/

variable {V E : Type} [Fintype V] {D : Diagram V E}

inductive Steps (C : Calculation) : State D → List E → State D → Prop
  | nil (s) : Steps C s [] s
  | cons {s e t l u} : Move C s e t → Steps C t l u → Steps C s (e :: l) u

abbrev FullRun := Steps (D:=D) (@Reduce)
abbrev WeakRun := Steps (D:=D) (@WeakReduce)

/-- A permutation of the still pending names. -/
def Order (R : Finset E) (l : List E) : Prop := l.Perm R.toList

/-- Exact attainment, before taking isomorphism classes. -/
def Outcome (C : Calculation) (s : State D) (l : List E) (Z : Annals D.Ω) : Prop :=
  ∃ t, Steps C s l t ∧ Final t Z

def Terminal (C : Calculation) (s : State D) : Prop := ∀ e t, ¬ Move C s e t

variable {s t u : State D} {C : Calculation} {e : E} {l r : List E} {R : Finset E}

theorem order_iff : Order R l ↔ l.Nodup ∧ ∀ i, i ∈ l ↔ i ∈ R := by
  constructor
  · intro p
    exact ⟨p.nodup_iff.mpr R.nodup_toList,fun i => p.mem_iff.trans Finset.mem_toList⟩
  · rintro ⟨a,b⟩
    exact (List.perm_ext_iff_of_nodup a R.nodup_toList).mpr fun i =>
      (b i).trans Finset.mem_toList.symm

@[simp] theorem order_nil : Order R [] ↔ R = ∅ := by
  rw [order_iff,Finset.ext_iff]
  simp

theorem order_cons : Order R (e :: l) ↔ e ∈ R ∧ Order (R.erase e) l := by
  rw [order_iff,order_iff,List.nodup_cons]
  constructor
  · rintro ⟨⟨n,a⟩,b⟩
    refine ⟨(b e).mp (by simp),a,?_⟩
    intro i
    rw [Finset.mem_erase,← b,List.mem_cons]
    exact ⟨fun m => ⟨fun d => n (d ▸ m),.inr m⟩,fun ⟨k,m⟩ => m.resolve_left k⟩
  · rintro ⟨m,a,b⟩
    refine ⟨⟨fun k => Finset.notMem_erase _ _ ((b e).mp k),a⟩,?_⟩
    intro i
    rw [List.mem_cons,b,Finset.mem_erase]
    by_cases h : i = e
    · simp [h,m]
    simp [h]

theorem Steps.append (p : Steps C s l t) (q : Steps C t r u) : Steps C s (l ++ r) u := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Steps.count (p : Steps C s l t) : t.todo.card + l.length = s.todo.card := by
  induction p with
  | nil => simp
  | cons h _ ih => rw [List.length_cons,← Nat.add_assoc,ih,h.count]

theorem Steps.remaining (p : Steps C s l t) (i : E) :
    i ∈ t.todo ↔ i ∈ s.todo ∧ i ∉ l := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    rw [ih,h.names,List.mem_cons,not_or]
    exact ⟨fun ⟨⟨n,m⟩,a⟩ => ⟨m,n,a⟩,fun ⟨m,n,a⟩ => ⟨⟨n,m⟩,a⟩⟩

theorem Steps.order (p : Steps C s l t) (k : t.todo = ∅) : Order s.todo l := by
  induction p with
  | nil => exact order_nil.mpr k
  | cons h _ ih => exact order_cons.mpr ⟨h.pending,h.erase ▸ ih k⟩

theorem Steps.finished (p : Steps C s l t) (a : Order s.todo l) : t.todo = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i m
  obtain ⟨k,n⟩ := (p.remaining i).mp m
  exact n (((order_iff.mp a).2 i).mpr k)

theorem terminal_iff (K : Lawful C) : Terminal C s ↔ s.todo = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e m
    obtain ⟨t,k⟩ := contract K m
    exact h e t k
  · intro h e t k
    exact Finset.notMem_empty e (h ▸ k.pending)

/-- Well-founded in the direction of reduction, counting one completed
calculation per edge, irrespective of its internal work. -/
theorem termination (C : Calculation) (D : Diagram V E) :
    WellFounded (fun t s : State D => ∃ e, Move C s e t) := by
  apply Subrelation.wf (h₂ := (measure (fun s : State D => s.todo.card)).wf)
  rintro t s ⟨e,h⟩
  exact Nat.lt_of_succ_le h.count.le

theorem maximal (K : Lawful C) (p : Steps C s l t) (h : Terminal C t) :
    l.length = s.todo.card ∧ Order s.todo l ∧ ∃ Z, Final t Z ∧ Images Z := by
  have k := (terminal_iff K).mp h
  obtain ⟨Z,f⟩ := State.final k
  exact ⟨by simpa [k] using p.count,p.order k,Z,f,f.images⟩

/-- Includes the empty order on a one-node tree. -/
theorem normalize (K : Lawful C) (a : Order s.todo l) :
    ∃ t Z, Steps C s l t ∧ Final t Z ∧ Images Z := by
  induction l generalizing s with
  | nil =>
    obtain ⟨Z,f⟩ := State.final (order_nil.mp a)
    exact ⟨s,Z,.nil _,f,f.images⟩
  | cons e l ih =>
    obtain ⟨m,b⟩ := order_cons.mp a
    obtain ⟨t,k⟩ := contract K m
    obtain ⟨u,Z,p,f,i⟩ := ih (s:=t) (k.erase.symm ▸ b)
    exact ⟨u,Z,.cons k p,f,i⟩

/-- Continue this very prefix, with all of its earlier choices fixed. -/
theorem continue_run (K : Lawful C) (p : Steps C s l t) (a : Order t.todo r) :
    ∃ u Z, Steps C t r u ∧ Steps C s (l ++ r) u ∧ Final u Z ∧ Images Z := by
  obtain ⟨u,Z,q,f,i⟩ := normalize K a
  exact ⟨u,Z,q,p.append q,f,i⟩

theorem outcome_iff_order (K : Lawful C) : (∃ Z, Outcome C s l Z) ↔ Order s.todo l := by
  constructor
  · rintro ⟨Z,t,p,f⟩
    exact p.order f.1
  · intro a
    obtain ⟨t,Z,p,f,_⟩ := normalize K a
    exact ⟨Z,t,p,f⟩

theorem Outcome.images {Z : Annals D.Ω} (p : Outcome C s l Z) : Images Z :=
  let ⟨_,_,f⟩ := p
  f.images

theorem cut_elimination [Fintype E] (K : Lawful C) (p : D.Input) (a : l.Perm (Finset.univ : Finset E).toList) :
    ∃ t Z, Steps C (start p) l t ∧ Final t Z ∧ Images Z ∧ l.length = Fintype.card E := by
  obtain ⟨t,Z,q,f,i⟩ := normalize K (s:=start p) a
  exact ⟨t,Z,q,f,i,by simpa [f.1,start] using q.count⟩

theorem zero_edges (K : Lawful C) (a : s.todo = ∅) :
    Terminal C s ∧ ∃ Z, Steps C s [] s ∧ Final s Z ∧ Images Z := by
  obtain ⟨Z,k⟩ := State.final a
  exact ⟨(terminal_iff K).mpr a,Z,.nil _,k,k.images⟩

end PWS.LKStar.Units.Structural.CutTree
