import ProofsWithoutSyntax.LKStarTreeRun

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree

open Image
open Compound (Certificate ForestReduce Images)
open Perm (ASeq Addr)

/-! # Replay with the identical intermediate states

A trace explicitly records every selected edge and the actual state
after its contraction. No quotienting or re-choice of intermediate
proofs is needed to switch between graph and forest calculations.
-/

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t : State D} {e : E} {l : List E} {C : Calculation}

theorem step_forest : Step s e t ↔ ForestStep s e t := by
  have h : AtCut (@Compound.Reduce) (D.port e false) (D.port e true) (D.A e)
        (s.side e false) (s.side e true) (t.side e false) ↔
      AtCut (@ForestReduce) (D.port e false) (D.port e true) (D.A e)
        (s.side e false) (s.side e true) (t.side e false) :=
    exists_congr fun _ => Compound.forest_compatibility (s.side e false).ok (s.side e true).ok
  exact ⟨fun k => ⟨k.pending,k.erase,h.mp k.result,k.off⟩,
    fun k => ⟨k.pending,k.erase,h.mpr k.result,k.off⟩⟩

/-- For a nonliteral the certificate contains all three actual labelled
forests, their layouts (including blanks), the calculation and exact cores. -/
theorem step_certificate (k : Step s e t) (a : ∀ i b, D.A e ≠ .lit i b) :
    Certificate (D.port e false) (D.port e true) (s.side e false).X
      (s.side e true).X (t.side e false).X := by
  obtain ⟨f,r⟩ := k.result
  exact (Compound.calculated_forest f a (s.side e false).target.inc
    (s.side e true).target.inc (t.side e false).target.inc).mp r

inductive Trace (C : Calculation) : State D → List (E × State D) → State D → Prop
  | nil (s : State D) : Trace C s [] s
  | cons {s t u : State D} {e : E} {l : List (E × State D)} :
      Move C s e t → Trace C t l u → Trace C s ((e,t) :: l) u

variable {log : List (E × State D)}

theorem trace_iff : Steps C s l t ↔ ∃ log, Trace C s log t ∧ log.map Prod.fst = l := by
  constructor
  · intro p
    induction p with
    | nil => exact ⟨[],.nil _,rfl⟩
    | cons h _ ih =>
      obtain ⟨w,q,rfl⟩ := ih
      exact ⟨_ :: w,.cons h q,rfl⟩
  · rintro ⟨w,q,rfl⟩
    induction q with
    | nil => exact .nil _
    | cons h _ ih => exact .cons h ih

theorem trace_forest : Trace (@Compound.Reduce) s log t ↔ Trace (@ForestReduce) s log t := by
  constructor
  · intro p
    induction p with
    | nil => exact .nil _
    | cons h _ ih => exact .cons (step_forest.mp h) ih
  · intro p
    induction p with
    | nil => exact .nil _
    | cons h _ ih => exact .cons (step_forest.mpr h) ih

theorem forest_compatibility : Run s l t ↔ ForestRun s l t := by
  refine trace_iff.trans (Iff.trans ?_ trace_iff.symm)
  exact exists_congr fun _ => and_congr_left fun _ => trace_forest

/-- One result collects the exact order, common trace, final boundary,
image data and length, starting with arbitrary local G6 representatives. -/
theorem normalization [Fintype E] (p : D.Input) (order : l.Perm (Finset.univ : Finset E).toList) :
    ∃ log : List (E × State D), ∃ t Z, log.map Prod.fst = l ∧
      Trace (@Compound.Reduce) (start p) log t ∧
      Trace (@ForestReduce) (start p) log t ∧ Final t Z ∧ Images Z ∧
      log.length = Fintype.card E := by
  obtain ⟨t,Z,r,f,i,n⟩ := cut_elimination p order
  obtain ⟨w,k,rfl⟩ := trace_iff.mp r
  exact ⟨w,t,Z,rfl,k,trace_forest.mp k,f,i,by simpa using n⟩

end PWS.LKStar.CutTree
