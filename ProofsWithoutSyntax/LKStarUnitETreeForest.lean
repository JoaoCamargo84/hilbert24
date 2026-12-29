import ProofsWithoutSyntax.LKStarUnitETreeRun
import ProofsWithoutSyntax.LKStarUnitECompoundCollapse

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers row target joins pairs singles
  joinOK_of_iso)
open PWS.LKStar.Units.Structural.Compound (Target Frame Calculation Lawful Reduce ForestReduce
  WeakReduce WeakForest Images)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.CutTree (tag tag_eq Walk IsTree Linked Component links block block_eq
  blocks_finite residual Touch merge_iff merged_iff linked_initial linked_erase component_count)
open PWS.LKStar.Units.Structural.Compound (Certificate)
open PWS.LKStar.Units.Structural.Wide (rank)

/-! # Replay with the identical intermediate states

A trace explicitly records every selected edge and the actual state
after its contraction. No quotienting or re-choice of intermediate
proofs is needed to switch between graph and forest calculations.
-/

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t : State D} {e : E} {l : List E} {C : Calculation}

/-- Two calculations relate the same proofs on lawful sequents, whenever the
premises pass the join test. Nothing is claimed for other premises. -/
def Agrees (C F : Calculation) : Prop :=
  ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (f : Frame Γ Δ Ω i j A)
    {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}, Target Γ → Target Δ → Perm.Incomp Ω →
    JoinOK X → JoinOK Y → (C f X Y Z ↔ F f X Y Z)

theorem full_agrees : Agrees @Reduce @ForestReduce := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ a b
  exact Compound.forest_compatibility a b

theorem weak_agrees : Agrees @WeakReduce @WeakForest := by
  intro _ _ _ _ _ _ f _ _ _ a b c hx hy
  exact Compound.weak_forest f a b c hx hy

variable {F : Calculation}

lemma Agrees.symm (h : Agrees C F) : Agrees F C := by
  intro _ _ _ _ _ _ f _ _ _ a b c hx hy
  exact (h f a b c hx hy).symm

theorem step_forest (h : Agrees C F) : Move C s e t ↔ Move F s e t := by
  have h : AtCut C (D.port e false) (D.port e true) (D.A e)
        (s.side e false) (s.side e true) (t.side e false) ↔
      AtCut F (D.port e false) (D.port e true) (D.A e)
        (s.side e false) (s.side e true) (t.side e false) :=
    exists_congr fun f => h f (s.side e false).target (s.side e true).target
      (t.side e false).target.inc (s.side e false).ok (s.side e true).ok
  exact ⟨fun k => ⟨k.pending,k.erase,h.mp k.result,k.off⟩,
    fun k => ⟨k.pending,k.erase,h.mpr k.result,k.off⟩⟩

/-- For a compound the certificate contains all three actual labelled
forests, their layouts (including blanks), the calculation and exact cores. -/
theorem step_certificate (k : FullStep s e t) (a : 1 < rank (D.A e)) :
    Certificate (D.port e false) (D.port e true) (s.side e false).X
      (s.side e true).X (t.side e false).X := by
  obtain ⟨f,r⟩ := k.result
  exact (Compound.calculated_forest f a (s.side e false).target.inc
    (s.side e true).target.inc (t.side e false).target.inc).mp r

/-- A weak step ends in the collapse of a full output, which has its own
certificate. -/
theorem weak_certificate (k : WeakStep s e t) (a : 1 < rank (D.A e)) :
    ∃ U, Certificate (D.port e false) (D.port e true) (s.side e false).X
      (s.side e true).X U ∧ Units.Image.Collapse U (t.side e false).X := by
  obtain ⟨f,U,r,c⟩ := k.result
  exact ⟨U,(Compound.calculated_forest f a (s.side e false).target.inc
    (s.side e true).target.inc (t.side e false).target.inc).mp r,c⟩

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

theorem trace_forest (h : Agrees C F) : Trace C s log t ↔ Trace F s log t := by
  constructor
  · intro p
    induction p with
    | nil => exact .nil _
    | cons k _ ih => exact .cons ((step_forest h).mp k) ih
  · intro p
    induction p with
    | nil => exact .nil _
    | cons k _ ih => exact .cons ((step_forest h).mpr k) ih

theorem forest_compatibility (h : Agrees C F) : Steps C s l t ↔ Steps F s l t := by
  refine trace_iff.trans (Iff.trans ?_ trace_iff.symm)
  exact exists_congr fun _ => and_congr_left fun _ => trace_forest h

/-- One result collects the exact order, common trace, final boundary,
image data and length, starting with arbitrary local representatives. -/
theorem normalization [Fintype E] (K : Lawful C) (h : Agrees C F) (p : D.Input) (order : l.Perm (Finset.univ : Finset E).toList) :
    ∃ log : List (E × State D), ∃ t Z, log.map Prod.fst = l ∧
      Trace C (start p) log t ∧ Trace F (start p) log t ∧ Final t Z ∧ Images Z ∧
      log.length = Fintype.card E := by
  obtain ⟨t,Z,r,f,i,n⟩ := cut_elimination K p order
  obtain ⟨w,k,rfl⟩ := trace_iff.mp r
  exact ⟨w,t,Z,rfl,k,(trace_forest h).mp k,f,i,by simpa using n⟩

end PWS.LKStar.Units.Structural.CutTree
