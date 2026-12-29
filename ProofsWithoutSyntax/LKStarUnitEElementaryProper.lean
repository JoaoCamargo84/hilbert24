import ProofsWithoutSyntax.LKStarUnitEElementaryLimits

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.CutTree (Node State Diagram Same)
open PWS.LKStar.CutTree (Touch)
open PWS.LKStar.Units.Image (Site Annals Drop Drops Plain JoinOK UnitOK Collapse)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

/-! # The live-mark invariant on every successful path

A finite, structural check looks only at the marks on the present
send links. It rejects the divergent split in linked_limits.
The proofs below show that this loses no completed phase. -/

def Panel.proper : Panel → Prop
  | .send _ A _ _ w => Productive A w
  | .one _ a => a.proper
  | .two _ a b => a.proper ∧ b.proper
  | _ => True

def Box.proper : Box → Prop
  | .copies .. => True
  | .chart _ _ a => a.proper
  | .graph _ => True

theorem Reads.proper {a : Panel} {p k : Rows} (r : Reads a p k) : a.proper := by
  induction a generalizing p k with
  | send n A z f w =>
    exact ⟨return_proper (R:=run forest n) (z:=z) (f:=f) (p:=p) (k:=k) r,
      return_unmarked (R:=run forest n) (z:=z) (f:=f) (p:=p) (k:=k) r⟩
  | one _ _ i =>
    obtain ⟨_,_,h,_⟩ := r
    exact i h
  | two _ _ _ i j =>
    obtain ⟨_,_,_,_,g,h,_⟩ := r
    exact ⟨i g,j h⟩
  | _ => trivial

variable {b c : Box}

theorem proper_before_done (p : Relation.ReflTransGen Inside b c) (d : Done c) : b.proper := by
  cases b with
  | copies | graph => trivial
  | chart =>
    obtain ⟨_,rfl,h⟩ := from_chart p
    obtain ⟨l,m,rfl⟩ := d
    exact (steps_back h (p:=l) (k:=m) ⟨rfl,rfl⟩).proper

def ProperInside (b c : Box) := Inside b c ∧ b.proper ∧ c.proper

theorem proper_inside_iff (d : Done c) :
    Relation.ReflTransGen ProperInside b c ↔ Relation.ReflTransGen Inside b c := by
  constructor
  · exact fun p => forward id (fun h => h.1) p
  intro p
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head k p ih =>
    exact ih.head ⟨k,proper_before_done (p.head k) d,proper_before_done p d⟩

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t : State D} {e : E}

lemma proper_before_read {b c : Box} {Ω : ASeq} {U : Annals Ω}
    (p : Relation.ReflTransGen Inside b c) (r : Readout c U) : b.proper := by
  refine proper_before_done p ?_
  cases r with
  | literal => exact rfl
  | compound => exact ⟨_,_,rfl⟩

lemma readout_done {Ω : ASeq} {U : Annals Ω} (r : Readout c U) : Done c := by
  cases r with
  | literal => exact rfl
  | compound => exact ⟨_,_,rfl⟩

/-- Every box on a path to a stable state satisfies the test, also after
the readout and between the twin steps of the weak calculus. -/
theorem active_proper {w : Bool} (h : Path w (.active s e b) (embed t)) : b.proper := by
  obtain ⟨_,_,_,p,g,_⟩ := returns h
  cases g with
  | finish _ _ _ =>
    cases work_leads p with
    | graph => trivial
    | box i r _ => exact proper_before_read i r

/-- Restricting the inner steps to productive boxes loses no phase. -/
theorem proper_phase_iff {w : Bool} :
    (∃ b c, ∃ U Z : Annals (D.merged s.todo e), Move w (embed s) (.active s e b) ∧
      Relation.ReflTransGen ProperInside b c ∧ Readout c U ∧ Prunes w U Z ∧
      Move w (.active s e (.graph Z)) (embed t)) ↔ CutTree.Move (rule w) s e t := by
  rw [← phase_iff]
  constructor
  · rintro ⟨b,c,U,Z,g,p,r,d,h⟩
    exact ⟨b,.graph Z,g,((inside_work ((proper_inside_iff (readout_done r)).mp p)).tail
      (.read r)).trans (prunes_work d),h⟩
  · rintro ⟨b,c,g,p,h⟩
    cases h with
    | finish n u a =>
      cases work_leads p with
      | graph => cases g with | start _ o => cases o
      | box i r d =>
        exact ⟨b,_,_,_,g,(proper_inside_iff (readout_done r)).mpr i,r,d,.finish n u a⟩

end PWS.LKStar.Units.Structural.Elementary
