import ProofsWithoutSyntax.LKStarElementaryLimits

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)


/-! # The live-mark invariant on every successful path

A finite, structural check looks only at the marks on the present
send links. It rejects the divergent split in linked_limits.
The proofs below show that this loses no completed phase. -/

def Panel.proper : Panel → Prop
  | .send _ A _ _ w => Proper A w
  | .one _ a => a.proper
  | .two _ a b => a.proper ∧ b.proper
  | _ => True

def Box.proper : Box → Prop
  | .copies .. => True
  | .chart _ _ a => a.proper

theorem Reads.proper {a : Panel} {p k : Rows} (r : Reads a p k) : a.proper := by
  induction a generalizing p k with
  | send n A z f w => exact return_proper (R:=run forest n) (z:=z) (f:=f) (p:=p) (k:=k) r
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
  | copies => trivial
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

lemma finish_done (h : Move (.active s e c) (embed t)) : Done c := by
  cases h with
  | finish _ g =>
    cases g with
    | literal => exact rfl
    | compound => exact ⟨_,_,rfl⟩

theorem active_proper (h : Path (.active s e b) (embed t)) : b.proper := by
  obtain ⟨_,_,_,p,g,_⟩ := returns h
  exact proper_before_done p (finish_done g)

theorem proper_phase_iff :
    (∃ b c, Move (embed s) (.active s e b) ∧ Relation.ReflTransGen ProperInside b c ∧
      Move (.active s e c) (embed t)) ↔ CutTree.Step s e t := by
  rw [← phase_iff]
  constructor
  · rintro ⟨b,c,g,p,h⟩
    exact ⟨b,c,g,(proper_inside_iff (finish_done h)).mp p,h⟩
  · rintro ⟨b,c,g,p,h⟩
    exact ⟨b,c,g,(proper_inside_iff (finish_done h)).mpr p,h⟩

end PWS.LKStar.Elementary
