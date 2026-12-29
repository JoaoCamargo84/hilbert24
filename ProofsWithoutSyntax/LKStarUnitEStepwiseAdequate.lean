import ProofsWithoutSyntax.LKStarUnitEStepwiseBack

/-! # Runs of the strategy and the phases of G8e

G8e defines a phase by a large relation. The named moves have exactly
the same completed phases. The check on literal packets removes none
of them. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen PWS.LKStar.Units.Structural.Gentzen.Graft
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Elementary (Panel Steps)

variable {E : Type} {A B : Formula} {L M D : Seq} {p q r Q a b : Code} {U V : Mask} {c c' : Ctl}
  {P : Panel} {α : Marks} {u : List Label} {Γ Δ Ω : ASeq} {i j : Addr} {xs ys : List Addr}
  {l m : Rows} {x y : Slot}

/-! ## The check on literal packets loses no completed run -/

/-- A state related to a proper panel passes the check. -/
theorem Match.vital (h : Match c P U V) (ok : P.proper) : Vital c := by
  induction h with
  | done | cut => trivial
  | @send _ _ _ _ w _ _ _ α _ _ hp e hc =>
    subst e
    obtain ⟨q,k,t⟩ := hp.witness
    have g : ctx (input α) = source (pattern α) := Stepwise.ctx_whole (α:=α)
    have t := t.light
    rw [g] at k t
    exact ⟨q,bits (input α),k,t,(marks_bits (α:=α)).mpr fun x m e =>
      (ok.1 x.1 (by rw [← e]; exact m)).2⟩
  | ex _ _ _ _ _ i | wk _ _ i | par _ _ i | ctr _ _ i | turn _ _ _ i => exact i ok
  | wait _ _ _ _ _ _ _ _ _ i | «seal» _ _ _ _ _ i => exact i ok
  | mix _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ i j => exact ⟨i ok.1,j ok.2⟩
  | fire _ _ _ _ _ _ _ _ _ _ _ i j => exact ⟨i ok.1,j ok.2⟩

theorem fair_of_return (h : Match c P U V) (g : Run Go u c (.done r)) :
    Run Fair u c (.done r) := by
  generalize e : Ctl.done r = d at g
  induction g generalizing P with
  | nil => exact .nil _
  | cons k g i =>
    obtain ⟨_,_,_,h⟩ := forward k h
    exact .cons ⟨k,h.vital ((ends_iff h).mp ⟨_,_,e ▸ g⟩)⟩ (i h e)

/-- The admissible moves have the same completed runs. -/
theorem fair_iff (h : Match c P U V) : Run Fair u c (.done r) ↔ Run Go u c (.done r) :=
  ⟨Run.unfair,fair_of_return h⟩

/-! ## The large relation of G8e -/

/-- The rows of two operands. -/
lemma operands (ha : Free a (A::L)) (hb : Free b (A.dual::M)) :
    ∃ x l y m, Rep a (x::l) ∧ Rep b (y::m) ∧ x.ty = A ∧ ctx l = L ∧ y.ty = A.dual ∧
      ctx m = M := by
  obtain ⟨_,e,ra⟩ := free_row ha
  obtain ⟨_,f,rb⟩ := free_row hb
  obtain ⟨x,l,rfl,ex,el⟩ := ctx_head e
  obtain ⟨y,m,rfl,ey,em⟩ := ctx_head f
  exact ⟨x,l,y,m,ra,rb,ex,el,ey,em⟩

/-- The state at the start of a phase is related to a panel. This holds
for any two proofs and uses nothing about their cut. -/
theorem match_start (ha : Free a (A::L)) (hb : Free b (A.dual::M)) :
    ∃ x l y m, Rep a (x::l) ∧ Rep b (y::m) ∧ y.ty = x.ty.dual ∧ x.ty = A ∧
      Match (.cut A L M a b) (.cut (rank x.ty) x l y m) (look l) (look m) := by
  obtain ⟨x,l,y,m,ra,rb,rfl,rfl,ey,rfl⟩ := operands ha hb
  exact ⟨x,l,y,m,ra,rb,ey,rfl,Match.entry ra rb ey⟩

/-- A completed run of named moves is a phase of G8e. -/
theorem solve_of_run (ha : Free a (A::L)) (hb : Free b (A.dual::M))
    (g : Run Go u (.cut A L M a b) (.done r)) : ∃ a' b' r', Clean a' (A::L) ∧
      Clean b' (A.dual::M) ∧ Convert (A::L) a a' ∧ Convert (A.dual::M) b b' ∧
      Solve A L M a' b' r' ∧ Convert (L ++ M) r' r := by
  obtain ⟨x,l,y,m,ra,rb,ex,rfl,ey,rfl⟩ := operands ha hb
  subst ex
  obtain ⟨v,p,k,t,_,rr⟩ := complete_left g (Match.entry ra rb ey)
  have t := Elementary.steps_iff.mp t.steps
  obtain ⟨a',ka,pa⟩ := ra.witness
  obtain ⟨b',kb,pb⟩ := rb.witness
  rw [graph_forest] at t
  obtain ⟨r',s,rr'⟩ := lifts ey (pa.rep ra.sound) (pb.rep rb.sound) t
  have k := rr'.equate rr
  obtain ⟨e,e',_⟩ := calculate_safe t ey ra.sound rb.sound
  rw [ctx_app,e,e'] at k
  rw [ctx_cons,ey] at kb
  exact ⟨a',b',r',pa.clean,by rw [← ey]; exact pb.clean,ka,kb,s,k⟩

/-- Every phase of G8e has a run of named moves on the same codes. -/
theorem run_of_solve (ha : Free a (A::L)) (hb : Free b (A.dual::M)) (s : Solve A L M a b r) :
    ∃ u r', Run Fair u (.cut A L M a b) (.done r') ∧ Convert (L ++ M) r' r := by
  obtain ⟨x,l,y,m,ra,rb,ex,rfl,ey,rfl⟩ := operands ha hb
  subst ex
  obtain ⟨p,k,t,rr⟩ := projects ey ra rb s
  obtain ⟨e,e',_⟩ := calculate_safe t ey ra.sound rb.sound
  rw [← graph_forest] at t
  obtain ⟨_,g⟩ := run_of_steps (Elementary.calculate_steps t)
  have h := Match.entry ra rb ey
  obtain ⟨u,r',g,_,rr'⟩ := complete_right g h
  have k := rr'.equate rr
  rw [ctx_app,e,e'] at k
  exact ⟨u,r',fair_of_return h g,k⟩

end PWS.LKStar.Units.Structural.Stepwise
