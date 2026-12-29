import ProofsWithoutSyntax.LKStarUnitEElementaryLocal
import ProofsWithoutSyntax.LKStarUnitEElementaryPreserve
import ProofsWithoutSyntax.LKStarUnitETreeWeak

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
open Relation (ReflTransGen TransGen)

/-! # Phases of both calculi and the steps of cut trees -/

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D} {e f : E} {w : Bool}
  {b c : Box} {X Y : Config D}

theorem Replace.target (h : Replace s e t) : (t.side e false).Γ = D.merged s.todo e := by
  rw [CutTree.State.side,t.owns,h.names]
  rfl

abbrev Prunes (w : Bool) {Ω : ASeq} : Annals Ω → Annals Ω → Prop :=
  ReflTransGen (fun U Z => w = true ∧ Drop U Z)

/-- What a box can still do before a given graph is installed. -/
inductive Leads (w : Bool) {Ω : ASeq} (Z : Annals Ω) : Box → Prop
  | graph {U : Annals Ω} : Prunes w U Z → Leads w Z (.graph U)
  | box {b c : Box} {U : Annals Ω} : ReflTransGen Inside b c → Readout c U → Prunes w U Z →
      Leads w Z b

lemma graph_stuck {Ω : ASeq} {U : Annals Ω} (h : ReflTransGen Inside (.graph U) c) :
    c = .graph U := by
  induction h with
  | refl => rfl
  | tail _ k ih => subst ih; cases k

lemma not_read {Ω Ω' : ASeq} {U : Annals Ω} {Z : Annals Ω'} : ¬ Readout (.graph U) Z :=
  fun h => by cases h

theorem work_leads {Z : Annals (D.merged s.todo e)} (h : ReflTransGen (Work w s e) b (.graph Z)) :
    Leads w Z b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .graph .refl
  | head k _ ih =>
    cases k with
    | work i =>
      cases ih with
      | graph => cases i
      | box j r d => exact .box (j.head i) r d
    | read r =>
      cases ih with
      | graph d => exact .box .refl r d
      | box j r' _ =>
        rw [graph_stuck j] at r'
        exact (not_read r').elim
    | drop a d =>
      cases ih with
      | graph g => exact .graph (g.head ⟨a,d⟩)
      | box j r' _ =>
        rw [graph_stuck j] at r'
        exact (not_read r').elim

lemma inside_work (h : ReflTransGen Inside b c) : ReflTransGen (Work w s e) b c :=
  forward id (fun k => Move.work k) h

lemma prunes_work {U Z : Annals (D.merged s.todo e)} (h : Prunes w U Z) :
    ReflTransGen (Work w s e) (.graph U) (.graph Z) :=
  forward (fun U : Annals (D.merged s.todo e) => Box.graph U) (fun k => Move.drop k.1 k.2) h

theorem phase_local : Phase w s e t ↔ e ∈ s.todo ∧ Replace s e t ∧
    ∃ Z : Annals (D.merged s.todo e), (t.side e false).Has Z ∧
      Local w (D.port e false) (D.port e true) (D.A e)
        (s.side e false) (s.side e true) (D.merged s.todo e) Z := by
  constructor
  · rintro ⟨b,c,g,p,k⟩
    cases g with
    | start m h =>
      cases k with
      | finish n u a =>
        refine ⟨m,u,_,a,?_⟩
        have q := work_leads p
        cases q with
        | graph => cases h
        | box i r d => exact ⟨_,⟨_,_,h,i,r⟩,d,n⟩
  · rintro ⟨m,u,Z,a,U,⟨b,c,h,i,r⟩,d,n⟩
    refine ⟨b,.graph Z,.start m h,?_,.finish n u a⟩
    exact ((inside_work i).tail (.read r)).trans (prunes_work d)

/-- Every completed phase is a step of the cut tree and conversely. -/
theorem phase_iff : Phase w s e t ↔ CutTree.Move (rule w) s e t := by
  rw [phase_local]
  constructor
  · rintro ⟨m,u,Z,a,h⟩
    exact ⟨m,u.names,(CutTree.atCut_has (C:=rule w) (s.frame m) a).mpr
      ((local_iff (s.frame m)).mp h),u.off⟩
  · intro h
    have u : Replace s e t := ⟨h.erase,h.off⟩
    obtain ⟨Z,a⟩ := Node.has_of_eq u.target
    exact ⟨h.pending,u,Z,a,(local_iff (s.frame h.pending)).mpr
      ((CutTree.atCut_has (C:=rule w) (s.frame h.pending) a).mp h.result)⟩

theorem simulate (h : CutTree.Move (rule w) s e t) : Phase w s e t := phase_iff.mpr h

theorem Phase.plus (h : Phase w s e t) : Plus w (embed s) (embed t) := by
  obtain ⟨b,c,k,p,z⟩ := h
  have g : Path w (.active s e b) (.active s e c) :=
    forward (Config.active s e) (fun u => u) p
  exact TransGen.head' k (g.tail z)

/-- A completed calculation expands into a nonempty elementary phase. -/
theorem simulate_plus (h : CutTree.Move (rule w) s e t) : Plus w (embed s) (embed t) :=
  (simulate h).plus

theorem any_edge (w : Bool) (m : e ∈ s.todo) : ∃ t, Phase w s e t := by
  obtain ⟨t,h⟩ := CutTree.contract (rule_lawful w) m
  exact ⟨t,simulate h⟩

/-! ## The interface of an open box -/

variable {i j : Addr} {A : Formula} {l r : Node} {Ω : ASeq}

theorem Open.wired (h : Open i j A l r Ω b) : Wired i j A l r Ω b := by
  cases h with
  | literal a => exact .literal a
  | compound n f e d u _ v _ =>
    obtain ⟨a,p⟩ := f.tail e u.1
    obtain ⟨g,q⟩ := f.swap.tail d v.1
    exact .compound n (f.enumerates e d) p q (.cut (by rw [a,g]))

theorem Wired.inside (h : Wired i j A l r Ω b) (a : Inside b c) :
    Wired i j A l r Ω c := by
  cases a with
  | copy => cases h with | literal a => exact .literal a
  | tick k => cases h with | compound n e i j t => exact .compound n e i j (k.typed t)

theorem Move.preserve (p : Move w X Y) (h : WF X) : WF Y := by
  cases p with
  | start m a => exact ⟨m,a.wired⟩
  | work k => exact ⟨h.1,h.2.inside k⟩
  | read => exact ⟨h.1,.graph _⟩
  | drop => exact ⟨h.1,.graph _⟩
  | finish => trivial

theorem path_preserve (p : Path w X Y) (h : WF X) : WF Y := by
  induction p with
  | refl => exact h
  | tail _ g k => exact g.preserve k

theorem irreducible (h : CutFree X) : ¬ Move w X Y := by
  intro k
  cases k with
  | start m _ => exact Finset.notMem_empty _ (h ▸ m)
  | work | read | drop | finish => exact h

theorem active_interface (h : WF (.active s e b)) :
    e ∈ s.todo ∧ Wired (D.port e false) (D.port e true) (D.A e)
      (s.side e false) (s.side e true) (D.merged s.todo e) b := h

/-- Every other pending port keeps one owner and its formula while a box
is open. -/
theorem reserved_port (h : WF (.active s e b)) (m : f ∈ s.todo) (ne : f ≠ e) (a : Bool) :
    e ∈ s.todo ∧ f ∈ s.todo.erase e ∧
    ∃! q : PWS.LKStar.CutTree.Component D.d (s.todo.erase e),
      D.scope (s.todo.erase e) q.out (D.port f a) = some (D.label f a) := by
  have k : f ∈ s.todo.erase e := Finset.mem_erase.mpr ⟨ne,m⟩
  have g := CutTree.Diagram.port_at (D:=D) k a
  let u := D.d f a
  let q := PWS.LKStar.CutTree.block D.d (s.todo.erase e) u
  refine ⟨h.1,k,q,?_,?_⟩
  · change D.scope (s.todo.erase e) q.out _ = _
    have a : PWS.LKStar.CutTree.Linked D.d (s.todo.erase e) q.out u :=
      PWS.LKStar.CutTree.block_eq.mp (Quotient.out_eq q)
    rw [CutTree.Diagram.scope_congr a]
    exact g
  · intro q v
    rw [← Quotient.out_eq q]
    exact PWS.LKStar.CutTree.block_eq.mpr (CutTree.Diagram.scope_disjoint
      (Option.ne_none_iff_exists'.mpr ⟨_,v⟩) (Option.ne_none_iff_exists'.mpr ⟨_,g⟩))

theorem outer_tree (X : Config D) :
    PWS.LKStar.CutTree.IsTree (PWS.LKStar.CutTree.residual D.d X.shell.todo) := X.shell.tree

theorem external (X : Config D) {z : Addr} {B : Formula} (w : D.Ω z = some B) :
    ∃! q : PWS.LKStar.CutTree.Component D.d X.shell.todo, (X.shell.current q).Γ z = some B :=
  X.shell.external_owner w

end PWS.LKStar.Units.Structural.Elementary
