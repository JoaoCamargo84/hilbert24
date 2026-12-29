import ProofsWithoutSyntax.LKStarUnitEElementaryRuns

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

/-! # Bisimulation for arbitrary changes of Annals representatives

Coordinates chosen when opening a box are private to it. The opening
test is invariant even at a literal, so transport keeps that choice
and the entire subsequent internal calculation unchanged. -/

variable {i j : Addr} {A : Formula} {l r l' r' o : Node} {Γ Ω : ASeq}
  {b : Box} {B : Batch}

lemma Represents.map {X : Annals Γ} (h : Represents l X) (a : l.Iso r) :
    Represents r X := by
  obtain ⟨Y,⟨_,_,rfl⟩,e⟩ := h
  cases a with
  | mk i => exact ⟨_,Node.own _,iso_trans e i⟩

lemma PortsAt.map (h : PortsAt i j A l r Ω B) (a : l.Iso l') (c : r.Iso r') :
    PortsAt i j A l' r' Ω B := by
  cases h with
  | left f u v k => exact .left f (u.map a) (v.map c) k
  | right f u v k => exact .right f (u.map a) (v.map c) k

theorem Open.map (h : Open i j A l r Ω b) (a : l.Iso l') (c : r.Iso r') :
    Open i j A l' r' Ω b := by
  cases h with
  | literal k => exact .literal (k.map a c)
  | compound n f u v x p y q =>
    obtain ⟨k⟩ := a
    obtain ⟨m⟩ := c
    exact .compound n f u v (x.map k) p (y.map m) q

lemma Wired.map (h : Wired i j A l r Ω b) (a : l.Iso l') (c : r.Iso r') :
    Wired i j A l' r' Ω b := by
  cases h with
  | literal k => exact .literal (k.map a c)
  | compound n g h d z => exact .compound n g h d z
  | graph U => exact .graph U

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D}
  {X Y Z : Config D} {e : E} {w : Bool}

lemma same_refl (s : State D) : Same s s := ⟨rfl,fun _ => .refl _⟩

lemma same_trans (a : Same s t) (c : Same t u) : Same s u :=
  ⟨a.names.trans c.names,fun v => (a.iso v).trans (c.iso v)⟩

theorem Iso.refl (X : Config D) : Iso X X := by
  cases X with
  | stable s => exact .stable (same_refl s)
  | active s => exact .active (same_refl s)

theorem Iso.symm (h : Iso X Y) : Iso Y X := by
  cases h with
  | stable i => exact .stable i.symm
  | active i => exact .active i.symm

theorem Iso.trans (h : Iso X Y) (k : Iso Y Z) : Iso X Z := by
  cases h with
  | stable i => cases k with | stable j => exact .stable (same_trans i j)
  | active i => cases k with | active j => exact .active (same_trans i j)

theorem Iso.wf (h : Iso X Y) (i : WF X) : WF Y := by
  cases h with
  | stable => trivial
  | active a =>
    obtain ⟨p,q⟩ := i
    rw [a.names] at p q
    exact ⟨p,q.map (a.iso _) (a.iso _)⟩

lemma Replace.merged (h : Replace s e t) {v : V} (p : Touch D.d s.todo e v) :
    t.node v = t.side e false := by
  apply t.same
  rw [h.names]
  exact p.merged.symm

theorem Replace.map (h : Replace s e u) (a : Same s t) :
    ∃ v, Replace t e v ∧ Same u v ∧ u.side e false = v.side e false := by
  let n := u.side e false
  have g : n.Γ = D.merged t.todo e := h.target.trans (by rw [a.names])
  let v := t.install e n g
  have z : Replace t e v := ⟨rfl,fun _ p => ite_eq_right p⟩
  have r : v.side e false = n := t.installed e n g
  refine ⟨v,z,⟨by rw [h.names,z.names,a.names],?_⟩,r.symm⟩
  intro w
  by_cases p : Touch D.d s.todo e w
  · rw [h.merged p,z.merged (a.names ▸ p),r]
    exact Node.Iso.refl _
  · rw [h.off w p,z.off w (a.names ▸ p)]
    exact a.iso w

/-- One step from an isomorphic configuration, with the same box. -/
theorem step_transport (i : Iso X Z) (h : Move w X Y) : ∃ W, Move w Z W ∧ Iso Y W := by
  cases i with
  | stable a =>
    cases h with
    | start m k =>
      rw [a.names] at m k
      exact ⟨_,.start m (k.map (a.iso _) (a.iso _)),.active a⟩
  | @active s t e b a =>
    obtain ⟨S,n,p,q⟩ := s
    obtain ⟨T,n',p',q'⟩ := t
    have names := a.names
    change S = T at names
    subst T
    cases h with
    | work j => exact ⟨_,.work j,.active a⟩
    | read j => exact ⟨_,.read j,.active a⟩
    | drop o j => exact ⟨_,.drop o j,.active a⟩
    | finish o k j =>
      obtain ⟨v,w,c,g⟩ := k.map a
      rw [g] at j
      exact ⟨_,.finish o w j,.stable c⟩

theorem path_transport (i : Iso X Z) (h : Path w X Y) : ∃ W, Path w Z W ∧ Iso Y W := by
  induction h with
  | refl => exact ⟨_,.refl,i⟩
  | tail _ k ih =>
    obtain ⟨_,p,g⟩ := ih
    obtain ⟨_,m,v⟩ := step_transport g k
    exact ⟨_,.tail p m,v⟩

theorem phase_transport (a : Same s t) (h : Phase w s e u) :
    ∃ v, Phase w t e v ∧ Same u v := by
  obtain ⟨_,k,g,_⟩ := CutTree.lift_step (rule_lawful w) a (phase_iff.mp h)
  exact ⟨_,simulate k,g⟩

theorem outcomes_transport {l : List E} {Z : Annals D.Ω} (a : Same s t) :
    Attains w s l Z ↔ Attains w t l Z := by
  rw [attains_iff,attains_iff]
  exact ⟨a.transport (rule_lawful w),a.symm.transport (rule_lawful w)⟩

/-! # The visible interface and the checkpoints of the strategy -/

variable {f : E} {log : List (E × State D)}

/-- Treat the open box as one vertex at its external sockets. Its
immutable shell still has the two original vertices (see outer_tree). -/
def Config.exposed : Config D → Finset E
  | .stable s => s.todo
  | .active s e _ => s.todo.erase e

theorem visible_tree (X : Config D) :
    PWS.LKStar.CutTree.IsTree (PWS.LKStar.CutTree.residual D.d X.exposed) :=
  D.tree.residual_tree _

theorem Phase.ports (h : Phase w s e t) (m : f ∈ s.todo) (a : f ≠ e) (b : Bool) :
    f ∈ t.todo ∧ (t.side f b).Γ (D.port f b) = some (D.label f b) ∧
    ∃! q : PWS.LKStar.CutTree.Component D.d t.todo,
      (t.current q).Γ (D.port f b) = some (D.label f b) :=
  (phase_iff.mp h).ports m a b

theorem Phase.off (h : Phase w s e t) (v : V) (a : ¬ Touch D.d s.todo e v) :
    t.node v = s.node v := (phase_iff.mp h).off v a

theorem phase_result_iff (m : e ∈ s.todo) (Z : Annals (D.merged s.todo e)) :
    (∃ t, Phase w s e t ∧ (t.side e false).Has Z) ↔
      rule w (s.frame m) (s.side e false).X (s.side e true).X Z := by
  simp only [phase_iff]
  exact CutTree.step_iff (rule_lawful w) m Z

theorem stable_normal_iff :
    (∀ Y, ¬ Move w (embed s) Y) ↔ CutFree (embed s) := by
  refine ⟨fun h => ?_,fun a _ => irreducible a⟩
  change s.todo = ∅
  by_contra k
  obtain ⟨e,m⟩ := Finset.nonempty_iff_ne_empty.mpr k
  obtain ⟨_,_,_,g,_⟩ := any_edge w m
  exact h _ g

def LogIso (p q : List (E × State D)) : Prop :=
  List.Forall₂ (fun a b => a.1 = b.1 ∧ Same a.2 b.2) p q

theorem Stages.transport (p : Stages w s log u) (i : Same s t) :
    ∃ log' v, Stages w t log' v ∧ LogIso log log' ∧ Same u v := by
  induction p generalizing t with
  | nil => exact ⟨[],t,.nil _,.nil,i⟩
  | cons k _ ih =>
    obtain ⟨w,g,h⟩ := phase_transport i k
    obtain ⟨l,v,a,b,j⟩ := ih h
    exact ⟨_,v,.cons g a,.cons ⟨rfl,h⟩ b,j⟩

theorem simulate_iso_trace (p : CutTree.Trace (rule w) s log u) (i : Same s t) :
    ∃ log' v, Stages w t log' v ∧ LogIso log log' ∧ Same u v ∧
      Path w (embed t) (embed v) := by
  obtain ⟨l,v,k,h,a⟩ := (stages_iff.mpr p).transport i
  exact ⟨l,v,k,h,a,k.path⟩

end PWS.LKStar.Units.Structural.Elementary
