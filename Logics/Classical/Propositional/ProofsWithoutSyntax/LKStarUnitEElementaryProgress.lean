import ProofsWithoutSyntax.LKStarUnitEElementaryClose
import ProofsWithoutSyntax.LKStarUnitEElementaryResume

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

/-! # Finite maximal paths

This is weak progress. A send can always suspend a further routing
link. No fairness or termination is implicit in the progress proof. -/

theorem panel_progress {a : Panel} {L D : Seq} (t : Typed a L D) (r : Ranked a) :
    (∃ l d, a = .val l d) ∨ ∃ b, Tick a b := by
  induction t with
  | val => exact .inl ⟨_,_,rfl⟩
  | cut h =>
    obtain ⟨_,p⟩ := resume_cut h r
    exact .inr ⟨_,.root p⟩
  | send => exact .inr ⟨_,.root (.route (List.Perm.refl _))⟩
  | @zip p _ _ h =>
    obtain ⟨_,k⟩ := resume_zip (p:=p) h
    exact .inr ⟨_,.root k⟩
  | @joint x l y m =>
    obtain ⟨_,k⟩ := resume_joint x y l m
    exact .inr ⟨_,.root k⟩
  | @loss x l K _ =>
    obtain ⟨_,k⟩ := resume_loss x l K
    exact .inr ⟨_,.root k⟩
  | one h e ih =>
    right
    rcases ih r.2 with ⟨_,_,rfl⟩|⟨_,k⟩
    · cases h
      obtain ⟨_,k⟩ := resume_unary e r.1
      exact ⟨_,.root k⟩
    · exact ⟨_,.one k⟩
  | two h k e i j =>
    right
    rcases i r.2.1 with ⟨_,_,rfl⟩|⟨_,v⟩
    · rcases j r.2.2 with ⟨_,_,rfl⟩|⟨_,v⟩
      · cases h
        cases k
        obtain ⟨_,v⟩ := resume_binary e
        exact ⟨_,.root v⟩
      · exact ⟨_,.right v⟩
    · exact ⟨_,.left v⟩

def Box.ranked : Box → Prop
  | .copies .. => True
  | .chart _ _ a => Ranked a
  | .graph _ => True

variable {i j : Addr} {A : Formula} {l r : Node} {Γ Ω : ASeq} {b c : Box} {w : Bool}

theorem Open.ranked (h : Open i j A l r Ω b) : b.ranked := by
  cases h with
  | literal => trivial
  | compound => exact le_rfl

theorem Inside.ranked (k : Inside b c) (t : Wired i j A l r Ω b) (p : b.ranked) : c.ranked := by
  cases k with
  | copy => trivial
  | tick h => cases t with | compound _ _ _ _ a => exact h.ranked a p

lemma Open.not_graph {U : Annals Γ} (o : Open i j A l r Ω b)
    (h : ReflTransGen Inside b (.graph U)) : False := by
  cases o with
  | literal => obtain ⟨_,k⟩ := from_copies h; cases k
  | compound => obtain ⟨_,k,_⟩ := from_chart h; cases k

theorem inside_progress (o : Open i j A l r Ω b) (h : ReflTransGen Inside b c) :
    Done c ∨ ∃ d, Inside c d := by
  have g : Wired i j A l r Ω c ∧ c.ranked := by
    induction h with
    | refl => exact ⟨o.wired,o.ranked⟩
    | tail _ k ih => exact ⟨ih.1.inside k,k.ranked ih.1 ih.2⟩
  obtain ⟨t,p⟩ := g
  cases t with
  | @literal b u _ =>
    rcases u.eq_empty_or_nonempty with e|⟨_,g⟩
    · exact .inl e
    · exact .inr ⟨_,.copy g⟩
  | compound _ _ _ _ t =>
    rcases panel_progress t p with v|⟨_,k⟩
    · exact .inl v
    · exact .inr ⟨_,.tick k⟩
  | graph => exact (o.not_graph h).elim

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t : State D} {e : E} {X : Config D}

lemma Prunes.join {U Z : Annals Ω} (h : Prunes w U Z) (j : JoinOK U) : JoinOK Z := by
  induction h with
  | refl => exact j
  | tail _ k ih => exact (Units.Image.Drops.thin (.single k.2)).join ih

/-- How an open box was reached. -/
def Started (w : Bool) : Config D → Prop
  | .stable _ => True
  | .active s e c => ∃ b, Move w (embed s) (.active s e b) ∧
      (ReflTransGen Inside b c ∨ ∃ d, ∃ U V : Annals (D.merged s.todo e),
        c = .graph V ∧ ReflTransGen Inside b d ∧ Readout d U ∧ Prunes w U V)

lemma started (p : Path w (embed s) X) : Started w X := by
  induction p with
  | refl => trivial
  | tail _ k ih =>
    cases k with
    | start m o => exact ⟨_,.start m o,.inl .refl⟩
    | work i =>
      obtain ⟨b,h,q|⟨_,_,_,rfl,_⟩⟩ := ih
      · exact ⟨b,h,.inl (q.tail i)⟩
      · cases i
    | read r =>
      obtain ⟨b,h,q|⟨_,_,_,rfl,_⟩⟩ := ih
      · exact ⟨b,h,.inr ⟨_,_,_,rfl,q,r,.refl⟩⟩
      · exact (not_read r).elim
    | drop a d =>
      obtain ⟨b,h,q|⟨_,_,_,g,q,r,k⟩⟩ := ih
      · cases h with | start _ o => exact (o.not_graph q).elim
      · cases g
        exact ⟨b,h,.inr ⟨_,_,_,rfl,q,r,k.tail ⟨a,d⟩⟩⟩
    | finish => trivial

/-- Any graph read out of a box passes the join test, at every moment. -/
theorem active_join {U : Annals (D.merged t.todo e)}
    (p : Path w (embed s) (.active t e (.graph U))) : JoinOK U := by
  obtain ⟨b,h,q|⟨d,Y,_,g,q,r,k⟩⟩ := started p
  · cases h with | start _ o => exact (o.not_graph q).elim
  · cases g
    cases h with
    | start m o =>
      exact Prunes.join k (Raw.join ⟨_,_,o,q,r⟩ (t.frame m) (t.merged_target m).inc)

lemma graph_progress (m : e ∈ s.todo) {U : Annals (D.merged s.todo e)} (h : JoinOK U) :
    ∃ Y, Move w (.active s e (.graph U)) Y := by
  by_cases k : w = true → Plain U
  · let n : Node := ⟨_,U,s.merged_target m,h⟩
    exact ⟨embed (s.install e n rfl),
      .finish k ⟨rfl,fun _ h => ite_eq_right h⟩ (by rw [s.installed]; exact n.own)⟩
  · push Not at k
    obtain ⟨Z,d⟩ := Units.Image.drop_exists k.2
    exact ⟨_,.drop k.1 d⟩

theorem active_progress (p : Path w (embed s) (.active t e c)) :
    ∃ Y, Move w (.active t e c) Y := by
  obtain ⟨b,h,q|⟨d,Y,_,rfl,_⟩⟩ := started p
  · have g := h
    cases g with
    | start m o =>
      rcases inside_progress o q with d|⟨_,k⟩
      · obtain ⟨U,r⟩ := o.readout (t.merged_target m).inc q d
        exact ⟨_,.read r⟩
      · exact ⟨_,.work k⟩
  · cases h with | start m _ => exact graph_progress m (active_join p)

theorem reachable_normal_iff (p : Path w (embed s) X) :
    (∀ Y, ¬ Move w X Y) ↔ CutFree X := by
  cases X with
  | stable => exact stable_normal_iff
  | active =>
    obtain ⟨Y,h⟩ := active_progress p
    exact ⟨fun f => (f Y h).elim,fun h => False.elim h⟩

theorem finite_maximal (p : Path w (embed s) X) (k : ∀ Y, ¬ Move w X Y) :
    ∃ t Z log, X = embed t ∧ Stages w s log t ∧ CutTree.Order s.todo (log.map Prod.fst) ∧
      Normal w t Z := by
  have g := (reachable_normal_iff p).mp k
  cases X with
  | active => exact False.elim g
  | stable t =>
    obtain ⟨w,h,o⟩ := final_order p g
    obtain ⟨Z,f⟩ := CutTree.State.final g
    exact ⟨t,Z,w,rfl,h,o,normal f⟩

/-- From every stable state some finite path leads to a normal form. -/
theorem stable_normalizable (w : Bool) (s : State D) :
    ∃ t Z, Path w (embed s) (embed t) ∧ Normal w t Z := by
  have o : CutTree.Order s.todo s.todo.toList :=
    CutTree.order_iff.mpr ⟨s.todo.nodup_toList,fun _ => Finset.mem_toList⟩
  obtain ⟨t,Z,h,f,_⟩ := CutTree.normalize (rule_lawful w) o
  exact ⟨t,Z,(reach_iff.mpr h).path,normal f⟩

/-- The same holds in the middle of a phase, once a box has been completed
or read out. No such statement is possible for an arbitrary open panel,
see linked_limits. -/
theorem closed_normalizable (p : Path w (embed s) (.active t e b))
    (d : Done b ∨ ∃ (Ω : ASeq) (U : Annals Ω), b = .graph U) :
    ∃ u Z, Path w (.active t e b) (embed u) ∧ Normal w u Z := by
  have graph {U : Annals (D.merged t.todo e)} (m : e ∈ t.todo) (h : JoinOK U) :
      ∃ u Z, Path w (.active t e (.graph U)) (embed u) ∧ Normal w u Z := by
    obtain ⟨Z,z⟩ := settle_exists w U
    let n : Node := ⟨_,Z,t.merged_target m,z.join h⟩
    have fin : Move w (.active t e (.graph Z)) (embed (t.install e n rfl)) :=
      .finish z.2 ⟨rfl,fun _ h => ite_eq_right h⟩ (by rw [t.installed]; exact n.own)
    have q : Path w (.active t e (.graph U)) (.active t e (.graph Z)) :=
      forward (Config.active t e) (fun u => u) (prunes_work z.1)
    obtain ⟨v,Y,r,k⟩ := stable_normalizable w (t.install e n rfl)
    exact ⟨v,Y,(q.tail fin).trans r,k⟩
  have m : e ∈ t.todo := (path_preserve p trivial).1
  rcases d with d|⟨Ω,U,rfl⟩
  · obtain ⟨c,h,q|⟨_,_,_,rfl,_⟩⟩ := started p
    · have g := h
      cases g with
      | start m o =>
        have inc := (t.merged_target m).inc
        obtain ⟨U,r⟩ := o.readout inc q d
        obtain ⟨u,Z,a,k⟩ := graph m (Raw.join ⟨_,_,o,q,r⟩ (t.frame m) inc)
        exact ⟨u,Z,a.head (.read r),k⟩
    · exact d.elim
  · obtain ⟨c,h,q|⟨_,_,V,g,_⟩⟩ := started p
    · cases h with | start _ o => exact (o.not_graph q).elim
    · rw [g] at p ⊢
      exact graph m (active_join p)

theorem opened_normalizable (h : Move w (embed s) (.active s e b)) :
    ∃ t Z, Path w (.active s e b) (embed t) ∧ Normal w t Z := by
  have g := h
  cases g with
  | start m o =>
    obtain ⟨c,q,d⟩ := o.completes
    have p : Path w (.active s e b) (.active s e c) :=
      forward (Config.active s e) (fun u => u) (inside_work (w:=w) q)
    obtain ⟨u,Z,r,k⟩ := closed_normalizable (p.head h) (.inl d)
    exact ⟨u,Z,p.trans r,k⟩

end PWS.LKStar.Units.Structural.Elementary
