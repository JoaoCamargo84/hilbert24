import ProofsWithoutSyntax.LKStarElementaryResume
import ProofsWithoutSyntax.LKStarElementaryCheckpoints
import ProofsWithoutSyntax.LKStarElementaryClose

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)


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

variable {i j : Addr} {A : Formula} {l r : Node} {Ω : ASeq} {b c : Box}

theorem Open.ranked (h : Open i j A l r Ω b) : b.ranked := by
  cases h with
  | literal => trivial
  | compound => exact le_rfl

theorem Inside.ranked (k : Inside b c) (t : Wired i j A l r Ω b) (p : b.ranked) : c.ranked := by
  cases k with
  | copy => trivial
  | tick h => cases t with | compound _ _ _ _ a => exact h.ranked a p

theorem inside_progress (o : Open i j A l r Ω b) (h : Relation.ReflTransGen Inside b c) :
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

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t : State D} {e : E} {X : Config D}

def Started : Config D → Prop
  | .stable _ => True
  | .active s e c => ∃ b, Move (embed s) (.active s e b) ∧ Relation.ReflTransGen Inside b c

lemma started (p : Path (embed s) X) : Started X := by
  induction p with
  | refl => trivial
  | tail _ k ih =>
    cases k with
    | start m o => exact ⟨_,.start m o,.refl⟩
    | work i =>
      obtain ⟨b,h,q⟩ := ih
      exact ⟨b,h,q.tail i⟩
    | finish => trivial

theorem active_progress (p : Path (embed s) (.active t e c)) :
    ∃ Y, Move (.active t e c) Y := by
  obtain ⟨b,h,q⟩ := started p
  have g := h
  cases g with
  | start _ o =>
    rcases inside_progress o q with d|⟨_,k⟩
    · obtain ⟨_,a⟩ := can_close h q d
      exact ⟨_,a⟩
    · exact ⟨_,.work k⟩

theorem reachable_normal_iff (p : Path (embed s) X) :
    (∀ Y, ¬ Move X Y) ↔ CutFree X := by
  cases X with
  | stable => exact stable_normal_iff
  | active =>
    obtain ⟨Y,h⟩ := active_progress p
    exact ⟨fun f => (f Y h).elim, fun h => False.elim h⟩

theorem finite_maximal (p : Path (embed s) X) (k : ∀ Y, ¬ Move X Y) :
    ∃ t Z w, X = embed t ∧ Stages s w t ∧ CutTree.Order s.todo (w.map Prod.fst) ∧ Normal t Z := by
  have g := (reachable_normal_iff p).mp k
  cases X with
  | active => exact False.elim g
  | stable t =>
    obtain ⟨w,h,o⟩ := final_order p g
    obtain ⟨Z,f⟩ := CutTree.State.final g
    exact ⟨t,Z,w,rfl,h,o,normal f⟩

end PWS.LKStar.Elementary
