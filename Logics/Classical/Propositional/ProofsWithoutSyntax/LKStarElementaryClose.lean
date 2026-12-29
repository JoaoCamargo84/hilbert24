import ProofsWithoutSyntax.LKStarElementaryTransport

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)


/-! # Readout is total on all completed boxes

A terminal internal drawing can always be installed, with a unique
fixed-target isomorphism class. No acceptance test at close can discard
any of the drawings returned by internal evaluation. -/

def Done : Box → Prop
  | .copies _ r => r = ∅
  | .chart _ _ a => ∃ l d, a = .val l d

variable {i j : Addr} {A : Formula} {l r o p : Node} {Ω : ASeq} {b c : Box}

lemma Represents.join {X : Annals Ω} (p : Represents o X) : JoinOK X := by
  obtain ⟨_,⟨_,g,_⟩,t⟩ := p
  exact joinOK_of_iso (iso_symm t) g

lemma batch_readout (u : Batch) (a : Target u.Ω) (x : JoinOK u.L.X) (y : JoinOK u.R.X) :
    ∃ o : Node, o.Γ = u.Ω ∧ Readout (.copies u ∅) o := by
  let Z := Atomic.compose u.frame u.allowed
  let o : Node := ⟨_,Z,a,Atomic.compose_joinOK u.frame u.allowed x y⟩
  exact ⟨o,rfl,.literal o.own (Batch.draws_iff.mpr (iso_refl _))⟩

lemma PortsAt.readout {u : Batch} (h : PortsAt i j A l r Ω u) (a : Target Ω) :
    ∃ o : Node, o.Γ = Ω ∧ Readout (.copies u ∅) o := by
  cases h with
  | @left _ _ _ _ _ _ _ X Y f x y ok =>
    exact batch_readout ⟨_,_,_,f.atom X Y,ok⟩ a x.join y.join
  | @right _ _ _ _ _ _ _ X Y f x y ok =>
    exact batch_readout ⟨_,_,_,(f.atom X Y).swap,ok⟩ a y.join x.join

theorem Open.completes (a : Open i j A l r Ω b) :
    ∃ c, Relation.ReflTransGen Inside b c ∧ Done c := by
  cases a with
  | @literal u _ => exact ⟨_,u.fill _,rfl⟩
  | compound _ f u v h x k y =>
    have e := (f.tail u h.1).1
    have d := (f.swap.tail v k.1).1
    obtain ⟨_,_,p⟩ := graph_total (d.trans (congrArg dual e.symm)) (x.sound u.1 h) (y.sound v.1 k)
    exact ⟨_,chart_steps p,_,_,rfl⟩

theorem Open.readout (a : Open i j A l r Ω b) (target : Target Ω)
    (path : Relation.ReflTransGen Inside b c) (done : Done c) :
    ∃ o : Node, o.Γ = Ω ∧ Readout c o := by
  cases a with
  | literal h =>
    obtain ⟨s,rfl⟩ := from_copies path
    change s = ∅ at done
    subst s
    exact h.readout target
  | compound _ f u v h x k y =>
    obtain ⟨_,rfl,t⟩ := from_chart path
    obtain ⟨_,_,rfl⟩ := done
    obtain ⟨e,g⟩ := f.tail u h.1
    obtain ⟨d,w⟩ := f.swap.tail v k.1
    obtain ⟨i,j,s⟩ := graph_safe (steps_iff.mp t) (d.trans (congrArg dual e.symm))
      (x.sound u.1 h) (y.sound v.1 k)
    obtain ⟨Z,m,q⟩ := realize target.inc (f.enumerates u v) ((g.replace i).app (w.replace j)) s
    exact ⟨⟨Ω,Z,target,q⟩,rfl,.compound m⟩

theorem Readout.determined (h : Readout c o) (k : Readout c p) (eq : o.Γ = p.Γ) :
    o.Iso p := by
  cases h with
  | literal e a =>
    cases k with
    | literal g d =>
      obtain ⟨_,_,rfl⟩ := e
      obtain ⟨_,_,rfl⟩ := g
      exact .mk (iso_trans (iso_symm (Batch.draws_iff.mp a)) (Batch.draws_iff.mp d))
  | compound a =>
    cases k with
    | compound d =>
      cases o
      cases p
      cases eq
      exact .mk (a.iso d)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D} {e : E}

theorem can_close (a : Move (embed s) (.active s e b))
    (path : Relation.ReflTransGen Inside b c) (done : Done c) :
    ∃ t, Move (.active s e c) (embed t) := by
  cases a with
  | start m k =>
    obtain ⟨n,g,o⟩ := k.readout (s.merged_target m) path done
    refine ⟨s.install e n g,.finish ⟨rfl,fun _ h => ite_eq_right h⟩ ?_⟩
    rwa [s.installed]

theorem finish_unique (a : Move (.active s e c) (embed t))
    (b : Move (.active s e c) (embed u)) : Same t u := by
  cases a with
  | finish i x =>
    cases b with
    | finish j y =>
      refine ⟨i.names.trans j.names.symm,fun v => ?_⟩
      by_cases h : Touch D.d s.todo e v
      · rw [i.merged h,j.merged h]
        exact x.determined y (i.target.trans j.target.symm)
      · rw [i.off v h,j.off v h]
        exact .refl _

theorem complete_opening (h : Move (embed s) (.active s e b)) :
    ∃ c t, Relation.ReflTransGen Inside b c ∧ Done c ∧
      Move (.active s e c) (embed t) ∧ CutTree.Step s e t := by
  have p := h
  cases p with
  | start _ a =>
    obtain ⟨c,k,d⟩ := a.completes
    obtain ⟨t,g⟩ := can_close h k d
    exact ⟨c,t,k,d,g,phase_iff.mp ⟨b,c,h,k,g⟩⟩

end PWS.LKStar.Elementary
