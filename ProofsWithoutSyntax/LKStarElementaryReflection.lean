import ProofsWithoutSyntax.LKStarElementaryConverse
import ProofsWithoutSyntax.LKStarElementaryRuns

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)


/-! # Stable endpoints reflect precisely the G8c relation -/

lemma from_chart {zs ws : List Addr} {a : Panel} {c : Box}
    (h : Relation.ReflTransGen Inside (.chart zs ws a) c) :
    ∃ b, c = .chart zs ws b ∧ Steps a b := by
  induction h with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ k ih =>
    obtain ⟨b,rfl,g⟩ := ih
    cases k with
    | tick j => exact ⟨_,rfl,.tail g j⟩

lemma from_copies {b : Batch} {r : Finset b.L.Hit} {c : Box}
    (h : Relation.ReflTransGen Inside (.copies b r) c) : ∃ u, c = .copies b u := by
  induction h with
  | refl => exact ⟨_,rfl⟩
  | tail _ k ih =>
    obtain ⟨_,rfl⟩ := ih
    cases k
    exact ⟨_,rfl⟩

variable {i j : Addr} {A : Formula} {l r o : Node} {Γ Δ Ω : ASeq}

lemma result_of_reps {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
    (f : Frame Γ Δ Ω i j A) (a : Represents l X) (b : Represents r Y)
    (c : o.Has Z) (g : Reduce f X Y Z) : CutTree.AtCut (@Reduce) i j A l r o := by
  obtain ⟨_,⟨_,_,rfl⟩,e⟩ := a
  obtain ⟨_,⟨_,_,rfl⟩,k⟩ := b
  obtain ⟨_,_,rfl⟩ := c
  exact ⟨f,g.map e k (iso_refl _)⟩

lemma literal_back {b : Batch} {u : Finset b.L.Hit} (p : PortsAt i j A l r Ω b)
    (q : Readout (.copies b u) o) : CutTree.AtCut (@Reduce) i j A l r o := by
  cases p with
  | left f a b ok =>
    cases q with
    | literal c g => exact result_of_reps f a b c (.inl ⟨ok,g⟩)
  | right f a b ok =>
    cases q with
    | literal c g => exact result_of_reps f a b c (.inr ⟨ok,g⟩)

theorem Local.reflect (h : Local i j A l r o) : CutTree.AtCut (@Reduce) i j A l r o := by
  obtain ⟨_,_,p,h,q⟩ := h
  cases p with
  | literal k =>
    obtain ⟨_,rfl⟩ := from_copies h
    exact literal_back k q
  | compound n f u v a b c d =>
    obtain ⟨_,rfl,t⟩ := from_chart h
    cases q with
    | compound z =>
      have g : Large graphs i j l.X r.X o.X :=
        ⟨_,_,_,_,_,_,_,_,u,v,a,b.sound u.1 a,c,d.sound v.1 c,steps_iff.mp t,z⟩
      refine ⟨f,?_⟩
      cases A with
      | lit => exact (n _ _ rfl).elim
      | disj | conj => exact g

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D}
  {e : E} {log : List (E × State D)} {order : List E} {Z : Annals D.Ω}

theorem phase_iff : Phase s e t ↔ CutTree.Step s e t := by
  refine ⟨fun h => ?_,simulate⟩
  obtain ⟨m,k,i⟩ := phase_local.mp h
  exact ⟨m,k.names,i.reflect,k.off⟩

theorem stages_iff : Stages s log t ↔ CutTree.Trace (@Reduce) s log t := by
  refine ⟨fun h => ?_,simulate_trace⟩
  induction h with
  | nil => exact .nil _
  | cons i _ ih => exact .cons (phase_iff.mp i) ih

theorem forest_stages_iff : Stages s log t ↔ CutTree.Trace (@ForestReduce) s log t :=
  stages_iff.trans CutTree.trace_forest

theorem reach_iff : Reach s order t ↔ CutTree.Run s order t := by
  refine ⟨fun h => ?_,simulate_run⟩
  obtain ⟨w,k,e⟩ := h
  exact CutTree.trace_iff.mpr ⟨w,stages_iff.mp k,e⟩

theorem attains_iff : Attains s order Z ↔ CutTree.Attains s order Z := by
  refine ⟨fun h => ?_,simulate_attains⟩
  obtain ⟨u,Y,v,f,k⟩ := h
  exact ⟨Y,⟨u,reach_iff.mp v,f⟩,k⟩

end PWS.LKStar.Elementary
