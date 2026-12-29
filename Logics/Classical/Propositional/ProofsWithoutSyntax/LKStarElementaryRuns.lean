import ProofsWithoutSyntax.LKStarElementaryEdge

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)

open Atomic (Strong StrongAt WeakImage FullImage WeakFree FullFree)

/-! # Exact stable checkpoints and weak normalisation -/

variable {V E : Type} [Fintype V] {D : Diagram V E}

inductive Stages : State D → List (E × State D) → State D → Prop
  | nil (s) : Stages s [] s
  | cons {s e t l u} : Phase s e t → Stages t l u → Stages s ((e,t)::l) u

variable {s t : State D} {log : List (E × State D)} {l : List E} {Z : Annals D.Ω}

def Reach (s : State D) (l : List E) (t : State D) :=
  ∃ log, Stages s log t ∧ log.map Prod.fst = l

def Attains (s : State D) (l : List E) (Z : Annals D.Ω) :=
  ∃ t Y, Reach s l t ∧ CutTree.Final t Y ∧ Y.toData.Iso Z.toData

theorem simulate_trace (h : CutTree.Trace (@Reduce) s log t) : Stages s log t := by
  induction h with
  | nil => exact .nil _
  | cons k _ ih => exact .cons (simulate k) ih

theorem Stages.path (h : Stages s log t) : Path (embed s) (embed t) := by
  induction h with
  | nil => exact .refl
  | cons k _ ih => exact (Relation.transGen_le_reflTransGen _ _ k.plus).trans ih

theorem simulate_run (h : CutTree.Run s l t) : Reach s l t := by
  obtain ⟨w,k,e⟩ := CutTree.trace_iff.mp h
  exact ⟨w,simulate_trace k,e⟩

theorem Reach.path (h : Reach s l t) : Path (embed s) (embed t) := by
  obtain ⟨_,g,_⟩ := h
  exact g.path

theorem simulate_attains (h : CutTree.Attains s l Z) : Attains s l Z := by
  obtain ⟨Y,⟨u,q,f⟩,g⟩ := h
  exact ⟨u,Y,simulate_run q,f,g⟩

def Normal (t : State D) (Z : Annals D.Ω) :=
  CutTree.Final t Z ∧ Images Z ∧ CutFree (embed t) ∧ ∀ Y, ¬ Move (embed t) Y

theorem normal (h : CutTree.Final t Z) : Normal t Z :=
  ⟨h,h.images,h.1,fun _ => irreducible h.1⟩

theorem prescribed_result (h : CutTree.Attains s l Z) :
    ∃ t Y, Reach s l t ∧ Path (embed s) (embed t) ∧ Normal t Y ∧ Y.toData.Iso Z.toData := by
  obtain ⟨u,Y,v,f,k⟩ := simulate_attains h
  exact ⟨u,Y,v,v.path,normal f,k⟩

theorem weak_normalization [Fintype E] (p : D.Input)
    (order : l.Perm (Finset.univ : Finset E).toList) :
    ∃ log : List (E × State D), ∃ t Z, log.map Prod.fst = l ∧
      Stages (CutTree.start p) log t ∧ Path (embed (CutTree.start p)) (embed t) ∧
      Normal t Z ∧ Nat.card (CutTree.Component D.d t.todo) = 1 ∧
      WeakImage Z ∧ FullImage Z ∧ (Strong Z ↔ Covers Z) ∧
      (∀ k, StrongAt Z k ↔ Covers Z ∧ Nat.card Z.W = 2 * (1 + joins Z + k)) ∧
      (WeakFree Z ↔ HasConj D.Ω ∨ Nat.card Z.W = 2) ∧
      (FullFree Z ↔ HasConj D.Ω ∨ Nat.card Z.W = 2) := by
  obtain ⟨w,t,Z,k,r,_,f,i,_⟩ := CutTree.normalization p order
  have g := simulate_trace r
  refine ⟨w,t,Z,k,g,g.path,normal f,?_,i.weak,i.full,i.coverage,i.count,i.weakFree,i.fullFree⟩
  rw [CutTree.component_count D.tree,f.1,Finset.card_empty]

theorem zero (h : s.todo = ∅) : ∃ Z, Stages s [] s ∧ Path (embed s) (embed s) ∧ Normal s Z := by
  obtain ⟨Z,g⟩ := CutTree.State.final h
  exact ⟨Z,.nil _,.refl,normal g⟩

end PWS.LKStar.Elementary
