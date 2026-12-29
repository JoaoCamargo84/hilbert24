import ProofsWithoutSyntax.LKStarElementaryReflection
import ProofsWithoutSyntax.LKStarTreeClasses

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)


/-! # No extra stable outcomes, even for paths without a phase annotation -/

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D}
  {X Y : Config D} {l : List E} {e : E} {log : List (E × State D)}

def Returns (t : State D) : Config D → Prop
  | .stable s => ∃ w, Stages s w t
  | .active s e b => ∃ c u w, Relation.ReflTransGen Inside b c ∧
      Move (.active s e c) (embed u) ∧ Stages u w t

theorem returns (p : Path X (embed t)) : Returns t X := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.nil _⟩
  | head g _ ih =>
    cases g with
    | start m i =>
      obtain ⟨c,u,w,h,k,v⟩ := ih
      exact ⟨_,.cons ⟨_,_,.start m i,h,k⟩ v⟩
    | work j =>
      obtain ⟨c,u,w,h,k,v⟩ := ih
      exact ⟨c,u,w,h.head j,k,v⟩
    | finish i g =>
      obtain ⟨w,v⟩ := ih
      exact ⟨_,_,w,.refl,.finish i g,v⟩

theorem path_iff : Path (embed s) (embed t) ↔ ∃ w, CutTree.Trace (@Reduce) s w t := by
  constructor
  · intro p
    obtain ⟨w,h⟩ := returns p
    exact ⟨w,stages_iff.mp h⟩
  · rintro ⟨w,h⟩
    exact (simulate_trace h).path

theorem final_order (h : Path (embed s) (embed t)) (k : CutFree (embed t)) :
    ∃ w, Stages s w t ∧ CutTree.Order s.todo (w.map Prod.fst) := by
  obtain ⟨w,r⟩ := path_iff.mp h
  exact ⟨w,simulate_trace r,(CutTree.trace_iff.mpr ⟨w,r,rfl⟩).order k⟩

inductive Counted : ℕ → Config D → Config D → Prop
  | nil (X : Config D) : Counted 0 X X
  | cons {X Y Z : Config D} {n : ℕ} : Move X Y → Counted n Y Z → Counted (n+1) X Z

theorem Counted.path {n} (p : Counted n X Y) : Path X Y := by
  induction p with
  | nil => exact .refl
  | cons i _ ih => exact ih.head i

lemma with_inside {b c} {n} (i : Relation.ReflTransGen Inside b c)
    (q : Counted n (.active s e c) Y) : ∃ m, n ≤ m ∧ Counted m (.active s e b) Y := by
  induction i using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨n,le_rfl,q⟩
  | head j _ ih =>
    obtain ⟨m,a,k⟩ := ih
    exact ⟨m+1,Nat.le_succ_of_le a,.cons (.work j) k⟩

theorem Stages.length (h : Stages s log t) :
    ∃ n, 2 * log.length ≤ n ∧ Counted n (embed s) (embed t) := by
  induction h with
  | nil => exact ⟨0,by simp,.nil _⟩
  | cons k _ ih =>
    obtain ⟨n,j,p⟩ := ih
    obtain ⟨b,c,u,i,v⟩ := k
    obtain ⟨m,a,q⟩ := with_inside i (.cons v p)
    exact ⟨m+1,by rw [List.length_cons]; omega,.cons u q⟩

def classes (s : State D) (l : List E) : Set (Set (Annals D.Ω)) :=
  {S | ∃ t Z, Reach s l t ∧ CutTree.Final t Z ∧ S = {Y | Z.toData.Iso Y.toData}}

open CutTree.Example (e f initial)

theorem classes_eq (l : List Bool) : classes initial l = CutTree.Example.classes l := by
  ext S
  constructor
  · rintro ⟨t,Z,p,k,g⟩
    exact ⟨Z,⟨t,reach_iff.mp p,k⟩,g⟩
  · rintro ⟨Z,⟨t,p,k⟩,g⟩
    exact ⟨t,Z,simulate_run p,k,g⟩

theorem class_counts :
    (classes initial [CutTree.Example.e,f]).ncard = 4 ∧
    (classes initial [f,CutTree.Example.e]).ncard = 2 := by
  rw [classes_eq,classes_eq]
  exact CutTree.Example.class_counts

theorem proper_subset :
    {Z | Attains initial [f,CutTree.Example.e] Z} ⊂
      {Z | Attains initial [CutTree.Example.e,f] Z} :=
  ⟨fun _ h => simulate_attains (CutTree.Example.proper_subset.1 (attains_iff.mp h)),
    fun k => CutTree.Example.proper_subset.2 (fun _ h => attains_iff.mp (k (simulate_attains h)))⟩

end PWS.LKStar.Elementary
