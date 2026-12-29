import ProofsWithoutSyntax.LKStarUnitEElementaryPhase
import ProofsWithoutSyntax.LKStarUnitETreeOrder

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
open PWS.LKStar.Units.Structural.Atomic (WeakImage FullImage)
open Relation (ReflTransGen TransGen)

/-! # Exact stable checkpoints and normalisation -/

variable {V E : Type} [Fintype V] {D : Diagram V E}

inductive Stages (w : Bool) : State D → List (E × State D) → State D → Prop
  | nil (s) : Stages w s [] s
  | cons {s e t l u} : Phase w s e t → Stages w t l u → Stages w s ((e,t)::l) u

variable {s t u : State D} {log : List (E × State D)} {l order : List E} {Z : Annals D.Ω}
  {w : Bool} {e : E}

def Reach (w : Bool) (s : State D) (l : List E) (t : State D) :=
  ∃ log, Stages w s log t ∧ log.map Prod.fst = l

def Attains (w : Bool) (s : State D) (l : List E) (Z : Annals D.Ω) :=
  ∃ t Y, Reach w s l t ∧ CutTree.Final t Y ∧ Y.toData.Iso Z.toData

/-- The stable checkpoints are exactly those of the graph trace. -/
theorem stages_iff : Stages w s log t ↔ CutTree.Trace (rule w) s log t := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons i _ ih => exact .cons (phase_iff.mp i) ih
  · intro h
    induction h with
    | nil => exact .nil _
    | cons k _ ih => exact .cons (simulate k) ih

theorem reach_iff : Reach w s order t ↔ CutTree.Steps (rule w) s order t := by
  rw [CutTree.trace_iff]
  exact exists_congr fun _ => and_congr_left fun _ => stages_iff

theorem attains_iff : Attains w s order Z ↔ CutTree.Attains (rule w) s order Z := by
  constructor
  · rintro ⟨u,Y,v,f,k⟩
    exact ⟨Y,⟨u,reach_iff.mp v,f⟩,k⟩
  · rintro ⟨Y,⟨u,v,f⟩,k⟩
    exact ⟨u,Y,reach_iff.mpr v,f,k⟩

/-- The forest calculations of the two calculi. -/
def forestRule : Bool → Calculation
  | false => fun f X Y Z => ForestReduce f X Y Z
  | true => fun f X Y Z => WeakForest f X Y Z

theorem rule_agrees (w : Bool) : CutTree.Agrees (rule w) (forestRule w) := by
  cases w
  · intro _ _ _ _ _ _ f _ _ _ a b c hx hy
    exact CutTree.full_agrees f a b c hx hy
  · intro _ _ _ _ _ _ f _ _ _ a b c hx hy
    exact CutTree.weak_agrees f a b c hx hy

theorem forest_stages_iff : Stages w s log t ↔ CutTree.Trace (forestRule w) s log t :=
  stages_iff.trans (CutTree.trace_forest (rule_agrees w))

theorem Stages.path (h : Stages w s log t) : Path w (embed s) (embed t) := by
  induction h with
  | nil => exact .refl
  | cons k _ ih => exact k.plus.to_reflTransGen.trans ih

theorem Reach.path (h : Reach w s l t) : Path w (embed s) (embed t) := by
  obtain ⟨_,g,_⟩ := h
  exact g.path

def Normal (w : Bool) (t : State D) (Z : Annals D.Ω) :=
  CutTree.Final t Z ∧ Images Z ∧ CutFree (embed t) ∧ ∀ Y, ¬ Move w (embed t) Y

theorem normal (h : CutTree.Final t Z) : Normal w t Z :=
  ⟨h,h.images,h.1,fun _ => irreducible h.1⟩

theorem prescribed_result (h : CutTree.Attains (rule w) s l Z) :
    ∃ t Y, Reach w s l t ∧ Path w (embed s) (embed t) ∧ Normal w t Y ∧ Y.toData.Iso Z.toData := by
  obtain ⟨u,Y,v,f,k⟩ := attains_iff.mpr h
  exact ⟨u,Y,v,v.path,normal f,k⟩

/-- A finite strategy for every order of the edges, in both calculi. -/
theorem normalization [Fintype E] (w : Bool) (p : D.Input)
    (order : l.Perm (Finset.univ : Finset E).toList) :
    ∃ log : List (E × State D), ∃ t Z, log.map Prod.fst = l ∧
      Stages w (CutTree.start p) log t ∧ Path w (embed (CutTree.start p)) (embed t) ∧
      Normal w t Z ∧ Nat.card (PWS.LKStar.CutTree.Component D.d t.todo) = 1 ∧
      FullImage Z ∧ log.length = Fintype.card E := by
  obtain ⟨log,t,Z,k,r,_,f,i,n⟩ := CutTree.normalization (rule_lawful w) (rule_agrees w) p order
  have g := stages_iff.mpr r
  refine ⟨log,t,Z,k,g,g.path,normal f,?_,i.full,n⟩
  rw [PWS.LKStar.CutTree.component_count D.tree,f.1,Finset.card_empty]

/-- From proofs in the weak image, every weak stable checkpoint and the
result stay in the weak image. -/
theorem weak_checkpoints (h : Stages true s log t) (a : s.Weak) :
    t.Weak ∧ ∀ q ∈ log, q.2.Weak := by
  have r := stages_iff.mp h
  clear h
  induction r with
  | nil => exact ⟨a,fun _ m => (List.not_mem_nil m).elim⟩
  | cons k _ ih =>
    have b := CutTree.weak_move k a
    obtain ⟨c,d⟩ := ih b
    exact ⟨c,List.forall_mem_cons.mpr ⟨b,d⟩⟩

theorem weak_strategy [Fintype E] (p : D.Input) (h : p.Weak)
    (order : l.Perm (Finset.univ : Finset E).toList) :
    ∃ log : List (E × State D), ∃ t Z, log.map Prod.fst = l ∧
      Stages true (CutTree.start p) log t ∧ Path true (embed (CutTree.start p)) (embed t) ∧
      Normal true t Z ∧ WeakImage Z ∧ ∀ q ∈ log, q.2.Weak := by
  obtain ⟨log,t,Z,k,g,q,n,_⟩ := normalization true p order
  obtain ⟨a,b⟩ := weak_checkpoints g (CutTree.start_weak h)
  exact ⟨log,t,Z,k,g,q,n,n.2.1.weak.mpr (n.1.unit a),b⟩

theorem zero (w : Bool) (h : s.todo = ∅) :
    ∃ Z, Stages w s [] s ∧ Path w (embed s) (embed s) ∧ Normal w s Z := by
  obtain ⟨Z,g⟩ := CutTree.State.final h
  exact ⟨Z,.nil _,.refl,normal g⟩

/-! ## No extra stable outcomes, even for paths without a phase annotation -/

variable {X Y : Config D} {b c : Box}

def Returns (w : Bool) (t : State D) : Config D → Prop
  | .stable s => ∃ log, Stages w s log t
  | .active s e b => ∃ c u log, ReflTransGen (Work w s e) b c ∧
      Move w (.active s e c) (embed u) ∧ Stages w u log t

theorem returns (p : Path w X (embed t)) : Returns w t X := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.nil _⟩
  | head g _ ih =>
    have inner {s e b c} (g : Move w (.active s e b) (.active s e c))
        (ih : Returns w t (.active s e c)) : Returns w t (.active s e b) := by
      obtain ⟨c,u,log,h,k,v⟩ := ih
      exact ⟨c,u,log,h.head g,k,v⟩
    cases g with
    | start m i =>
      obtain ⟨c,u,log,h,k,v⟩ := ih
      exact ⟨_,.cons ⟨_,_,.start m i,h,k⟩ v⟩
    | work j => exact inner (.work j) ih
    | read j => exact inner (.read j) ih
    | drop a j => exact inner (.drop a j) ih
    | finish n i g =>
      obtain ⟨log,v⟩ := ih
      exact ⟨_,_,log,.refl,.finish n i g,v⟩

theorem path_iff : Path w (embed s) (embed t) ↔ ∃ log, CutTree.Trace (rule w) s log t := by
  constructor
  · intro p
    obtain ⟨log,h⟩ := returns p
    exact ⟨log,stages_iff.mp h⟩
  · rintro ⟨log,h⟩
    exact (stages_iff.mpr h).path

theorem final_order (h : Path w (embed s) (embed t)) (k : CutFree (embed t)) :
    ∃ log, Stages w s log t ∧ CutTree.Order s.todo (log.map Prod.fst) := by
  obtain ⟨log,r⟩ := path_iff.mp h
  exact ⟨log,stages_iff.mpr r,(CutTree.trace_iff.mpr ⟨log,r,rfl⟩).order k⟩

inductive Counted (w : Bool) : ℕ → Config D → Config D → Prop
  | nil (X : Config D) : Counted w 0 X X
  | cons {X Y Z : Config D} {n : ℕ} : Move w X Y → Counted w n Y Z → Counted w (n+1) X Z

theorem Counted.path {n} (p : Counted w n X Y) : Path w X Y := by
  induction p with
  | nil => exact .refl
  | cons i _ ih => exact ih.head i

lemma with_work {n} (i : ReflTransGen (Work w s e) b c)
    (q : Counted w n (.active s e c) Y) : ∃ m, n ≤ m ∧ Counted w m (.active s e b) Y := by
  induction i using ReflTransGen.head_induction_on with
  | refl => exact ⟨n,le_rfl,q⟩
  | head j _ ih =>
    obtain ⟨m,a,k⟩ := ih
    exact ⟨m+1,Nat.le_succ_of_le a,.cons j k⟩

/-- A phase opens a box, reads it out and installs the graph. So it has at
least three steps. -/
theorem Stages.length (h : Stages w s log t) :
    ∃ n, 3 * log.length ≤ n ∧ Counted w n (embed s) (embed t) := by
  induction h with
  | nil => exact ⟨0,by simp,.nil _⟩
  | cons k _ ih =>
    obtain ⟨n,j,p⟩ := ih
    obtain ⟨b,c,u,i,v⟩ := k
    have ne : b ≠ c := by
      rintro rfl
      cases u with
      | start _ h => cases v with | finish => cases h
    rcases ReflTransGen.cases_head i with rfl|⟨d,k,i⟩
    · exact (ne rfl).elim
    obtain ⟨m,a,q⟩ := with_work i (.cons v p)
    exact ⟨m+2,by rw [List.length_cons]; omega,.cons u (.cons k q)⟩

end PWS.LKStar.Units.Structural.Elementary
