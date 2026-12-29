import ProofsWithoutSyntax.LKStarElementaryTransport
import ProofsWithoutSyntax.LKStarElementaryEndpoints

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)


/-! # The visible interface and the checkpoints of the strategy -/

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t u : State D} {e f : E} {log : List (E × State D)}

/-- Treat the open box as one vertex at its external sockets. Its
immutable shell still has the two original vertices (see outer_tree). -/
def Config.exposed : Config D → Finset E
  | .stable s => s.todo
  | .active s e _ => s.todo.erase e

theorem visible_tree (X : Config D) :
    CutTree.IsTree (CutTree.residual D.d X.exposed) := D.tree.residual_tree _

def Visible (X : Config D) (z : Addr) (A : Formula) :=
  ∃! q : CutTree.Component D.d X.exposed, D.scope X.exposed q.out z = some A

lemma visible_at {X : Config D} {z : Addr} {A : Formula} {u : V}
    (a : D.scope X.exposed u z = some A) : Visible X z A := by
  let q := CutTree.block D.d X.exposed u
  have k : CutTree.Linked D.d X.exposed q.out u := CutTree.block_eq.mp (Quotient.out_eq q)
  refine ⟨q,?_,?_⟩
  · change D.scope X.exposed q.out z = some A
    rw [CutTree.Diagram.scope_congr k]
    exact a
  intro w g
  rw [← Quotient.out_eq w]
  exact CutTree.block_eq.mpr (CutTree.Diagram.scope_disjoint
    (Option.ne_none_iff_exists'.mpr ⟨_,g⟩) (Option.ne_none_iff_exists'.mpr ⟨_,a⟩))

theorem visible_iff (X : Config D) (z : Addr) (A : Formula) :
    Visible X z A ↔ D.Ω z = some A ∨
      ∃ e ∈ X.exposed, ∃ b, D.port e b = z ∧ D.label e b = A := by
  constructor
  · rintro ⟨q,h,_⟩
    obtain ⟨v,x,r,_,m,g⟩ := CutTree.Diagram.scope_spec.mp h
    by_cases a : D.Live ∅ z
    · exact .inl (CutTree.Diagram.collect_spec.mpr ⟨v,x,r,trivial,a,g⟩)
    unfold CutTree.Diagram.Live at a
    push Not at a
    obtain ⟨e,b,k,_⟩ := a
    have i := m e b k
    have j := CutTree.Diagram.port_at (D:=D) i b
    rw [k] at j
    have eq := CutTree.Diagram.scope_disjoint (Option.ne_none_iff_exists'.mpr ⟨_,j⟩)
      (Option.ne_none_iff_exists'.mpr ⟨_,h⟩)
    rw [CutTree.Diagram.scope_congr eq] at j
    exact .inr ⟨e,i,b,k,Option.some.inj (j.symm.trans h)⟩
  · rintro (a|⟨e,i,b,rfl,rfl⟩)
    · obtain ⟨v,x,r,_,m,g⟩ := CutTree.Diagram.collect_spec.mp a
      apply visible_at (u:=v)
      exact CutTree.Diagram.scope_spec.mpr
        ⟨v,x,r,.refl _,fun e b k => (Finset.notMem_empty e (m e b k)).elim,g⟩
    · exact visible_at (CutTree.Diagram.port_at i b)

theorem Phase.ports (h : Phase s e t) (m : f ∈ s.todo) (a : f ≠ e) (b : Bool) :
    f ∈ t.todo ∧ (t.side f b).Γ (D.port f b) = some (D.label f b) ∧
    ∃! q : CutTree.Component D.d t.todo, (t.current q).Γ (D.port f b) = some (D.label f b) :=
  (phase_iff.mp h).ports m a b

theorem Phase.off (h : Phase s e t) (v : V) (a : ¬ Touch D.d s.todo e v) :
    t.node v = s.node v := (phase_iff.mp h).off v a

theorem phase_result_iff (m : e ∈ s.todo) (Z : Annals (D.merged s.todo e)) :
    (∃ t, Phase s e t ∧ (t.side e false).Has Z) ↔
      Reduce (s.frame m) (s.side e false).X (s.side e true).X Z := by
  simp only [phase_iff]
  exact CutTree.step_iff m Z

theorem stable_normal_iff :
    (∀ Y, ¬ Move (embed s) Y) ↔ CutFree (embed s) := by
  refine ⟨fun h => ?_,fun a _ => irreducible a⟩
  change s.todo = ∅
  by_contra k
  obtain ⟨e,m⟩ := Finset.nonempty_iff_ne_empty.mpr k
  obtain ⟨_,_,_,g,_⟩ := any_edge m
  exact h _ g

def LogIso (p q : List (E × State D)) : Prop :=
  List.Forall₂ (fun a b => a.1 = b.1 ∧ Same a.2 b.2) p q

theorem Stages.transport (p : Stages s log u) (i : Same s t) :
    ∃ log' v, Stages t log' v ∧ LogIso log log' ∧ Same u v := by
  induction p generalizing t with
  | nil => exact ⟨[],t,.nil _,.nil,i⟩
  | cons k _ ih =>
    obtain ⟨w,g,h,_⟩ := phase_transport i k
    obtain ⟨l,v,a,b,j⟩ := ih h
    exact ⟨_,v,.cons g a,.cons ⟨rfl,h⟩ b,j⟩

theorem simulate_iso_trace (p : CutTree.Trace (@Reduce) s log u) (i : Same s t) :
    ∃ log' v, Stages t log' v ∧ LogIso log log' ∧ Same u v ∧
      Path (embed t) (embed v) := by
  obtain ⟨l,v,k,h,a⟩ := (simulate_trace p).transport i
  exact ⟨l,v,k,h,a,k.path⟩

end PWS.LKStar.Elementary
