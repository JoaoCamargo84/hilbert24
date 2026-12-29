import ProofsWithoutSyntax.LKStarUnitEGentzenLedger
import ProofsWithoutSyntax.LKStarUnitEElementaryRuns

/-! The schedule theorem. Graph and elementary reductions use exactly
the checkpoint list witnessed by the LK execution. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)

namespace Schedule

open PWS.LKStar.Units.Structural.CutTree (State Diagram Node Move)
open PWS.LKStar.CutTree (Touch Linked Walk linked_initial)
open Elementary (rule forestRule)
variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D}
  {R : Finset E} {e : E} {v : V} {vs ws : List V} {es fs : List E}
  {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {w : Bool}

variable {P Q : V → Book} {x y : Term E D.Ω} {log : List (E × State D)} {Z : Annals D.Ω}

theorem Ledger.simulation (h : Ledger w D s P x log t y) :
    CutTree.Steps (rule w) s (log.map Prod.fst) t ∧
    CutTree.Trace (forestRule w) s log t ∧
    Elementary.Stages w s log t ∧
      Elementary.Path w (Elementary.embed s) (Elementary.embed t) := by
  have k := Elementary.stages_iff.mpr h.trace
  exact ⟨CutTree.trace_iff.mpr ⟨_,h.trace,rfl⟩,
    (CutTree.trace_forest (Elementary.rule_agrees w)).mp h.trace,k,k.path⟩

variable [Fintype E] {I : D.Input} {a : Supply I} {r : Paper D.Ω}

/-- All leaves occur once as their very transports. All cuts occur
once at their specified ports. There are no hidden bodies. -/
def Assembled (a : Supply I) (x : Term E D.Ω) : Prop :=
  (∃ vs, Placed D a.pages x vs ∧ vs.Perm Finset.univ.toList) ∧
    (pending x).Perm Finset.univ.toList ∧ x.cuts = Fintype.card E

structure Complete (w : Bool) (a : Supply I) (es : List E) (x : Term E D.Ω)
    (log : List (E × State D)) (t : State D) (r : Paper D.Ω) : Prop where
  order : log.map Prod.fst = es
  ledger : Ledger w D (CutTree.start I) a.pages x log t (.leaf r)
  final : ∃ Z, CutTree.Final t Z ∧ r.cp.toData.Iso Z.toData

lemma Complete.run (h : Complete w a es x log t r) :
    CutTree.Steps (rule w) (CutTree.start I) es t :=
  h.order ▸ h.ledger.simulation.1

lemma Complete.program (h : Complete w a es x log t r) : Program w x es (.leaf r) :=
  h.order ▸ h.ledger.program

lemma Complete.attains (h : Complete w a es x log t r) :
    CutTree.Attains (rule w) (CutTree.start I) es r.cp := by
  obtain ⟨Z,f,i⟩ := h.final
  exact ⟨Z,⟨t,h.run,f⟩,iso_symm i⟩

lemma Complete.perm (h : Complete w a es x log t r) : es.Perm Finset.univ.toList :=
  CutTree.Steps.order h.run h.final.choose_spec.1.1

theorem Complete.assembly (h : Complete w a es x log t r) : Assembled a x := by
  obtain ⟨l,n⟩ := h.program.all_edges
  exact ⟨initial_scene h.ledger.start,l.trans h.perm,
    n.trans (h.perm.length_eq.trans (by simp))⟩

theorem every_order (w : Bool) (a : Supply I) (k : es.Perm Finset.univ.toList) :
    ∃ x log t r, Complete w a es x log t r ∧ Assembled a x ∧
      Program w x es (.leaf r) ∧ Travel w x (.leaf r) ∧
      CutTree.Trace (rule w) (CutTree.start I) log t ∧
      CutTree.Steps (rule w) (CutTree.start I) es t ∧
      CutTree.Trace (forestRule w) (CutTree.start I) log t ∧
      CutTree.Attains (rule w) (CutTree.start I) es r.cp ∧
      Elementary.Stages w (CutTree.start I) log t ∧
      Elementary.Path w (Elementary.embed (CutTree.start I)) (Elementary.embed t) := by
  obtain ⟨log,t,x,r,Z,j,b,g,i⟩ := prescribed w a.board k
  have h : Complete w a es x log t r := ⟨j,b,Z,g,i⟩
  exact ⟨_,_,_,_,h,h.assembly,h.program,h.program.travel,b.trace,h.run,
    b.simulation.2.1,h.attains,b.simulation.2.2⟩

theorem specified_trace (a : Supply I) (h : CutTree.Trace (rule w) (CutTree.start I) log t)
    (k : CutTree.Final t Z) :
    ∃ x r, Complete w a (log.map Prod.fst) x log t r ∧ r.cp.toData.Iso Z.toData := by
  obtain ⟨x,p,g,i⟩ := lift_trace h a.board k
  exact ⟨x,p,⟨rfl,g,Z,k,i⟩,i⟩

theorem classes (a : Supply I) :
    (∃ x log t r, Complete w a es x log t r ∧ r.cp.toData.Iso Z.toData) ↔
      CutTree.Attains (rule w) (CutTree.start I) es Z := by
  constructor
  · rintro ⟨x,log,t,r,h,k⟩
    obtain ⟨U,g,i⟩ := h.attains
    exact ⟨U,g,iso_trans i k⟩
  · rintro ⟨U,⟨t,h,f⟩,g⟩
    obtain ⟨log,k,rfl⟩ := CutTree.trace_iff.mp h
    obtain ⟨x,r,c,i⟩ := specified_trace a k f
    exact ⟨x,log,t,r,c,iso_trans i g⟩

theorem zero_edges (w : Bool) (a : Supply I) (k : (Finset.univ : Finset E) = ∅) :
    ∃ v, ∃ r : Paper D.Ω, a.pages v = package r ∧
      Complete w a [] (.leaf r) [] (CutTree.start I) r ∧
      Travel w (Term.leaf (E:=E) r) (.leaf r) ∧
      CutTree.Attains (rule w) (CutTree.start I) [] r.cp ∧
      Elementary.Stages w (CutTree.start I) [] (CutTree.start I) := by
  obtain ⟨v⟩ := D.tree.inhabited
  obtain ⟨Z,f⟩ := CutTree.State.final (s:=CutTree.start I) k
  obtain ⟨_,_,g⟩ := f.2 v
  have b := a.board.models v
  rw [g] at b
  obtain ⟨r,j,h⟩ := b
  have c : Complete w a [] (.leaf r) [] (CutTree.start I) r :=
    ⟨rfl,.nil ⟨a.board,[v],.leaf v j,cover_final f.1 v⟩,Z,f,h⟩
  exact ⟨v,r,j,c,.refl,c.attains,.nil _⟩

end Schedule

end PWS.LKStar.Units.Structural.Gentzen
