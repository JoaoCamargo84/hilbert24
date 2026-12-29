import ProofsWithoutSyntax.LKStarUnitEGentzenSites
import ProofsWithoutSyntax.LKStarUnitEGentzenBlocks
import ProofsWithoutSyntax.LKStarUnitEGentzenProgram

/-! The cut-free interface at a graph checkpoint, with one actual
ordinary proof per block, and the permitted change by one LK phase. -/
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
open Elementary (rule)
variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D}
  {R : Finset E} {e : E} {v : V} {vs ws : List V} {es fs : List E}
  {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {C : Compound.Calculation} {w : Bool}

structure Book where
  Γ : ASeq
  proof : Paper Γ

def package (p : Paper Γ) : Book := ⟨Γ,p⟩

def Models (n : Node) (b : Book) :=
  ∃ p : Paper n.Γ, b = package p ∧ p.cp.toData.Iso n.X.toData

structure Board (s : State D) (P : V → Book) : Prop where
  models : ∀ v, Models (s.node v) (P v)
  same : ∀ {v w}, Linked D.d s.todo v w → P v = P w

structure Supply (I : D.Input) where
  leaf : ∀ v, Paper (D.Γ v)
  exactAt : ∀ v, (leaf v).cp.toData.Iso (I.X v).toData

variable {I : D.Input} {P Q : V → Book}

def Supply.pages (u : Supply I) (v : V) := package (Fresh.tagPaper v (u.leaf v))

theorem Supply.board [Fintype E] (u : Supply I) : Board (CutTree.start I) u.pages := by
  refine ⟨fun v => ⟨_,rfl,Fresh.freshening v (D.target v) _ (u.exactAt v)⟩,?_⟩
  intro v w h
  exact congrArg u.pages (linked_initial.mp h)

/-- The syntactic update contains no condition on the graph of the
output. It records the actual two pages, the frame and the result. -/
def Update (w : Bool) (s : State D) (P : V → Book) (e : E) (Q : V → Book) :=
  ∃ (Γ Δ Ω : ASeq) (p : Paper Γ) (q : Paper Δ) (r : Paper Ω)
      (f : Frame Γ Δ Ω (D.port e false) (D.port e true) (D.A e)),
    P (D.d e false) = package p ∧ P (D.d e true) = package q ∧ Outcome w f p q r ∧
    ∀ v, Q v = if Touch D.d s.todo e v then package r else P v

lemma change_board (h : Move C s e t) (b : Board s P) {n : Book}
    (g : Models (t.side e false) n) :
    Board t (fun v => if Touch D.d s.todo e v then n else P v) := by
  constructor
  · intro v
    by_cases a : Touch D.d s.todo e v
    · rw [h.merged a,ite_eq_left a]; exact g
    · rw [h.off v a,ite_eq_right a]; exact b.models v
  intro v w a
  rw [h.erase] at a
  rcases PWS.LKStar.CutTree.merge_iff.mp a with j|⟨l,r⟩
  · have m : Touch D.d s.todo e v ↔ Touch D.d s.todo e w :=
      ⟨fun g => g.along j,fun g => g.along j.symm⟩
    simp only [m,b.same j]
  · simp [l,r]

theorem lift_step (h : Move (rule w) s e t) (b : Board s P) :
    ∃ Q, Update w s P e Q ∧ Board t Q := by
  obtain ⟨p,j,a⟩ := b.models (D.d e false)
  obtain ⟨q,k,c⟩ := b.models (D.d e true)
  obtain ⟨f,g⟩ := h.result
  have u := (Elementary.rule_lawful w).map g (iso_symm a) (iso_symm c) (iso_refl _)
  obtain ⟨r,z,x⟩ := outcome_lifts (p:=p) (q:=q) f (t.side e false).target.inc u
  exact ⟨_,⟨_,_,_,p,q,r,f,j,k,z,fun _ => rfl⟩,change_board h b ⟨r,rfl,x⟩⟩

lemma update_models {n : Node} {p : Paper Γ} (h : Models n (package p)) :
    ∃ (a : Target Γ) (X : Annals Γ) (k : JoinOK X), n = ⟨Γ,X,a,k⟩ ∧ p.cp.toData.Iso X.toData := by
  obtain ⟨Δ,X,a,k⟩ := n
  obtain ⟨q,j,g⟩ := h
  cases j
  exact ⟨_,_,_,rfl,g⟩

/-- Projection does not depend on how the intermediate component
representatives were chosen. -/
theorem project_step (b : Board s P) (c : Board t Q) (h : Update w s P e Q)
    (a : e ∈ s.todo) (d : t.todo = s.todo.erase e)
    (k : ∀ v, ¬ Touch D.d s.todo e v → t.node v = s.node v) :
    Move (rule w) s e t := by
  refine ⟨a,d,?_,k⟩
  obtain ⟨Γ,Δ,Ω,p,q,r,f,j,l,z,u⟩ := h
  have v := b.models (D.d e false)
  have m := b.models (D.d e true)
  have x := c.models (D.d e false)
  rw [j] at v
  rw [l] at m
  rw [u,ite_eq_left (Touch.left _ _ _)] at x
  obtain ⟨_,_,_,i₁,y₁⟩ := update_models v
  obtain ⟨_,_,_,i₂,y₂⟩ := update_models m
  obtain ⟨_,_,_,i₃,y₃⟩ := update_models x
  rw [CutTree.State.side,CutTree.State.side,CutTree.State.side,i₁,i₂,i₃]
  exact ⟨f,(Elementary.rule_lawful w).map z.project y₁ y₂ y₃⟩

end Schedule

end PWS.LKStar.Units.Structural.Gentzen
