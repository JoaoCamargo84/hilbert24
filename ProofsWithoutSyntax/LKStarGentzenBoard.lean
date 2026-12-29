import ProofsWithoutSyntax.LKStarGentzenSites
import ProofsWithoutSyntax.LKStarGentzenBlocks
import ProofsWithoutSyntax.LKStarGentzenProgram

/-! The cut-free interface at a graph checkpoint, with one actual
ordinary proof per block, and the permitted change by one LK phase. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Gentzen

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Perm (Addr ASeq Val)
open Compound Cell

open Weak.Full (FPT FProves FGood)


namespace Schedule

open CutTree (State Diagram Node Touch Linked)
variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D}
  {R : Finset E} {e : E} {v : V} {vs ws : List V} {es fs : List E}
  {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}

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
  exact congrArg u.pages (CutTree.linked_initial.mp h)

/-- The syntactic update contains no condition on the graph of the
output. It records the actual two pages, the frame and the result. -/
def Update (s : State D) (P : V → Book) (e : E) (Q : V → Book) :=
  ∃ (Γ Δ Ω : ASeq) (p : Paper Γ) (q : Paper Δ) (r : Paper Ω)
      (f : Frame Γ Δ Ω (D.port e false) (D.port e true) (D.A e)),
    P (D.d e false) = package p ∧ P (D.d e true) = package q ∧ Elim f p q r ∧
    ∀ v, Q v = if Touch D.d s.todo e v then package r else P v

lemma change_board (h : CutTree.Step s e t) (b : Board s P) {n : Book}
    (g : Models (t.side e false) n) :
    Board t (fun v => if Touch D.d s.todo e v then n else P v) := by
  constructor
  · intro v
    by_cases a : Touch D.d s.todo e v
    · rw [h.merged a,ite_eq_left a]; exact g
    · rw [h.off v a,ite_eq_right a]; exact b.models v
  intro v w a
  rw [h.erase] at a
  rcases CutTree.merge_iff.mp a with j|⟨l,r⟩
  · have m : Touch D.d s.todo e v ↔ Touch D.d s.todo e w :=
      ⟨fun g => g.along j,fun g => g.along j.symm⟩
    simp only [m,b.same j]
  · simp [l,r]

theorem lift_step (h : CutTree.Step s e t) (b : Board s P) :
    ∃ Q, Update s P e Q ∧ Board t Q := by
  obtain ⟨p,j,a⟩ := b.models (D.d e false)
  obtain ⟨q,k,c⟩ := b.models (D.d e true)
  obtain ⟨f,g⟩ := h.result
  have u := g.map (iso_symm a) (iso_symm c) (iso_refl _)
  obtain ⟨r,z,w⟩ := lift_output (p:=p) (q:=q) f (s.side e false).target
    (s.side e true).target (t.side e false).target.inc u
  exact ⟨_,⟨_,_,_,p,q,r,f,j,k,z,fun _ => rfl⟩,change_board h b ⟨r,rfl,w⟩⟩

lemma update_models {n : Node} {p : Paper Γ} (h : Models n (package p)) :
    ∃ (a : Target Γ) (X : Annals Γ) (k : JoinOK X), n = ⟨Γ,X,a,k⟩ ∧ p.cp.toData.Iso X.toData := by
  obtain ⟨Δ,X,a,k⟩ := n
  obtain ⟨q,j,g⟩ := h
  cases j
  exact ⟨_,_,_,rfl,g⟩

/-- Projection does not depend on how the intermediate component
representatives were chosen. -/
theorem project_step (b : Board s P) (c : Board t Q) (h : Update s P e Q)
    (a : e ∈ s.todo) (d : t.todo = s.todo.erase e)
    (k : ∀ v, ¬ Touch D.d s.todo e v → t.node v = s.node v) :
    CutTree.Step s e t := by
  refine ⟨a,d,?_,k⟩
  obtain ⟨Γ,Δ,Ω,p,q,r,f,j,l,z,u⟩ := h
  have v := b.models (D.d e false)
  have w := b.models (D.d e true)
  have x := c.models (D.d e false)
  rw [j] at v
  rw [l] at w
  rw [u,ite_eq_left (Touch.left _ _ _)] at x
  obtain ⟨_,_,_,i₁,y₁⟩ := update_models v
  obtain ⟨_,_,_,i₂,y₂⟩ := update_models w
  obtain ⟨_,_,_,i₃,y₃⟩ := update_models x
  rw [CutTree.State.side,CutTree.State.side,CutTree.State.side,i₁,i₂,i₃]
  exact ⟨f,z.project.map y₁ y₂ y₃⟩

end Schedule

end PWS.LKStar.Gentzen
