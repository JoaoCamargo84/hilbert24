import ProofsWithoutSyntax.LKStarUnitEGentzenAssemble
import ProofsWithoutSyntax.LKStarUnitEGentzenLabels
import ProofsWithoutSyntax.LKStarUnitETreeForest

/-! A joint execution records ordinary syntax and component
representatives at every checkpoint. No graph calculation is a premise
of the cons rule. -/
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

inductive Ledger (w : Bool) (D : Diagram V E) :
    State D → (V → Book) → Term E D.Ω → List (E × State D) → State D → Term E D.Ω → Prop
  | nil {s : State D} {P : V → Book} {x : Term E D.Ω} :
      Scene s P x → Ledger w D s P x [] s x
  | cons {s t u : State D} {P Q : V → Book} {x y z : Term E D.Ω}
      {e : E} {l : List (E × State D)} :
      Scene s P x → Update w s P e Q → Act w e x y →
      e ∈ s.todo → t.todo = s.todo.erase e →
      (∀ v, ¬ Touch D.d s.todo e v → t.node v = s.node v) →
      Ledger w D t Q y l u z → Ledger w D s P x ((e,t)::l) u z

lemma Ledger.start (h : Ledger w D s P x log t y) : Scene s P x := by
  cases h <;> assumption

theorem Ledger.trace (h : Ledger w D s P x log t y) : CutTree.Trace (rule w) s log t := by
  induction h with
  | nil => exact .nil _
  | cons a b _ m d k g i => exact .cons (project_step a.board g.start.board b m d k) i

theorem Ledger.program (h : Ledger w D s P x log t y) : Program w x (log.map Prod.fst) y := by
  induction h with
  | nil => exact .nil
  | cons _ _ a _ _ _ _ i => exact .cons a i

theorem Ledger.each (h : Ledger w D s P x log t y) {e : E} {u : State D}
    (m : (e,u) ∈ log) :
    ∃ (s₀ : State D) (P Q : V → Book) (x y : Term E D.Ω),
      Scene s₀ P x ∧ Update w s₀ P e Q ∧ Act w e x y ∧ Directed w x y ∧
        Scene u Q y ∧ Move (rule w) s₀ e u := by
  induction h with
  | nil => cases m
  | cons a b c r d k g i =>
    rcases List.mem_cons.mp m with j|j
    · cases j
      exact ⟨_,_,_,_,_,a,b,c,c.directed,g.start,project_step a.board g.start.board b r d k⟩
    · exact i j

/-- First choose a syntactic elimination on the two actual pages.
Install its CP on the new component and leave every other node alone. -/
theorem advance (w : Bool) (b : Board s P) (m : e ∈ s.todo) :
    ∃ t Q, Update w s P e Q ∧ Board t Q ∧ Move (rule w) s e t := by
  obtain ⟨p,j,_⟩ := b.models (D.d e false)
  obtain ⟨q,k,_⟩ := b.models (D.d e true)
  obtain ⟨r,g⟩ := outcome_total (w:=w) (s.frame m) (s.merged_target m).inc p q
  let n : Node := ⟨_,r.cp,s.merged_target m,r.joins⟩
  let t := s.install e n rfl
  let Q := fun v => if Touch D.d s.todo e v then package r else P v
  have a : Update w s P e Q := ⟨_,_,_,p,q,r,s.frame m,j,k,g,fun _ => rfl⟩
  have c : Board t Q := by
    constructor
    · intro v
      change Models (if Touch D.d s.todo e v then n else s.node v) (Q v)
      unfold Q
      split
      · exact ⟨_,rfl,iso_refl _⟩
      · exact b.models v
    intro v v' h
    change Linked D.d (s.todo.erase e) v v' at h
    unfold Q
    rcases PWS.LKStar.CutTree.merge_iff.mp h with i|⟨l,u⟩
    · have z : Touch D.d s.todo e v ↔ Touch D.d s.todo e v' :=
        ⟨fun g => g.along i,fun g => g.along i.symm⟩
      simp only [z,b.same i]
    · simp [l,u]
  exact ⟨t,Q,a,c,project_step b c a m rfl (fun _ h => ite_eq_right h)⟩

theorem prepend (a : Board s P) (h : Move (rule w) s e t) (b : Update w s P e Q)
    (k : Ledger w D t Q x log u y) : ∃ z, Ledger w D s P z ((e,t)::log) u y := by
  obtain ⟨z,g,c⟩ := assemble_step h a b k.start
  exact ⟨z,.cons g b c h.pending h.erase h.off k⟩

theorem prescribed (w : Bool) (a : Board s P) (k : CutTree.Order s.todo es) :
    ∃ log : List (E × State D), ∃ t x, ∃ (p : Paper D.Ω) (Z : Annals D.Ω),
      log.map Prod.fst = es ∧ Ledger w D s P x log t (.leaf p) ∧
      CutTree.Final t Z ∧ p.cp.toData.Iso Z.toData := by
  induction es generalizing s P with
  | nil =>
    obtain ⟨Z,g⟩ := CutTree.State.final (CutTree.order_nil.mp k)
    obtain ⟨p,r,i⟩ := terminal_scene g a
    exact ⟨[],s,_,p,Z,rfl,.nil r,g,i⟩
  | cons e es ih =>
    obtain ⟨m,o⟩ := CutTree.order_cons.mp k
    obtain ⟨t,Q,b,c,h⟩ := advance w a m
    obtain ⟨log,u,x,p,Z,r,g,f,i⟩ := ih c (by rw [h.erase]; exact o)
    obtain ⟨z,l⟩ := prepend a h b g
    exact ⟨(e,t)::log,u,z,p,Z,by simp [r],l,f,i⟩

/-- Conversely, replay a specified graph trace on the actual leaves,
without changing a single checkpoint. -/
theorem lift_trace (h : CutTree.Trace (rule w) s log t) (a : Board s P)
    (k : CutTree.Final t Z) :
    ∃ x, ∃ p : Paper D.Ω, Ledger w D s P x log t (.leaf p) ∧ p.cp.toData.Iso Z.toData := by
  induction h generalizing P with
  | nil =>
    obtain ⟨p,r,i⟩ := terminal_scene k a
    exact ⟨_,p,.nil r,i⟩
  | cons j _ ih =>
    obtain ⟨_,b,c⟩ := lift_step j a
    obtain ⟨x,p,g,i⟩ := ih c k
    obtain ⟨z,l⟩ := prepend a j b g
    exact ⟨z,p,l,i⟩

end Schedule

end PWS.LKStar.Units.Structural.Gentzen
