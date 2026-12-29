import ProofsWithoutSyntax.LKStarGentzenBoard

/-! Assemble the starting syntax backwards from the final leaf. A
forward phase contracts the unique leaf expansion inserted by undoing
the corresponding graph merge. -/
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

variable {P Q : V → Book} {x y : Term E Γ}

inductive Placed (D : Diagram V E) (P : V → Book) :
    {Γ : ASeq} → Term E Γ → List V → Prop
  | leaf {Γ : ASeq} {p : Paper Γ} (v : V) :
      P v = package p → Placed D P (.leaf p) [v]
  | join {Γ Δ Ω : ASeq} (e : E)
      (f : Frame Γ Δ Ω (D.port e false) (D.port e true) (D.A e))
      (o : Perm.Incomp Ω) {x : Term E Γ} {y : Term E Δ} {vs ws : List V} :
      Placed D P x vs → Placed D P y ws →
      Placed D P (.cut e f o x y) (vs ++ ws)

lemma restore (j : Update s P e Q) (g : Placed D Q x vs) :
    ∃ y, Placed D P y (vs.flatMap (splitAt s e)) ∧
      Program y (List.replicate (tally (Touch D.d s.todo e) vs) e) x := by
  obtain ⟨Γ',Δ,Ω,p,q,r,f,h,k,t,a⟩ := j
  induction g with
  | @leaf Ξ b v u =>
    rw [a] at u
    by_cases c : Touch D.d s.todo e v
    · rw [ite_eq_left c] at u
      cases u
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,splitAt,ite_eq_left c]
      refine ⟨_,.join e f r.proves.2.2 (.leaf _ h) (.leaf _ k),?_⟩
      simp [tally,c]
      exact .cons (.here t) .nil
    · rw [ite_eq_right c] at u
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,splitAt,ite_eq_right c]
      refine ⟨_,.leaf v u,?_⟩
      simp [tally,c]
      exact .nil
  | join d l o _ _ i j =>
    obtain ⟨x',w,b⟩ := i
    obtain ⟨y',z,m⟩ := j
    rw [List.flatMap_append,tally_app,List.replicate_add]
    exact ⟨_,.join d l o w z,(b.left d l o _).append (m.right d l o _)⟩

/-- At a checkpoint all leaves, even those of pending internal cuts,
are precisely the given component proofs. -/
structure Scene (s : State D) (P : V → Book) (x : Term E Γ) : Prop where
  board : Board s P
  leaves : ∃ vs, Placed D P x vs ∧ CoversBlocks s vs

theorem assemble_step (h : CutTree.Step s e t) (b : Board s P)
    (a : Update s P e Q) (k : Scene t Q x) :
    ∃ y, Scene s P y ∧ Act e y x := by
  obtain ⟨vs,g,d⟩ := k.leaves
  obtain ⟨y,j,r⟩ := restore a g
  rw [touches h d] at r
  exact ⟨y,⟨b,_,j,split_blocks h d⟩,r.only⟩

theorem terminal_scene {Z : Annals D.Ω} (a : CutTree.Final s Z) (b : Board s P) :
    ∃ p : Paper D.Ω, Scene s P (Term.leaf (E:=E) p) ∧ p.cp.toData.Iso Z.toData := by
  obtain ⟨v⟩ := D.tree.inhabited
  obtain ⟨i,k,h⟩ := a.2 v
  have m := b.models v
  rw [h] at m
  obtain ⟨p,l,j⟩ := m
  exact ⟨p,⟨b,[v],.leaf _ l,cover_final a.1 v⟩,j⟩

theorem initial_scene [Fintype E] {I : D.Input} (k : Scene (CutTree.start I) P x) :
    ∃ vs, Placed D P x vs ∧ vs.Perm Finset.univ.toList := by
  obtain ⟨_,g,d⟩ := k.leaves
  exact ⟨_,g,cover_initial d⟩

end Schedule

end PWS.LKStar.Gentzen
