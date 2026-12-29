import ProofsWithoutSyntax.LKStarGentzenForward
import ProofsWithoutSyntax.LKStarGentzenExample

/-! Recover the graph checkpoints of an arbitrary completed syntactic
program, with no graph run or intermediate states given as inputs. -/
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

/-- The subterm with the active cut uses each affected block once.
The sibling uses neither block. -/
theorem Act.follow (h : Act e x y) (a : Board s P) (m : e ∈ s.todo)
    (g : Placed D P x vs) (d : Thin s vs) :
    ∃ t Q ws, CutTree.Step s e t ∧ Update s P e Q ∧ Board t Q ∧
      Placed D Q y ws ∧ weightAt t ws = weightAt s vs ∧ ContainsBoth s e vs := by
  induction h generalizing vs with
  | here k =>
    cases g with
    | join _ f _ l r =>
      cases l with
      | leaf v b =>
        cases r with
        | leaf w c =>
          have j := a.locate b f.first
          have i := a.locate c f.second
          obtain ⟨t,Q,h,u,z,p⟩ := follow_here a m ((a.same j).symm.trans b)
            ((a.same i).symm.trans c) k
          exact ⟨t,Q,_,h,u,z,.leaf _ p,weightAt_pair h j i⟩
  | left _ ih =>
    cases g with
    | join _ f o l r =>
      obtain ⟨t,Q,ws,h,u,z,p,w,k⟩ := ih l d.left
      have b := d.apart k
      refine ⟨t,Q,_,h,u,z,.join _ f o p (r.away u b),?_,?_⟩
      · funext v
        rw [weightAt_app,weightAt_app,w,weightAt_off h b]
      · intro v j
        have i := k v j
        rw [weightAt_app]
        omega
  | right _ ih =>
    cases g with
    | join _ f o l r =>
      obtain ⟨t,Q,ws,h,u,z,p,w,k⟩ := ih r d.right
      have b := d.swap.apart k
      refine ⟨t,Q,_,h,u,z,.join _ f o (l.away u b) p,?_,?_⟩
      · funext v
        rw [weightAt_app,weightAt_app,w,weightAt_off h b]
      · intro v j
        have i := k v j
        rw [weightAt_app]
        omega

theorem Act.checkpoint (h : Act e x y) (a : Scene s P x) (m : e ∈ s.todo) :
    ∃ t Q, CutTree.Step s e t ∧ Update s P e Q ∧ Scene t Q y := by
  obtain ⟨vs,g,d⟩ := a.leaves
  obtain ⟨t,Q,ws,k,j,b,l,w,_⟩ := h.follow a.board m g (fun v => (d v).le)
  exact ⟨t,Q,k,j,b,ws,l,fun v => (congrFun w v).trans (d v)⟩

variable {X Y : Term E D.Ω} {r : Paper D.Ω}

theorem Program.record (h : Program X es Y) (a : Scene s P X) (k : CutTree.Order s.todo es) :
    ∃ (log : List (E × State D)) (t : State D),
      log.map Prod.fst = es ∧ Ledger D s P X log t Y ∧ t.todo = ∅ ∧
      ∃ Q, Scene t Q Y := by
  induction h generalizing P s with
  | nil => exact ⟨[],s,rfl,.nil a,CutTree.order_nil.mp k,P,a⟩
  | @cons _ _ _ e _ j _ ih =>
    obtain ⟨m,d⟩ := CutTree.order_cons.mp k
    obtain ⟨t,Q,u,g,c⟩ := j.checkpoint a m
    obtain ⟨log,z,i,b,f,p⟩ := ih c (by rw [u.erase]; exact d)
    exact ⟨(e,t)::log,z,by simp [i],.cons a g j m u.erase u.off b,f,p⟩

variable [Fintype E] {I : D.Input} {a : Supply I}

theorem Assembled.scene (h : Assembled a X) : Scene (CutTree.start I) a.pages X := by
  obtain ⟨⟨vs,g,d⟩,_⟩ := h
  refine ⟨a.board,vs,g,?_⟩
  intro v
  change tally (Linked D.d Finset.univ v) vs = 1
  have e : tally (Linked D.d Finset.univ v) vs = vs.count v := by
    clear d g
    induction vs with
    | nil => rfl
    | cons w vs ih =>
      rw [tally_cons,ih,List.count_cons]
      by_cases k : v = w
      · subst w; simp [add_comm]
      simp [k,Ne.symm k]
  rw [e,d.count_eq]
  exact List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)

theorem Program.complete (h : Program X es (.leaf r)) (g : Assembled a X) :
    ∃ log t, Complete a es X log t r := by
  have k : CutTree.Order (CutTree.start I).todo es :=
    h.all_edges.1.symm.trans g.2.1
  obtain ⟨l,t,i,b,z,Q,q⟩ := h.record g.scene k
  obtain ⟨Z,f⟩ := CutTree.State.final z
  obtain ⟨_,w,_⟩ := q.leaves
  cases w with
  | leaf v j =>
    have m := q.board.models v
    obtain ⟨_,_,d⟩ := f.2 v
    rw [j,d] at m
    obtain ⟨_,u,y⟩ := m
    cases u
    exact ⟨_,_,i,b,Z,f,y⟩

/-- The left side refers solely to assembly, syntactic reductions and
the isomorphism class of the final cut-free translation. -/
def Result (a : Supply I) (es : List E) (Z : Annals D.Ω) :=
  ∃ X r, Assembled a X ∧ Program X es (.leaf r) ∧ r.cp.toData.Iso Z.toData

theorem result_iff {Z : Annals D.Ω} : Result a es Z ↔ Attains a es Z := by
  constructor
  · rintro ⟨X,r,g,h,k⟩
    obtain ⟨l,t,c⟩ := h.complete g
    exact ⟨X,l,t,r,c,k⟩
  · rintro ⟨X,l,t,r,c,k⟩
    exact ⟨X,r,c.assembly,c.program,k⟩

theorem graph_iff {Z : Annals D.Ω} : Result a es Z ↔ CutTree.Attains (CutTree.start I) es Z :=
  result_iff.trans (classes a)

theorem simulation_iff {Z : Annals D.Ω} :
    Result a es Z ↔ Elementary.Attains (CutTree.start I) es Z :=
  result_iff.trans (elementary_iff a)

end Schedule

end PWS.LKStar.Gentzen
