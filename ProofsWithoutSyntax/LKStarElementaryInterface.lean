import ProofsWithoutSyntax.LKStarElementaryPreserve
import ProofsWithoutSyntax.LKStarElementaryPaths

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)

variable {i j : Addr} {A : Formula} {l r : Node} {Ω : ASeq} {b c : Box}

theorem Open.wired (h : Open i j A l r Ω b) : Wired i j A l r Ω b := by
  cases h with
  | literal a => exact .literal a
  | compound n f e d u _ v _ =>
    obtain ⟨a,p⟩ := f.tail e u.1
    obtain ⟨g,q⟩ := f.swap.tail d v.1
    exact .compound n (f.enumerates e d) p q (.cut (by rw [a,g]))

theorem Wired.inside (h : Wired i j A l r Ω b) (a : Inside b c) :
    Wired i j A l r Ω c := by
  cases a with
  | copy => cases h with | literal a => exact .literal a
  | tick k => cases h with | compound n e i j t => exact .compound n e i j (k.typed t)

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t : State D} {e f : E} {X Y : Config D}

theorem Move.preserve (p : Move X Y) (h : WF X) : WF Y := by
  cases p with
  | start m a => exact ⟨m,a.wired⟩
  | work k => exact ⟨h.1,h.2.inside k⟩
  | finish => trivial

theorem path_preserve (p : Path X Y) (h : WF X) : WF Y := by
  induction p with
  | refl => exact h
  | tail _ g k => exact g.preserve k

theorem irreducible (h : CutFree X) : ¬ Move X Y := by
  intro k
  cases k with
  | start m _ => exact Finset.notMem_empty _ (h ▸ m)
  | work | finish => exact h

theorem active_interface (h : WF (.active s e b)) :
    e ∈ s.todo ∧ Wired (D.port e false) (D.port e true) (D.A e)
      (s.side e false) (s.side e true) (D.merged s.todo e) b := h

theorem reserved_port (h : WF (.active s e b)) (m : f ∈ s.todo) (ne : f ≠ e) (a : Bool) :
    e ∈ s.todo ∧ f ∈ s.todo.erase e ∧
    ∃! q : CutTree.Component D.d (s.todo.erase e),
      D.scope (s.todo.erase e) q.out (D.port f a) = some (D.label f a) := by
  have k : f ∈ s.todo.erase e := Finset.mem_erase.mpr ⟨ne,m⟩
  have g := CutTree.Diagram.port_at (D:=D) k a
  let u := D.d f a
  let q := CutTree.block D.d (s.todo.erase e) u
  refine ⟨h.1,k,q,?_,?_⟩
  · change D.scope (s.todo.erase e) q.out _ = _
    have a : CutTree.Linked D.d (s.todo.erase e) q.out u :=
      CutTree.block_eq.mp (Quotient.out_eq q)
    rw [CutTree.Diagram.scope_congr a]
    exact g
  · intro q v
    rw [← Quotient.out_eq q]
    exact CutTree.block_eq.mpr (CutTree.Diagram.scope_disjoint
      (Option.ne_none_iff_exists'.mpr ⟨_,v⟩) (Option.ne_none_iff_exists'.mpr ⟨_,g⟩))

theorem outer_tree (X : Config D) : CutTree.IsTree (CutTree.residual D.d X.shell.todo) :=
  X.shell.tree

theorem external (X : Config D) {z : Addr} {B : Formula} (w : D.Ω z = some B) :
    ∃! q : CutTree.Component D.d X.shell.todo, (X.shell.current q).Γ z = some B :=
  X.shell.external_owner w

theorem Phase.plus (h : Phase s e t) : Plus (embed s) (embed t) := by
  obtain ⟨b,c,k,p,z⟩ := h
  have g : Path (.active s e b) (.active s e c) :=
    forward (Config.active s e) (fun u => Move.work u) p
  exact Relation.TransGen.head' k (g.tail z)

end PWS.LKStar.Elementary
