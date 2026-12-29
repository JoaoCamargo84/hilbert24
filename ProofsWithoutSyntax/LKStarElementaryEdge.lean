import ProofsWithoutSyntax.LKStarElementarySimulation
import ProofsWithoutSyntax.LKStarElementaryAtomic
import ProofsWithoutSyntax.LKStarElementaryCoordinates

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)

/-! # Realizing the specified result at any edge -/

def Local (i j : Addr) (A : Formula) (l r o : Node) :=
  ∃ b c, Open i j A l r o.Γ b ∧ Relation.ReflTransGen Inside b c ∧ Readout c o

variable {i j : Addr} {A : Formula} {l r o : Node}

theorem chart_steps {zs ws : List Addr} {x y : Slot} {p q a d : Rows}
    (g : Calculate graphs x p y q a d) :
    Relation.ReflTransGen Inside (.chart zs ws (.cut (rank x.ty) x p y q))
      (.chart zs ws (.val a d)) :=
  forward (Box.chart zs ws) (fun k => Inside.tick k) (calculate_steps g)

theorem large_local (n : Nonliteral A) (f : Frame l.Γ r.Γ o.Γ i j A)
    (g : Large graphs i j l.X r.X o.X) : Local i j A l r o := by
  obtain ⟨zs,ws,x,p,y,q,a,d,u,v,h,w,k,m,t,z⟩ := g
  exact ⟨_,_,.compound n f u v h (indexed_of_sound w) k (indexed_of_sound m),
    chart_steps t,.compound z⟩

lemma Represents.self (l : Node) : Represents l l.X := ⟨_,l.own,iso_refl _⟩

theorem literal_local {a : ℕ} {s : Bool} (f : Frame l.Γ r.Γ o.Γ i j (lit a s))
    (g : G8a (f.atom l.X r.X) o.X) : Local i j (lit a s) l r o := by
  rcases g with ⟨ok,k⟩|⟨ok,k⟩
  · let b : Batch := ⟨_,_,_,f.atom l.X r.X,ok⟩
    have p : PortsAt i j (lit a s) l r o.Γ b := .left f (.self l) (.self r) ok
    exact ⟨_,_,.literal p,b.fill _,.literal o.own k⟩
  · let b : Batch := ⟨_,_,_,(f.atom l.X r.X).swap,ok⟩
    have p : PortsAt i j (lit a s) l r o.Γ b := .right f (.self l) (.self r) ok
    exact ⟨_,_,.literal p,b.fill _,.literal o.own k⟩

theorem reduce_local (f : Frame l.Γ r.Γ o.Γ i j A)
    (g : Reduce f l.X r.X o.X) : Local i j A l r o := by
  cases A with
  | lit => exact literal_local f g
  | conj | disj => exact large_local (by intro a b k; cases k) f g

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D} {e : E}

theorem Replace.target (h : Replace s e t) :
    (t.side e false).Γ = D.merged s.todo e := by
  rw [CutTree.State.side,t.owns,h.names]
  rfl

theorem phase_local :
    Phase s e t ↔ e ∈ s.todo ∧ Replace s e t ∧
      Local (D.port e false) (D.port e true) (D.A e)
        (s.side e false) (s.side e true) (t.side e false) := by
  constructor
  · rintro ⟨b,c,g,p,k⟩
    cases g with
    | start m h =>
      cases k with
      | finish u v =>
        rw [← u.target] at h
        exact ⟨m,u,b,c,h,p,v⟩
  · rintro ⟨m,u,b,c,h,p,v⟩
    rw [u.target] at h
    exact ⟨b,c,.start m h,p,.finish u v⟩

theorem simulate (h : CutTree.Step s e t) : Phase s e t := by
  obtain ⟨f,g⟩ := h.result
  exact phase_local.mpr ⟨h.pending,⟨h.erase,h.off⟩,reduce_local f g⟩

theorem simulate_plus (h : CutTree.Step s e t) : Plus (embed s) (embed t) :=
  (simulate h).plus

theorem any_edge (m : e ∈ s.todo) : ∃ t, Phase s e t := by
  obtain ⟨t,h⟩ := CutTree.contract m
  exact ⟨t,simulate h⟩

end PWS.LKStar.Elementary
