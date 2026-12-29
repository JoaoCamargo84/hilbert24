import ProofsWithoutSyntax.LKStarTreeView
import ProofsWithoutSyntax.LKStarTreeEffect

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree

open PWS.LKStar.Formula Image
open Perm (Addr ASeq)
open Compound (View Rows Slot Cell Calculate forest graphs graph_forest)

/-! # Running a specified compound calculation in a tree -/

structure Display (n : Node) (zs : List Addr) (l : Rows) : Prop where
  enum : Enumerates n.Γ zs
  view : View n.X zs l
  sound : Compound.Sound l

variable {n : Node} {zs ws : List Addr} {l m p q : Rows} {x y : Slot} {z : Addr}

lemma Display.size (h : Display n zs l) : n.size = (Compound.ends l).card :=
  h.view.card h.enum.1 h.sound

lemma Display.mass (h : Display n zs l) (i : ℕ) (a : zs[i]? = some z) (b : l[i]? = some x) :
    n.mass z = x.draw.support.toFinset.card :=
  view_hits h.view i a b

variable {V E : Type} [Fintype V] {D : Diagram V E}
  {s t : State D} {e : E} {A B : Formula}

/-- A fixed row of the original proof is still exactly that row in the
fresh presentation. In particular its blank slots have not disappeared. -/
theorem display_start [Fintype E] {r : D.Input} (v : V)
    (a : Enumerates (D.Γ v) zs) (b : View (r.X v) zs l) (c : Compound.Sound l) :
    Display ((start r).node v) (zs.map (tag v)) l :=
  ⟨tag_enum v a,tag_view v a b,c⟩

/-- Realize an already specified computation at a conjunction, retaining
its output list to inspect the fibres of pending edges. -/
theorem calculated_step (a : e ∈ s.todo) (ty : D.A e = conj A B)
    (u : Display (s.side e false) (D.port e false :: zs) (x :: l))
    (v : Display (s.side e true) (D.port e true :: ws) (y :: m))
    (k : Calculate forest x l y m p q) :
    ∃ t, Step s e t ∧ Display (t.side e false) (zs ++ ws) (p ++ q) := by
  have f := s.frame a
  obtain ⟨ha,hl⟩ := f.tail u.enum u.view.1
  obtain ⟨hb,hm⟩ := f.swap.tail v.enum v.view.1
  have d : y.ty = x.ty.dual := by rw [ha,hb]
  obtain ⟨hp,hq,r⟩ := Compound.calculate_safe k d u.sound v.sound
  have w := f.enumerates u.enum v.enum
  obtain ⟨Z,b,_⟩ := Compound.realize (s.merged_target a).inc w
    ((hl.replace hp).app (hm.replace hq)) r
  rw [← graph_forest] at k
  have large : Compound.Large graphs (D.port e false) (D.port e true)
      (s.side e false).X (s.side e true).X Z :=
    ⟨_,_,_,_,_,_,_,_,u.enum,v.enum,u.view,u.sound,v.view,v.sound,k,b⟩
  have red : Compound.Reduce f (s.side e false).X (s.side e true).X Z := by
    have lift {Γ Δ Ω : ASeq} {i j : Addr} {C : Formula}
        {X : Annals Γ} {Y : Annals Δ} {U : Annals Ω}
        (g : Compound.Frame Γ Δ Ω i j C) (h : C = conj A B)
        (r : Compound.Large graphs i j X Y U) : Compound.Reduce g X Y U := by
      subst C
      exact r
    exact lift f ty large
  obtain ⟨t,h,_,_,eq⟩ := (step_iff a Z).mpr red
  refine ⟨t,h,?_⟩
  rw [eq]
  exact ⟨w,b,r⟩

/-- When the left fibre is empty and the right is hit, the opposite
orientation is impossible. This uses the G8a side condition itself. -/
theorem erased_effect {a : ℕ} {b : Bool} (h : Step s e t) (g : D.A e = lit a b)
    (x : (s.side e false).mass (D.port e false) = 0)
    (y : 0 < (s.side e true).mass (D.port e true)) :
    Effect a (D.port e false) (D.port e true) (s.side e false) (s.side e true)
      (t.side e false) := by
  have k := h.result
  rw [g] at k
  obtain ⟨f,r⟩ := k
  have u : (s.side e true).Γ (D.port e true) = some (lit a (!b)) := f.second
  let L := Atomic.Port.of (s.side e false).X f.first
  let R := Atomic.Port.of (s.side e true).X u
  rcases (Compound.atomic_agreement f).mp r with m|⟨ok,_⟩
  · exact effect f.first u (f.atom _ _) m
  · have pos : 0 < R.mult := by rw [R.mult_eq]; exact y
    have n : Nonempty L.Hit := ok (Nat.card_pos_iff.mp pos).1
    have z : L.mult = 0 := L.mult_eq.trans x
    exact (Nat.ne_of_gt (Nat.card_pos_iff.mpr ⟨n,inferInstance⟩) z).elim

end PWS.LKStar.CutTree
