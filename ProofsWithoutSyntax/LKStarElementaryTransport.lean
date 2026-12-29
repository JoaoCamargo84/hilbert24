import ProofsWithoutSyntax.LKStarElementaryReflection

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)


/-! # Bisimulation for arbitrary changes of Annals representatives

Coordinates chosen when opening a box are private to it. The opening
test is invariant even at a literal, so transport keeps that choice
and the entire subsequent internal calculation unchanged. -/

variable {i j : Addr} {A : Formula} {l r l' r' o : Node} {Γ Ω : ASeq}
  {b : Box} {B : Batch}

lemma node_trans (a : l.Iso r) (c : r.Iso o) : l.Iso o := by
  obtain ⟨u⟩ := a
  obtain ⟨v⟩ := c
  exact .mk (iso_trans u v)

lemma Represents.map {X : Annals Γ} (h : Represents l X) (a : l.Iso r) :
    Represents r X := by
  obtain ⟨Y,⟨_,_,rfl⟩,e⟩ := h
  cases a with
  | mk i => exact ⟨_,Node.own _,iso_trans e i⟩

lemma PortsAt.map (h : PortsAt i j A l r Ω B) (a : l.Iso l') (c : r.Iso r') :
    PortsAt i j A l' r' Ω B := by
  cases h with
  | left f u v k => exact .left f (u.map a) (v.map c) k
  | right f u v k => exact .right f (u.map a) (v.map c) k

theorem Open.map (h : Open i j A l r Ω b) (a : l.Iso l') (c : r.Iso r') :
    Open i j A l' r' Ω b := by
  cases h with
  | literal k => exact .literal (k.map a c)
  | compound n f u v x p y q =>
    obtain ⟨k⟩ := a
    obtain ⟨m⟩ := c
    exact .compound n f u v (x.map k) p (y.map m) q

lemma Wired.map (h : Wired i j A l r Ω b) (a : l.Iso l') (c : r.Iso r') :
    Wired i j A l' r' Ω b := by
  cases h with
  | literal k => exact .literal (k.map a c)
  | compound n g h d z => exact .compound n g h d z

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D}
  {X Y Z : Config D} {e : E}

lemma same_refl (s : State D) : Same s s := ⟨rfl,fun _ => .refl _⟩

lemma same_trans (a : Same s t) (c : Same t u) : Same s u :=
  ⟨a.names.trans c.names,fun v => node_trans (a.iso v) (c.iso v)⟩

theorem Iso.refl (X : Config D) : Iso X X := by
  cases X with
  | stable s => exact .stable (same_refl s)
  | active s => exact .active (same_refl s)

theorem Iso.symm (h : Iso X Y) : Iso Y X := by
  cases h with
  | stable i => exact .stable i.symm
  | active i => exact .active i.symm

theorem Iso.trans (h : Iso X Y) (k : Iso Y Z) : Iso X Z := by
  cases h with
  | stable i => cases k with | stable j => exact .stable (same_trans i j)
  | active i => cases k with | active j => exact .active (same_trans i j)

theorem Iso.wf (h : Iso X Y) (i : WF X) : WF Y := by
  cases h with
  | stable => trivial
  | active a =>
    obtain ⟨p,q⟩ := i
    rw [a.names] at p q
    exact ⟨p,q.map (a.iso _) (a.iso _)⟩

lemma Replace.merged (h : Replace s e t) {v : V} (p : Touch D.d s.todo e v) :
    t.node v = t.side e false := by
  apply t.same
  rw [h.names]
  exact p.merged.symm

theorem Replace.map (h : Replace s e u) (a : Same s t) :
    ∃ v, Replace t e v ∧ Same u v ∧ u.side e false = v.side e false := by
  let n := u.side e false
  have g : n.Γ = D.merged t.todo e := h.target.trans (by rw [a.names])
  let v := t.install e n g
  have z : Replace t e v := ⟨rfl,fun _ p => ite_eq_right p⟩
  have r : v.side e false = n := t.installed e n g
  refine ⟨v,z,⟨by rw [h.names,z.names,a.names],?_⟩,r.symm⟩
  intro w
  by_cases p : Touch D.d s.todo e w
  · rw [h.merged p,z.merged (a.names ▸ p),r]
    exact Node.Iso.refl _
  · rw [h.off w p,z.off w (a.names ▸ p)]
    exact a.iso w

theorem step_transport (i : Iso X Z) (h : Move X Y) : ∃ W, Move Z W ∧ Iso Y W := by
  cases i with
  | stable a =>
    cases h with
    | start m k =>
      rw [a.names] at m k
      exact ⟨_,.start m (k.map (a.iso _) (a.iso _)),.active a⟩
  | active a =>
    cases h with
    | work j => exact ⟨_,.work j,.active a⟩
    | finish k j =>
      obtain ⟨v,w,c,g⟩ := k.map a
      rw [g] at j
      exact ⟨_,.finish w j,.stable c⟩

theorem path_transport (i : Iso X Z) (h : Path X Y) : ∃ W, Path Z W ∧ Iso Y W := by
  induction h with
  | refl => exact ⟨_,.refl,i⟩
  | tail _ k ih =>
    obtain ⟨_,p,g⟩ := ih
    obtain ⟨_,m,v⟩ := step_transport g k
    exact ⟨_,.tail p m,v⟩

theorem phase_transport (a : Same s t) (h : Phase s e u) :
    ∃ v, Phase t e v ∧ Same u v ∧ u.side e false = v.side e false := by
  obtain ⟨_,k,g,m⟩ := CutTree.lift_step a (phase_iff.mp h)
  exact ⟨_,simulate k,g,m⟩

theorem outcomes_transport {l : List E} {Z : Annals D.Ω} (a : Same s t) :
    Attains s l Z ↔ Attains t l Z := by
  rw [attains_iff,attains_iff]
  exact ⟨a.transport,a.symm.transport⟩

end PWS.LKStar.Elementary
