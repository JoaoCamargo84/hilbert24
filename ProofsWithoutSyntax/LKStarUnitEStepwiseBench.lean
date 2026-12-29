import ProofsWithoutSyntax.LKStarUnitEStepwiseScope
import ProofsWithoutSyntax.LKStarUnitEGentzenReplay

/-! # The checkpoint around an active cut

A scene of G8e assigns one actual proof to every component. This
module reads the active cut from a scene and installs a new proof
there. The two updates are an equation on one leaf and the return of
a finished body. Neither uses a certificate for the phase. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing Drop Plain)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.CutTree (State Diagram Node)
open PWS.LKStar.CutTree (Touch Linked)
open PWS.LKStar.Units.Structural.Elementary (Replace)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (package Models Board Scene Placed CoversBlocks Thin weightAt
  ContainsBoth update_models weightAt_app weightAt_mem same_residual advance)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D} {e : E} {P Q : V → Schedule.Book}
  {vs ws : List V} {Ξ Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {v w : V}

/-! ## Reading the active cut -/

lemma placed_hole (C : Hole E Ξ Γ) {x : Term E Ξ} (h : Placed D P (C.fill x) vs) :
    ∃ ws, Placed D P x ws := by
  induction C generalizing vs with
  | here => exact ⟨_,h⟩
  | left e f o C q i => cases h with | join _ _ _ a _ => exact i a
  | right e f o p C i => cases h with | join _ _ _ _ a => exact i a

/-- What a scene says about the cut in the hole. -/
structure Core.At (k : Core E) (s : State D) (P : V → Schedule.Book) : Prop where
  i : k.i = D.port k.edge false
  j : k.j = D.port k.edge true
  A : k.A = D.A k.edge
  mem : k.edge ∈ s.todo
  p : P (D.d k.edge false) = package k.p
  q : P (D.d k.edge true) = package k.q
  first : Models (s.side k.edge false) (package k.p)
  second : Models (s.side k.edge true) (package k.q)
  out : k.Ω = D.merged s.todo k.edge

lemma term_at {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω} {p : Paper Γ} {q : Paper Δ}
    (b : Board s P) (h : Placed D P (.cut e f o (.leaf p) (.leaf q)) vs) :
    i = D.port e false ∧ j = D.port e true ∧ A = D.A e ∧ e ∈ s.todo ∧
      P (D.d e false) = package p ∧ P (D.d e true) = package q ∧ Ω = D.merged s.todo e := by
  cases h with
  | join _ _ _ a c =>
    cases a with
    | leaf v a =>
      cases c with
      | leaf w c =>
        have l := b.locate a f.first
        have r := b.locate c f.second
        have a' := (b.same l).symm.trans a
        have c' := (b.same r).symm.trans c
        have m : e ∈ s.todo := by
          have g := f.first
          rw [b.owns a] at g
          exact (CutTree.Diagram.scope_at.mp g).2.1 e false rfl
        have u := D.frame m
        rw [← b.owns a',← b.owns c'] at u
        exact ⟨rfl,rfl,rfl,m,a',c',same_residual f u⟩

theorem core_at {k : Core E} {C : Hole E k.Ω Γ} (h : Scene s P (C.fill k.term)) :
    k.At s P := by
  obtain ⟨_,g,_⟩ := h.leaves
  obtain ⟨_,g⟩ := placed_hole C g
  obtain ⟨a,b,c,m,p,q,o⟩ := term_at h.board g
  exact ⟨a,b,c,m,p,q,p ▸ h.board.models _,q ▸ h.board.models _,o⟩

/-! ## Changing the proofs of some components -/

/-- A subterm is replaced and the proofs change on the components in T.
The subterm covers all of them, so its context covers none. -/
def Follows (s t : State D) (P Q : V → Schedule.Book) (T : V → Prop) (x y : Term E Ξ) : Prop :=
  ∀ vs, Placed D P x vs → Thin s vs → ∃ ws, Placed D Q y ws ∧
    weightAt t ws = weightAt s vs ∧ ∀ v, T v → 0 < weightAt s vs v

lemma placed_away {T : V → Prop} {n : Schedule.Book} {x : Term E Γ} (h : Placed D P x vs)
    (a : ∀ v ∈ vs, ¬ T v) : Placed D (fun v => if T v then n else P v) x vs := by
  induction h with
  | leaf v g => exact .leaf v (by rw [ite_eq_right (a v (by simp)),g])
  | join d f o _ _ i j =>
    exact .join d f o (i fun v m => a v (List.mem_append_left _ m))
      (j fun v m => a v (List.mem_append_right _ m))

lemma thin_apart {T : V → Prop} (h : Thin s (vs ++ ws)) (k : ∀ v, T v → 0 < weightAt s vs v) :
    ∀ v ∈ ws, ¬ T v := by
  intro v m w
  have a := h v
  rw [weightAt_app] at a
  have i := k v w
  have j := weightAt_mem s m
  omega

theorem Follows.fill {T : V → Prop} {n : Schedule.Book} {x y : Term E Ξ}
    (off : ∀ vs, (∀ v ∈ vs, ¬ T v) → weightAt t vs = weightAt s vs)
    (h : Follows s t P (fun v => if T v then n else P v) T x y) (C : Hole E Ξ Γ) :
    Follows s t P (fun v => if T v then n else P v) T (C.fill x) (C.fill y) := by
  induction C with
  | here => exact h
  | left e f o C q i =>
    intro vs g d
    cases g with
    | join _ f o l r =>
      obtain ⟨ws,p,w,k⟩ := i _ l d.left
      have b := thin_apart d k
      refine ⟨_,.join _ f o p (placed_away r b),?_,fun v a => ?_⟩
      · funext v; rw [weightAt_app,weightAt_app,w,off _ b]
      · rw [weightAt_app]; exact Nat.add_pos_left (k v a) _
  | right e f o p C i =>
    intro vs g d
    cases g with
    | join _ f o l r =>
      obtain ⟨ws,p,w,k⟩ := i _ r d.right
      have b := thin_apart d.swap k
      refine ⟨_,.join _ f o (placed_away l b) p,?_,fun v a => ?_⟩
      · funext v; rw [weightAt_app,weightAt_app,w,off _ b]
      · rw [weightAt_app]; exact Nat.add_pos_right _ (k v a)

lemma Follows.scene {T : V → Prop} {x y : Term E Γ} (h : Follows s t P Q T x y)
    (a : Scene s P x) (b : Board t Q) : Scene t Q y := by
  obtain ⟨vs,g,d⟩ := a.leaves
  obtain ⟨ws,p,w,_⟩ := h vs g fun v => (d v).le
  exact ⟨b,ws,p,fun v => (congrFun w v).trans (d v)⟩

/-! ## The return of a finished body -/

lemma weight_names {t' : State D} (h : t.todo = t'.todo) (vs : List V) :
    weightAt t vs = weightAt t' vs := by
  unfold weightAt; rw [h]

lemma replace_board (h : Replace s e t) (b : Board s P) {n : Schedule.Book}
    (g : Models (t.side e false) n) :
    Board t (fun v => if Touch D.d s.todo e v then n else P v) := by
  constructor
  · intro v
    by_cases a : Touch D.d s.todo e v
    · rw [h.merged a,ite_eq_left a]; exact g
    · rw [h.off v a,ite_eq_right a]; exact b.models v
  intro v w a
  rw [h.names] at a
  rcases PWS.LKStar.CutTree.merge_iff.mp a with j|⟨l,r⟩
  · have m : Touch D.d s.todo e v ↔ Touch D.d s.todo e w :=
      ⟨fun g => g.along j,fun g => g.along j.symm⟩
    simp only [m,b.same j]
  · simp [l,r]

lemma cut_follows {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω} {p : Paper Γ} {q : Paper Δ}
    {u : State D} (a : Board s P) {wl : Bool}
    (c : CutTree.Move (Elementary.rule wl) s e u) (n : t.todo = u.todo) (r : Paper Ω) :
    Follows s t P (fun v => if Touch D.d s.todo e v then package r else P v)
      (Touch D.d s.todo e) (.cut e f o (.leaf p) (.leaf q)) (.leaf r) := by
  intro vs g _
  cases g with
  | join _ _ _ l m =>
    cases l with
    | leaf v l =>
      cases m with
      | leaf w m =>
        obtain ⟨y,z⟩ := Schedule.weightAt_pair c (a.locate l f.first) (a.locate m f.second)
        exact ⟨_,.leaf _ (ite_eq_left (Touch.left _ _ _)),(weight_names n _).trans y,z⟩

/-- A new proof is installed on the merged component. Every other leaf
is the same proof as before. -/
theorem scene_return {k : Core E} {C : Hole E k.Ω Γ} (a : Scene s P (C.fill k.term))
    (h : Replace s k.edge t) (r : Paper k.Ω) (g : Models (t.side k.edge false) (package r)) :
    Scene t (fun v => if Touch D.d s.todo k.edge v then package r else P v)
      (C.fill (.leaf r)) := by
  have c := core_at a
  obtain ⟨u,_,_,_,o⟩ := advance false a.board c.mem
  have n : t.todo = u.todo := h.names.trans o.erase.symm
  refine Follows.scene (T:=Touch D.d s.todo k.edge)
    (Follows.fill ?_ (cut_follows a.board o n r) C) a (replace_board h a.board g)
  intro vs b
  rw [weight_names n]
  exact Schedule.weightAt_off o b

/-! ## An equation on one leaf -/

/-- Two components with the same proof are one component. -/
lemma one_owner {p : Paper Γ} (b : Board s P) (h : P v = package p) (g : P w = package p) :
    Linked D.d s.todo v w := by
  obtain ⟨x⟩ := p.cp.isCograph.1
  let y := p.cp.h x
  have k : Γ y.z ≠ none := Option.ne_none_iff_exists'.mpr ⟨_,y.live⟩
  apply CutTree.Diagram.scope_disjoint (z:=y.z)
  · rwa [← b.owns h]
  · rwa [← b.owns g]

lemma models_change {n : Node} {p q : Paper Γ} (h : Models n (package p)) (e : Related p q) :
    Models n (package q) := by
  obtain ⟨_,X,_,rfl,i⟩ := update_models h
  exact ⟨q,rfl,iso_trans (iso_symm (related_iff.mp e)) i⟩

theorem scene_equation {C : Hole E Ξ Γ} {p q : Paper Ξ} (e : Related p q)
    (a : Scene s P (C.fill (.leaf p))) :
    Scene s (fun v => if P v = package p then package q else P v) (C.fill (.leaf q)) := by
  refine Follows.scene (T:=fun v => P v = package p) (Follows.fill (fun _ _ => rfl) ?_ C) a
    ⟨fun v => ?_,fun {v w} l => ?_⟩
  · intro vs g d
    cases g with
    | leaf v g =>
      refine ⟨_,.leaf v (ite_eq_left g),rfl,fun w h => ?_⟩
      have l := one_owner a.board h g
      simp [weightAt,Schedule.tally,l]
  · split
    next h => exact models_change (h ▸ a.board.models v) e
    next => exact a.board.models v
  · simp only [a.board.same l]

end PWS.LKStar.Units.Structural.Stepwise
