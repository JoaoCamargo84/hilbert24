import ProofsWithoutSyntax.LKStarUnitECompoundFree
import ProofsWithoutSyntax.LKStarUnitETreeWeak

/-! G7e. The unit-free cut trees are recovered in both directions.

A unit-free diagram embeds with the same vertices, edges, occurrence names
and tags. On it the full and the weak calculus have the same steps, and
these are the unit-free ones. The attained classes agree for every order.
The comparison of targets is `omega`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree.Free

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Image (Site Annals JoinOK row joinOK_of_iso)
open PWS.LKStar.Units.Structural.Compound (Target Frame Calculation Lawful Reduce WeakReduce
  full_lawful weak_lawful)
open PWS.LKStar.Units.Structural.Compound.Free (FSeq FAnnals annals_onto reduce_free weak_free
  frame_free target_free join_free some_free)
open PWS.LKStar.Units.Structural.FromFree (seq annals annals_iso_iff site site_path)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.CutTree (tag tag_eq Linked Touch)

/-! ## Calculations extending the unit-free one -/

def Extends (C : Calculation) : Prop :=
  ∀ {Γ Δ Ω : FSeq} {i j : Addr} {A : LKStar.Formula}
    (f : Frame (seq Γ) (seq Δ) (seq Ω) i j (formula A))
    {X : FAnnals Γ} {Y : FAnnals Δ} {Z : FAnnals Ω},
    C f (annals X) (annals Y) (annals Z) ↔
      PWS.LKStar.Compound.Reduce (frame_free.mp f) X Y Z

theorem full_extends : Extends @Reduce := by
  intro _ _ _ _ _ _ f _ _ _; exact reduce_free f

theorem weak_extends : Extends @WeakReduce := by
  intro _ _ _ _ _ _ f _ _ _; exact weak_free f

/-! ## Nodes -/

abbrev FNode := PWS.LKStar.CutTree.Node

def node (n : FNode) : Node :=
  ⟨seq n.Γ,annals n.X,target_free.mpr n.target,(join_free _).mpr n.ok⟩

lemma node_onto {n : Node} {Γ : FSeq} (h : n.Γ = seq Γ) : ∃ m : FNode, m.Γ = Γ ∧ n.Iso (node m) := by
  obtain ⟨Δ,X,a,j⟩ := n
  change Δ = seq Γ at h
  subst Δ
  obtain ⟨Y,e⟩ := annals_onto X
  exact ⟨⟨Γ,Y,target_free.mp a,(join_free _).mp (joinOK_of_iso (iso_symm e) j)⟩,rfl,
    .mk (iso_symm e)⟩

/-- Read a proof over an equal target. -/
def recast {Γ Δ : ASeq} (e : Γ = Δ) (X : Annals Γ) : Annals Δ := e ▸ X

lemma has_cast {Γ Δ : ASeq} (e : Γ = Δ) {n : Node} {X : Annals Γ} (h : n.Has X) :
    n.Has (recast e X) := by subst Δ; exact h

lemma node_has {n : FNode} {Γ : FSeq} {X : FAnnals Γ} (h : n.Has X) : (node n).Has (annals X) := by
  obtain ⟨a,j,rfl⟩ := h
  exact ⟨_,_,rfl⟩

variable {C : Calculation} {i j : Addr} {A : LKStar.Formula}

theorem atCut_free (E : Extends C) {l r n : FNode} :
    AtCut C i j (formula A) (node l) (node r) (node n) ↔
      PWS.LKStar.CutTree.AtCut (@PWS.LKStar.Compound.Reduce) i j A l r n := by
  constructor
  · rintro ⟨f,k⟩
    exact ⟨_,(E (Γ:=l.Γ) (Δ:=r.Γ) (Ω:=n.Γ) f).mp k⟩
  · rintro ⟨f,k⟩
    exact ⟨frame_free.mpr f,(E (Γ:=l.Γ) (Δ:=r.Γ) (Ω:=n.Γ) _).mpr k⟩

/-! ## Diagrams -/

variable {V E : Type}

abbrev FDiagram (V E : Type) := PWS.LKStar.CutTree.Diagram V E

def diagram (D : FDiagram V E) : Diagram V E where
  d := D.d
  tree := D.tree
  Γ v := seq (D.Γ v)
  target v := target_free.mpr (D.target v)
  addr := D.addr
  A e := formula (D.A e)
  first e := some_free.mpr (D.first e)
  second e := by rw [FromFree.dual]; exact some_free.mpr (D.second e)
  distinct := D.distinct

def input {D : FDiagram V E} (p : D.Input) : (diagram D).Input :=
  ⟨fun v => annals (p.X v),fun v => (join_free _).mpr (p.ok v)⟩

theorem input_weak {D : FDiagram V E} (p : D.Input) : (input p).Weak :=
  fun v => Compound.Free.unit_free (p.X v)

variable [Fintype V] {D : FDiagram V E} {R : Finset E} {u v : V}

lemma collect_free (P : V → Prop) : (diagram D).collect R P = seq (D.collect R P) := by
  funext z
  unfold Diagram.collect seq PWS.LKStar.CutTree.Diagram.collect
  by_cases h : ∃ v x, tag v x = z ∧ P v ∧ D.Live R z
  · rw [dite_eq_left h]
    exact dite_eq_left h
  · rw [dite_eq_right h]
    exact dite_eq_right h

lemma scope_free : (diagram D).scope R u = seq (D.scope R u) := collect_free _

/-- The external boundary is the embedding of the unit-free boundary. -/
theorem omega : seq D.Ω = (diagram D).Ω := (collect_free _).symm

/-- An outcome over the unit-free boundary, read over the embedded one. -/
def lift (Z : FAnnals D.Ω) : Annals (diagram D).Ω := recast omega (annals Z)

lemma cast_iso {Γ Δ : ASeq} (e : Γ = Δ) (X Y : Annals Γ) :
    (recast e X).toData.Iso (recast e Y).toData ↔ X.toData.Iso Y.toData := by
  subst Δ; rfl

theorem lift_iso (Z W : FAnnals D.Ω) :
    (lift Z).toData.Iso (lift W).toData ↔ Z.toData.Iso W.toData :=
  (cast_iso omega _ _).trans (annals_iso_iff _ _)

lemma tagged_free (v : V) (Γ : FSeq) :
    tagged v (seq Γ) = seq (PWS.LKStar.CutTree.tagged v Γ) := by
  funext z
  change (if h : ∃ x, tag v x = z then (Γ h.choose).map formula else none) =
    (if h : ∃ x, tag v x = z then Γ h.choose else none).map formula
  by_cases h : ∃ x, tag v x = z
  · rw [dite_eq_left h,dite_eq_left h]
  · rw [dite_eq_right h,dite_eq_right h]; rfl

/-! ## States -/

abbrev FState (D : FDiagram V E) := PWS.LKStar.CutTree.State D

def state (s : FState D) : State (diagram D) where
  todo := s.todo
  node v := node (s.node v)
  same h := congrArg node (s.same h)
  owns v := by
    change seq (s.node v).Γ = _
    rw [s.owns,scope_free]

lemma iso_over {m n : Node} (e : m.Γ = n.Γ) (f : m.X.W ≃ n.X.W)
    (a : ∀ x y, m.X.C.Adj x y ↔ n.X.C.Adj (f x) (f y))
    (c : ∀ x y, m.X.colouring.r x y ↔ n.X.colouring.r (f x) (f y))
    (s : ∀ x, (n.X.h (f x)).z = (m.X.h x).z ∧ (n.X.h (f x)).path = (m.X.h x).path) :
    m.Iso n := by
  obtain ⟨Γ,X,p,j⟩ := m
  obtain ⟨Δ,Y,q,k⟩ := n
  change Γ = Δ at e
  subst Δ
  exact .mk ⟨f,a,c,fun x => Site.unique (s x).1 (s x).2⟩

variable [Fintype E]

/-- Freshening commutes with the embedding. -/
theorem start_free (p : D.Input) :
    Same (start (input p)) (state (PWS.LKStar.CutTree.start p)) := by
  refine ⟨rfl,fun v => iso_over (tagged_free v _) (Equiv.refl _) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) fun x => ⟨rfl,?_⟩⟩
  exact (site_path _).trans (site_path (u:=(p.X v).h x)).symm

omit [Fintype E] in
theorem step_up (E' : Extends C) {s t : FState D} {e : E} (h : PWS.LKStar.CutTree.Step s e t) :
    Move C (state s) e (state t) :=
  ⟨h.pending,h.erase,(atCut_free E').mpr h.result,fun v n => congrArg node (h.off v n)⟩

omit [Fintype E] in
theorem step_down (K : Lawful C) (E' : Extends C) {s : FState D} {S T : State (diagram D)} {e : E}
    (h : Move C S e T) (a : Same S (state s)) :
    ∃ t, PWS.LKStar.CutTree.Step s e t ∧ Same T (state t) := by
  obtain ⟨U,h,b,_⟩ := lift_step K a h
  have g : (U.side e false).Γ = seq (D.merged s.todo e) := by
    change (U.node (D.d e false)).Γ = _
    rw [U.owns,h.erase]
    exact scope_free
  obtain ⟨m,q,i⟩ := node_onto g
  have r : PWS.LKStar.CutTree.AtCut (@PWS.LKStar.Compound.Reduce) (D.port e false)
      (D.port e true) (D.A e) (s.side e false) (s.side e true) m :=
    (atCut_free E').mp ((atCut_congr K (Node.Iso.refl _) (Node.Iso.refl _) i).mp h.result)
  let t := s.install e m q
  have k : PWS.LKStar.CutTree.Step s e t := PWS.LKStar.CutTree.install_move h.pending q r
  have w : t.side e false = m := s.installed e m q
  refine ⟨t,k,b.names.trans (h.erase.trans k.erase.symm),fun v => ?_⟩
  have c := b.iso v
  by_cases p : Touch D.d s.todo e v
  · have z : U.node v = U.side e false := h.merged p
    change (T.node v).Iso (node (t.node v))
    rw [z] at c
    rw [k.merged p,w]
    exact c.trans i
  · have z : U.node v = node (s.node v) := h.off v p
    change (T.node v).Iso (node (t.node v))
    rw [z] at c
    rwa [k.off v p]

omit [Fintype E] in
theorem run_up (E' : Extends C) {s t : FState D} {l : List E}
    (h : PWS.LKStar.CutTree.Run s l t) : Steps C (state s) l (state t) := by
  induction h with
  | nil => exact .nil _
  | cons k _ ih => exact .cons (step_up E' k) ih

omit [Fintype E] in
theorem run_down (K : Lawful C) (E' : Extends C) {S T : State (diagram D)} {l : List E}
    (h : Steps C S l T) : ∀ {s : FState D}, Same S (state s) →
    ∃ t, PWS.LKStar.CutTree.Run s l t ∧ Same T (state t) := by
  induction h with
  | nil => exact fun a => ⟨_,.nil _,a⟩
  | cons k _ ih =>
    intro s a
    obtain ⟨t,p,b⟩ := step_down K E' k a
    obtain ⟨u,q,c⟩ := ih b
    exact ⟨u,.cons p q,c⟩

omit [Fintype E] in
lemma final_up {t : FState D} {Z : FAnnals D.Ω} (h : PWS.LKStar.CutTree.Final t Z) :
    Final (state t) (lift Z) :=
  ⟨h.1,fun v => has_cast omega (node_has (h.2 v))⟩

/-- Every outcome on the embedded diagram is a unit-free one, and all of
those occur, in each order separately. -/
theorem outcomes_free (K : Lawful C) (E' : Extends C) (p : D.Input) (l : List E)
    (W : Annals (diagram D).Ω) :
    Attains C (start (input p)) l W ↔
      ∃ Z, PWS.LKStar.CutTree.Attains (PWS.LKStar.CutTree.start p) l Z ∧
        (lift Z).toData.Iso W.toData := by
  constructor
  · rintro ⟨X,⟨T,r,f⟩,i⟩
    obtain ⟨t,q,a⟩ := run_down K E' r (start_free p)
    obtain ⟨Z,g⟩ := PWS.LKStar.CutTree.State.final (a.names.symm.trans f.1 : t.todo = ∅)
    obtain ⟨Y,h,k⟩ := a.final f
    obtain rfl := h.unique (final_up g)
    exact ⟨Z,⟨Z,⟨t,q,g⟩,iso_refl _⟩,iso_trans (iso_symm k) i⟩
  · rintro ⟨Z,⟨X,⟨t,r,f⟩,i⟩,j⟩
    have a : Attains C (state (PWS.LKStar.CutTree.start p)) l W :=
      ⟨lift X,⟨_,run_up E' r,final_up f⟩,iso_trans ((lift_iso _ _).mpr i) j⟩
    exact (start_free p).symm.transport K a

theorem attains_free (K : Lawful C) (E' : Extends C) (p : D.Input) (l : List E)
    (Z : FAnnals D.Ω) :
    Attains C (start (input p)) l (lift Z) ↔
      PWS.LKStar.CutTree.Attains (PWS.LKStar.CutTree.start p) l Z := by
  rw [outcomes_free K E']
  constructor
  · rintro ⟨X,⟨Y,o,i⟩,j⟩
    exact ⟨Y,o,iso_trans i ((lift_iso _ _).mp j)⟩
  · exact fun h => ⟨Z,h,iso_refl _⟩

/-- The two calculi agree on every embedded diagram. -/
theorem calculi_agree (p : D.Input) (l : List E) (W : Annals (diagram D).Ω) :
    Attains @WeakReduce (start (input p)) l W ↔ Attains @Reduce (start (input p)) l W :=
  (outcomes_free weak_lawful weak_extends p l W).trans
    (outcomes_free full_lawful full_extends p l W).symm

end PWS.LKStar.Units.Structural.CutTree.Free
