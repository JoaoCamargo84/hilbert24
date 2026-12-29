import ProofsWithoutSyntax.LKStarUnitEStepwiseEdge

/-! # The relation between present terms and decorated trees

`Meets` compares a term that may contain one active cut with a tree
state that may contain one active box. Each clause reads the present
term, the present drawings and the pending work. No clause mentions a
later state, a run or a certificate of G8e. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Replace Readout Open Nonliteral)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (package Models Board Scene update_models)

/-! ## Fragments -/

section
variable {E : Type} {α β : Type*} {R : Sign E → α → α → Prop} {S : Sign E → β → β → Prop}
  {k : Sign E} {a b c : α} {u v : List (Sign E)}

/-- Any number of silent moves. -/
abbrev Hush (R : Sign E → α → α → Prop) : α → α → Prop := Relation.ReflTransGen (R .tau)

/-- The answer to one move. A silent move may be answered by nothing.
Any other move is answered by a move of the same name, after silent
moves. -/
inductive Follow (R : Sign E → α → α → Prop) : Sign E → α → α → Prop
  | idle (a : α) : Follow R .tau a a
  | move {k : Sign E} {a b c : α} : Hush R a b → R k b c → Follow R k a c

/-- A finite run with the names of its moves. -/
inductive Trek (R : Sign E → α → α → Prop) : List (Sign E) → α → α → Prop
  | nil (a : α) : Trek R [] a a
  | cons {k : Sign E} {u : List (Sign E)} {a b c : α} : R k a b → Trek R u b c →
      Trek R (k::u) a c

lemma Trek.trans (h : Trek R u a b) (g : Trek R v b c) : Trek R (u ++ v) a c := by
  induction h with
  | nil => exact g
  | cons e _ i => exact .cons e (i g)

lemma Trek.split (h : Trek R (u ++ v) a c) : ∃ b, Trek R u a b ∧ Trek R v b c := by
  induction u generalizing a with
  | nil => exact ⟨_,.nil _,h⟩
  | cons k u i =>
    cases h with
    | cons e g =>
      obtain ⟨b,p,q⟩ := i g
      exact ⟨b,.cons e p,q⟩

lemma Trek.map (f : α → β) (e : ∀ {k a b}, R k a b → S k (f a) (f b)) (h : Trek R u a b) :
    Trek S u (f a) (f b) := by
  induction h with
  | nil => exact .nil _
  | cons g _ i => exact .cons (e g) i

/-- The names that both sides see. -/
def audible (u : List (Sign E)) : List (Sign E) := u.filter (· ≠ .tau)

@[simp] lemma audible_nil : audible ([] : List (Sign E)) = [] := rfl
@[simp] lemma audible_app (u v : List (Sign E)) : audible (u ++ v) = audible u ++ audible v :=
  List.filter_append ..
@[simp] lemma audible_tau (u : List (Sign E)) : audible (.tau::u) = audible u := by
  simp [audible]
lemma audible_cons (k : Sign E) (u : List (Sign E)) :
    audible (k::u) = audible [k] ++ audible u := audible_app [k] u
@[simp] lemma audible_replicate (n : ℕ) : audible (List.replicate n (.tau : Sign E)) = [] := by
  simp [audible]

lemma Hush.trek (h : Hush R a b) : ∃ n, Trek R (List.replicate n .tau) a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,.nil _⟩
  | head e _ i =>
    obtain ⟨n,i⟩ := i
    exact ⟨n+1,.cons e i⟩

lemma Follow.trek (h : Follow R k a b) : ∃ u, Trek R u a b ∧ audible u = audible [k] := by
  cases h with
  | idle => exact ⟨[],.nil _,by simp [audible]⟩
  | move p g =>
    obtain ⟨n,p⟩ := p.trek
    exact ⟨_,p.trans (.cons g (.nil _)),by simp⟩

lemma Follow.quiet (p : Hush R a b) (h : Follow R k b c) : Follow R k a c ∨
    (k = .tau ∧ b = c) := by
  cases h with
  | idle => exact .inr ⟨rfl,rfl⟩
  | move q g => exact .inl (.move (p.trans q) g)
end

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D}
  {P Q : V → Schedule.Book} {Γ Δ Ω Ξ : ASeq} {i j : Addr} {A : Formula} {L M : Seq}
  {xs ys : List Addr} {l : Sign E} {x y : Desk E Γ} {g g' : Scope D} {k : Label}
  {c c' : Ctl} {a b : Code} {wl : Bool}

/-! ## Admissible moves -/

/-- The local check on the syntax. In a literal phase every marked
socket of a present packet is hit. -/
def Desk.vital : Desk E Γ → Prop
  | .rest _ => True
  | .busy k _ c _ => ¬ Nonliteral k.A → Vital c
  | .settle .. => True

/-- The local check on the graph. In a compound phase every present
packet has a hit. -/
def Scope.lively : Scope D → Prop
  | .busy _ _ (.chart _ _ a) => Lively a
  | _ => True

/-- Moves of the strategy whose target passes the check. -/
def Admit (wl : Bool) (l : Sign E) (x y : Desk E Γ) : Prop := (∃ f, Turn wl f l x y) ∧ y.vital

/-- Moves of the graph whose target passes the check. -/
def Allow (wl : Bool) (l : Sign E) (g g' : Scope D) : Prop := Shift wl l g g' ∧ g'.lively

/-! ## The relation -/

/-- The drawing of a proof is the given graph, over the same sequent. -/
def Shows (r : Paper Ω) {Δ : ASeq} (U : Annals Δ) : Prop :=
  ∃ X : Annals Δ, HEq r.cp X ∧ Ω = Δ ∧ X.toData.Iso U.toData

lemma shows_iff {r : Paper Ω} {U : Annals Ω} : Shows r U ↔ r.cp.toData.Iso U.toData :=
  ⟨fun ⟨_,h,_,i⟩ => by cases h; exact i,fun h => ⟨_,.rfl,rfl,h⟩⟩

inductive Meets : Desk E Γ → Scope D → Prop
  /- A scene of G8e. The board is part of the data, so the relation
  holds for the actual proofs at the leaves. -/
  | rest {s : State D} {P : V → Schedule.Book} {x : Term E Γ} : Scene s P x →
      Meets (.rest x) (.rest s)
  /- The edge is named on both sides. The codes print the two leaves. -/
  | aim {s : State D} {P : V → Schedule.Book} {k : Core E} {C : Hole E k.Ω Γ} {a b : Code}
      {h : Fine (.cut k.A k.L k.M a b) k.L k.M} (ha : Free a (k.A::k.L))
      (hb : Free b (k.A.dual::k.M)) : Scene s P (C.fill k.term) →
      Related k.p (k.left.print ha) → Related k.q (k.right.print hb) →
      Meets (.busy k C (.cut k.A k.L k.M a b) h) (.aim s k.edge k.xs k.ys)
  /- A compound phase. The masks list the same sockets as the chart. -/
  | chart {s : State D} {P : V → Schedule.Book} {k : Core E} {C : Hole E k.Ω Γ} {c : Ctl}
      {h : Fine c k.L k.M} {a : Panel} {U W : Mask} : Scene s P (C.fill k.term) →
      Nonliteral k.A → Match c a U W → source U = k.L → source W = k.M →
      Meets (.busy k C c h) (.busy s k.edge (.chart k.xs k.ys a))
  /- A literal phase. The box is wired at the two present components. -/
  | copies {s : State D} {P : V → Schedule.Book} {k : Core E} {C : Hole E k.Ω Γ} {c : Ctl}
      {h : Fine c k.L k.M} {o : Bool} {b : Batch} {r : Finset b.L.Hit} :
      Scene s P (C.fill k.term) →
      Sided (D.port k.edge false) (D.port k.edge true) o (D.A k.edge) (s.side k.edge false)
        (s.side k.edge true) (D.merged s.todo k.edge) b →
      Cast b o k.xs k.ys c r → Meets (.busy k C c h) (.busy s k.edge (.copies b r))
  /- The phase is finished except for the twins. The present proof draws the
  present graph. -/
  | settle {s : State D} {P : V → Schedule.Book} {k : Core E} {C : Hole E k.Ω Γ} {r : Paper k.Ω}
      {U : Annals (D.merged s.todo k.edge)} : Scene s P (C.fill k.term) → Shows r U →
      Meets (.settle k C r) (.busy s k.edge (.graph U))

/-- Entry. Every stable checkpoint of G8e is related. -/
theorem meets_rest {x : Term E Γ} :
    Meets (.rest x) (.rest s) ↔ ∃ P, Scene s P x :=
  ⟨fun h => by cases h with | rest h => exact ⟨_,h⟩,fun ⟨_,h⟩ => .rest h⟩

theorem Meets.vital (h : Meets x g) : x.vital := by
  cases h with
  | rest => trivial
  | aim => exact fun _ => trivial
  | chart _ n => exact fun o => (o n).elim
  | copies _ _ h => exact fun _ => h.vital
  | settle => trivial

theorem Meets.lively (h : Meets x g) : g.lively := by
  cases h with
  | chart _ _ h => exact h.lively
  | _ => trivial

theorem Meets.ready (h : Meets x g) : g.ready := by
  cases h with
  | rest => trivial
  | aim _ _ h | chart h | copies h | settle h => exact (core_at h).mem

/-! ## Boundaries -/

lemma models_seq {n : Node} {p : Paper Γ} (h : Models n (package p)) : n.Γ = Γ := by
  obtain ⟨_,_,_,rfl,_⟩ := update_models h
  rfl

lemma Core.At.enumL {κ : Core E} (h : κ.At s P) :
    Enumerates (s.side κ.edge false).Γ (D.port κ.edge false::κ.xs) := by
  rw [models_seq h.first,← h.i]
  exact κ.left.enum

lemma Core.At.enumR {κ : Core E} (h : κ.At s P) :
    Enumerates (s.side κ.edge true).Γ (D.port κ.edge true::κ.ys) := by
  rw [models_seq h.second,← h.j]
  exact κ.right.enum

lemma Core.At.edge {κ : Core E} (h : κ.At s P) {ha : Free a (κ.A::κ.L)}
    {hb : Free b (κ.A.dual::κ.M)} (u : Related κ.p (κ.left.print ha))
    (v : Related κ.q (κ.right.print hb)) :
    Edge (s.side κ.edge false) (s.side κ.edge true) (D.merged s.todo κ.edge) κ a b := by
  refine ⟨?_,h.first,h.second,ha,hb,u,v⟩
  rw [h.i,h.j,h.A]
  exact s.frame h.mem

/-- The sockets that remain, in the order of the two premises. -/
lemma boundary_out (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (u : Boundary Γ (i::xs) (A::L)) (v : Boundary Δ (j::ys) (A.dual::M)) :
    Boundary Ω (xs ++ ys) (L ++ M) := by
  have e := f.enumerates u.enum v.enum
  have l : xs.map Ω = xs.map Γ := List.map_congr_left fun z m => by
    refine f.left ?_ ((u.enum.2 z).mp (List.mem_cons_of_mem _ m))
    rintro rfl
    exact (List.nodup_cons.mp u.enum.1).1 m
  have r : ys.map Ω = ys.map Δ := List.map_congr_left fun z m => by
    refine f.right ?_ ((v.enum.2 z).mp (List.mem_cons_of_mem _ m))
    rintro rfl
    exact (List.nodup_cons.mp v.enum.1).1 m
  have w : (xs ++ ys).map Ω = (L ++ M).map some := by
    rw [List.map_append,List.map_append,l,r,(List.cons.inj u.map).2,(List.cons.inj v.map).2]
  have n := congrArg List.length w
  rw [List.length_map,List.length_map] at n
  exact ⟨enum_nice o e,n,table_eq e w⟩

/-! ## Lifting an answer inside the box -/

lemma lift_quiet {κ : Core E} {C : Hole E κ.Ω Γ} (n : Nonliteral κ.A) {m : ℕ}
    (h : Quiet Go m c c') (f : Fine c κ.L κ.M) :
    ∃ f', Hush (Admit wl) (.busy κ C c f) (.busy κ C c' f') := by
  induction h with
  | nil => exact ⟨f,.refl⟩
  | cons e _ i =>
    obtain ⟨f',i⟩ := i (e.fine f)
    have t := Turn.work (wl:=wl) κ C f (e.fine f) e
    rw [seen_plain n] at t
    exact ⟨f',i.head (show Admit _ _ _ _ from ⟨⟨_,t⟩,fun o => (o n).elim⟩)⟩

lemma lift_answer {κ : Core E} {C : Hole E κ.Ω Γ} (n : Nonliteral κ.A) {m : ℕ}
    (h : Answer Go k m c c') (f : Fine c κ.L κ.M) :
    ∃ f', Follow (Admit wl) (plain k) (.busy κ C c f) (.busy κ C c' f') := by
  cases h with
  | idle => exact ⟨f,.idle _⟩
  | move q e =>
    obtain ⟨f',q⟩ := lift_quiet (C:=C) n q f
    have t := Turn.work (wl:=wl) κ C f' (e.fine f') e
    rw [seen_plain n] at t
    exact ⟨e.fine f',.move q ⟨⟨_,t⟩,fun o => (o n).elim⟩⟩

/-- A run of a literal phase in which nothing is seen. -/
lemma lift_run {κ : Core E} {C : Hole E κ.Ω Γ} {w : List Label} (h : Run Fair w c c')
    (q : ∀ k ∈ w, (seen κ.A k : Sign E) = .tau) (f : Fine c κ.L κ.M) :
    ∃ f', Hush (Admit wl) (.busy κ C c f) (.busy κ C c' f') := by
  induction h with
  | nil => exact ⟨f,.refl⟩
  | @cons k w _ _ _ e _ i =>
    obtain ⟨f',i⟩ := i (fun k m => q k (List.mem_cons_of_mem _ m)) (e.1.fine f)
    have t := Turn.work (wl:=wl) κ C f (e.1.fine f) e.1
    rw [q k (List.mem_cons_self ..)] at t
    exact ⟨f',i.head (show Admit _ _ _ _ from ⟨⟨_,t⟩,fun _ => e.2⟩)⟩

lemma lift_beats {e : E} {m : ℕ} {a b : Panel} (h : Quiet Beat m a b) {U W : Mask}
    (g : Match c a U W) : Hush (Allow wl) (Scope.busy s e (.chart xs ys a))
      (Scope.busy s e (.chart xs ys b)) := by
  induction h with
  | nil => exact .refl
  | cons e _ i =>
    have g := quiet_keeps e rfl g
    exact (i g).head (show Allow _ _ _ _ from ⟨.beat e,g.lively⟩)

end PWS.LKStar.Units.Structural.Stepwise
