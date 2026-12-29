import ProofsWithoutSyntax.LKStarUnitEStepwiseNames
import ProofsWithoutSyntax.LKStarUnitEGentzenAccurate

/-! # Integrity in the middle of a phase

A related panel has checked parts but is not one Annals graph. Every
operand, packet row, stored receiver and finished part is a nonempty
Annals graph over its own ordered sockets. A damaged tensor loses its
wires one at a time. The syntax has already returned there and waits.
Between two deletions the drawing may have a conjunction with one empty
half. Then it is the drawing of no row at all. The fragment that is
left may also be empty. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Fresh SimpleRow Reads Forced eraseWire)

/-! ## Drawings of slots -/

section
variable {X Y : LGraph ℕ} {f : X.V → LKStar.Path} {j : Y.V → LKStar.Path} {g k : Graph ℕ}

/-- Every vertex sits at a leaf of the formula and every edge of the
formula lifts. No label and no colour is read. -/
def Leafed (g : Graph ℕ) (X : LGraph ℕ) (f : X.V → LKStar.Path) : Prop :=
  (∀ u s, (u,s) ∈ g.vertices → ∃ a, f a = s) ∧ g.Lifts X f

lemma Leafed.avoid (h : Leafed g X f) (o : g.Active) (b : X.V) :
    ∃ v c, (v,f c) ∈ g.vertices ∧ ¬ X.G.Adj c b := by
  obtain ⟨u,hu⟩ := o
  obtain ⟨s,hs⟩ := mem_support.mp hu
  obtain ⟨a,rfl⟩ := h.1 _ _ hs
  by_cases e : X.G.Adj a b
  · obtain ⟨v,c,hc,_,h⟩ := h.2 hs b e
    exact ⟨v,c,hc,h⟩
  · exact ⟨u,a,hs,e⟩

lemma Leafed.fork {b : Bool} (hg : Leafed g X f) (hk : Leafed k Y j)
    (o : b = true → g.Active ∧ k.Active) :
    Leafed (Graph.fork b g k) (connect b X Y) (splitPath f j) := by
  constructor
  · intro u s h
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨⟨x,p⟩,hp,e⟩ := Multiset.mem_map.mp h
      cases e
      obtain ⟨a,rfl⟩ := hg.1 _ _ hp
      exact ⟨.inl a,rfl⟩
    · obtain ⟨⟨x,p⟩,hp,e⟩ := Multiset.mem_map.mp h
      cases e
      obtain ⟨a,rfl⟩ := hk.1 _ _ hp
      exact ⟨.inr a,rfl⟩
  · rintro u (a | a) ha (c | c) e
    · obtain ⟨v,w,hw,hv,h⟩ := hg.2 (left_record.mp ha) c (inl_adj.mp e)
      exact ⟨v,.inl w,left_record.mpr hw,by
        simp only [Linked,Graph.fork,Multiset.mem_add] at hv ⊢; tauto,fun z => h (inl_adj.mp z)⟩
    · obtain rfl := cross_adj.mp e
      obtain ⟨v,w,hw,h⟩ := hk.avoid (o rfl).2 c
      exact ⟨v,.inr w,right_record.mpr hw,Or.inl (across
        (mem_support.mpr ⟨_,left_record.mp ha⟩) (mem_support.mpr ⟨_,hw⟩)),h⟩
    · obtain rfl := cross_adj.mp e.symm
      obtain ⟨v,w,hw,h⟩ := hg.avoid (o rfl).1 c
      exact ⟨v,.inl w,left_record.mpr hw,Or.inr (across
        (mem_support.mpr ⟨_,hw⟩) (mem_support.mpr ⟨_,right_record.mp ha⟩)),h⟩
    · obtain ⟨v,w,hw,hv,h⟩ := hk.2 (right_record.mp ha) c (inr_adj.mp e)
      exact ⟨v,.inr w,right_record.mpr hw,by
        simp only [Linked,Graph.fork,Multiset.mem_add] at hv ⊢; tauto,fun z => h (inr_adj.mp z)⟩

lemma Leafed.collect {α : Type} {s : Multiset α} {h : α → Graph ℕ}
    (p : ∀ t ∈ s, Leafed (h t) X f) : Leafed (Graph.collect s h) X f := by
  constructor
  · intro u r m
    obtain ⟨t,o,m⟩ := Multiset.mem_bind.mp m
    exact (p t o).1 _ _ m
  · intro u a m b e
    obtain ⟨t,o,m⟩ := Multiset.mem_bind.mp m
    obtain ⟨v,c,q,l,n⟩ := (p t o).2 m b e
    exact ⟨v,c,Multiset.mem_bind.mpr ⟨t,o,q⟩,
      l.imp (fun l => Multiset.mem_bind.mpr ⟨t,o,l⟩) (fun l => Multiset.mem_bind.mpr ⟨t,o,l⟩),n⟩

lemma leafed_empty : Leafed Graph.empty X f :=
  ⟨fun _ _ h => absurd h (Multiset.notMem_zero _),empty_lifts⟩

theorem leafed_tree (A : Formula) (t : Tree ℕ A) :
    Leafed (extract A t) (Weak.FG A) (fmPath A) := by
  induction A with
  | bot => exact t.elim
  | top =>
    refine ⟨fun u s m => ?_,Weak.skew_top _⟩
    obtain ⟨_,_,m⟩ := Multiset.mem_bind.mp m
    exact ⟨(Weak.leaf_nonempty top).some,(Prod.mk.inj (Multiset.mem_singleton.mp m)).2.symm⟩
  | lit a b =>
    refine ⟨fun u s m => ?_,Weak.skew_lit a b _⟩
    obtain ⟨_,_,m⟩ := Multiset.mem_bind.mp m
    exact ⟨(Weak.leaf_nonempty (lit a b)).some,(Prod.mk.inj (Multiset.mem_singleton.mp m)).2.symm⟩
  | conj A B i k =>
    exact Leafed.collect fun w _ =>
      (i w.1).fork (b:=true) (k w.2) fun _ => ⟨extract_nonempty _ _,extract_nonempty _ _⟩
  | disj A B i k =>
    cases t with
    | left a => exact (i a).fork (b:=false) leafed_empty (fun e => by cases e)
    | right b => exact leafed_empty.fork (b:=false) (k b) (fun e => by cases e)
    | both a b => exact (i a).fork (b:=false) (k b) (fun e => by cases e)

end

variable {x y z : Slot} {l m p k : Rows} {K : Set ℕ} {c c' : Ctl} {a b : Panel} {r : Code}
  {U V S T : Mask} {j : Label}

/-- The row with the wires outside K hidden, slot by slot. -/
def Shown (K : Set ℕ) (l m : Rows) : Prop :=
  List.Forall₂ (fun x y => y.ty = x.ty ∧ y.draw = keep K x.draw) l m

/-- A partial drawing is the drawing of a row exactly when each
conjunction that still has a wire has one in both halves. -/
theorem shown_iff (ac : ∀ x ∈ l, Accurate x) :
    (∃ m, Shown K l m) ↔ ∀ x ∈ l, Balanced K x := by
  constructor
  · rintro ⟨m,h⟩
    induction h with
    | nil => intro _ m; cases m
    | @cons x y l m e _ i =>
      obtain ⟨u,v⟩ := List.forall_mem_cons.mp ac
      refine List.forall_mem_cons.mpr ⟨(u K).mp ?_,i v⟩
      rw [← e.1,← e.2]
      cases y with
      | gap => exact empty_lifts
      | hit a => exact (leafed_tree a.1 a.2).2
  · intro h
    obtain ⟨m,h⟩ := slices_exist h
    exact ⟨m,h.imp fun _ _ t => t.spec⟩

/-! ## The checked parts of a panel -/

/-- What is checked at every intermediate panel. Nothing is said about
the panel as one drawing. -/
inductive Solid : Panel → Prop
  | book {a : Panel} {p k : Rows} : Book a → Reads a p k → Sound (p ++ k) → Solid a
  | cut {n : ℕ} {x y : Slot} {l m : Rows} : Sound (x::l) → Sound (y::m) →
      Solid (.cut n x l y m)
  | send {n : ℕ} {A : Formula} {z : Slot} {f : Rows} {w : Marks} : Sound (input w) →
      Sound (z::f) → Solid (.send n A z f w)
  | one {o : Link} {a : Panel} :
      (∀ r n L D M E y m, o = .wait r n L D M E y m → Sound (y::m)) → Solid a → Solid (.one o a)
  | two {o : Branch} {a b : Panel} : (∀ n z f, o = .fire n z f → Sound (z::f)) → Solid a →
      Solid b → Solid (.two o a b)

/-- Each part of a related panel is a nonempty Annals graph over its
own list of sockets, up to private names. -/
theorem Match.solid (h : Match c a U V) : Solid a := by
  induction h with
  | done o r t => exact .book o r t.sound
  | cut p q => exact .cut p.sound q.sound
  | send p _ _ q => exact .send p.sound q.sound
  | wait _ _ _ _ q _ _ _ _ i =>
    refine .one ?_ i
    intro r n L D M E y m e
    cases e
    exact q.sound
  | fire _ _ _ _ _ q _ _ _ _ _ i j =>
    refine .two ?_ i j
    intro n z f e
    cases e
    exact q.sound
  | mix _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ i j => exact .two (fun _ _ _ e => by cases e) i j
  | _ => exact .one (fun _ _ _ _ _ _ _ _ e => by cases e) (by assumption)

/-! ## Where a deletion can take place -/

/-- One panel occurs inside another. -/
inductive Inner (b : Panel) : Panel → Prop
  | here : Inner b b
  | one {o : Link} {a : Panel} : Inner b a → Inner b (.one o a)
  | left {o : Branch} {a c : Panel} : Inner b a → Inner b (.two o a c)
  | right {o : Branch} {a c : Panel} : Inner b c → Inner b (.two o a c)

lemma Book.inner (o : Book a) (h : Inner b a) : Book b := by
  induction h with
  | here => exact o
  | one _ i => exact i o.2
  | left | right => exact o.elim

/-- A deletion takes place where the syntax has already returned. It
lacks finitely many wires and none that has to survive. -/
theorem Match.damaged (h : Match c a U V) (e : Inner (.loss x l K) a) :
    ∃ F G S T r b, Around F G S T U V ∧ c = F (.done r) ∧ a = G b ∧ Match (.done r) b S T ∧
      Inner (.loss x l K) b ∧ SimpleRow l ∧ Kᶜ.Finite ∧ survivor x l ⊆ K := by
  induction h with
  | done o r t u v =>
    exact ⟨_,_,_,_,_,_,.here,rfl,rfl,.done o r t u v,e,o.inner e⟩
  | cut | send => cases e
  | ex s t n w _ i =>
    cases e with
    | one e => obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e; exact ⟨_,_,_,_,_,_,.ex s t n w Z,rfl,rfl,h⟩
  | wk s _ i =>
    subst s
    cases e with
    | one e => obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e; exact ⟨_,_,_,_,_,_,.wk Z,rfl,rfl,h⟩
  | par s _ i =>
    subst s
    cases e with
    | one e => obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e; exact ⟨_,_,_,_,_,_,.par Z,rfl,rfl,h⟩
  | ctr s _ i =>
    subst s
    cases e with
    | one e => obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e; exact ⟨_,_,_,_,_,_,.ctr Z,rfl,rfl,h⟩
  | mix s t u v g g' i i' =>
    subst s t u v
    cases e with
    | left e =>
      obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e; exact ⟨_,_,_,_,_,_,.mixL Z g',rfl,rfl,h⟩
    | right e =>
      obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i' e; exact ⟨_,_,_,_,_,_,.mixR g Z,rfl,rfl,h⟩
  | tensor s t u v g g' i i' =>
    subst s t u v
    cases e with
    | left e =>
      obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e; exact ⟨_,_,_,_,_,_,.tensorL Z g',rfl,rfl,h⟩
    | right e =>
      obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i' e; exact ⟨_,_,_,_,_,_,.tensorR g Z,rfl,rfl,h⟩
  | fire s t u v w q q' n t' g g' i i' =>
    subst s t u v w
    cases e with
    | left e =>
      obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e
      exact ⟨_,_,_,_,_,_,.fireL q q' n t' Z g',rfl,rfl,h⟩
    | right e =>
      obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i' e
      exact ⟨_,_,_,_,_,_,.fireR q q' n t' g Z,rfl,rfl,h⟩
  | turn s t _ i =>
    subst s t
    cases e with
    | one e => obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e; exact ⟨_,_,_,_,_,_,.turn Z,rfl,rfl,h⟩
  | wait s t u v q q' n w _ i =>
    subst s t u v
    cases e with
    | one e =>
      obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e
      exact ⟨_,_,_,_,_,_,.wait q q' n w Z,rfl,rfl,h⟩
  | «seal» s t u v _ i =>
    subst s t u v
    cases e with
    | one e => obtain ⟨F,G,S,T,r,b,Z,rfl,rfl,h⟩ := i e; exact ⟨_,_,_,_,_,_,.seal Z,rfl,rfl,h⟩

/-- Every silent move inside, in particular each deletion, keeps the
state, the masks and the relation. -/
theorem Around.silent {F : Ctl → Ctl} {G : Panel → Panel} (Z : Around F G S T U V)
    (h : Match c a S T) (g : Beat .silent a b) :
    Beat .silent (G a) (G b) ∧ Match (F c) (G b) U V := ⟨Z.beat g,Z.fill (quiet_keeps g rfl h)⟩

/-- The deletion can stop exactly when the head is blank and the other
sockets are again drawn as a row. Before that the panel has a drawing
that no row has, or a head that still has to go. -/
theorem settled_iff (s : Sound (x::l)) :
    (∀ i, ¬ Forced x l K i) ↔ ¬ touches K x.draw ∧ ∃ m, Shown K l m := by
  rw [shown_iff fun y m => accurate_row s y (List.mem_cons_of_mem _ m)]
  refine ⟨fun h => Elementary.settled h,fun h i f => ?_⟩
  exact (f.safe subset_rfl h f.live).2 rfl

/-! ## An example -/

namespace Faded

open PWS.LKStar.Units.Structural.Compound.Examples

/-- The damaged side. Its head is the port and the wire 0 also occurs
in a conjunction whose other half has the wire 1. -/
def side : Rows := [PQ 0 1,qn 1]

/-- The other side survives. Its own port was blank. -/
def rest' : Rows := [pp 2,pn 2]

/-- The first conjunct of the damaged tensor. -/
def A : Formula := lit 7 true

def panel (K : Set ℕ) : Panel := .one (.dropL A rest' P.dual) (.loss (pn 0) side K)

/-- The syntax returned before the first deletion. -/
def code : Code := .wk (conj A P.dual) (Code.fill 2 (ctx side) (.ax 0))

def first : Set ℕ := eraseWire Set.univ 0
def second : Set ℕ := eraseWire first 1

lemma touches_atom {K : Set ℕ} {a i : ℕ} {b : Bool} :
    touches K (graph (atom a b i)) ↔ i ∈ K := by
  rw [graph_atom]
  constructor
  · rintro ⟨u,m⟩
    obtain ⟨m,k⟩ := keep_token.mp m
    obtain rfl := Multiset.mem_singleton.mp m
    exact k
  · exact fun k => ⟨(i,b),keep_token.mpr ⟨Multiset.mem_singleton_self _,k⟩⟩

lemma balanced_atom {K : Set ℕ} {a i : ℕ} {b : Bool} :
    Balanced K (hit (atom a b i)) := fun _ h => by cases h

lemma balanced_pq {K : Set ℕ} {i j : ℕ} : Balanced K (PQ i j) ↔ (i ∈ K ↔ j ∈ K) := by
  rw [balanced_and,touches_atom,touches_atom]
  exact ⟨fun h => h.2.2,fun h => ⟨balanced_atom,balanced_atom,h⟩⟩

lemma whole : Sound (pn 0::side) :=
  (pq_sound 0 1 (by decide)).perm (.swap ..)

lemma in_first {i : ℕ} : i ∈ first ↔ i ≠ 0 := by simp [first,eraseWire]
lemma in_second {i : ℕ} : i ∈ second ↔ i ≠ 0 ∧ i ≠ 1 := by simp [second,eraseWire,in_first]

lemma forced_first : Forced (pn 0) side Set.univ 0 :=
  .port (u:=(0,true)) (by
    rw [show (pn 0).draw = point 0 true from graph_atom ..]
    exact Multiset.mem_singleton_self _) trivial

lemma forced_second : Forced (pn 0) side first 1 := by
  refine .right (y:=PQ 0 1) (p:=(graph (atom 0 false 0),graph (atom 1 false 1)))
    (u:=(1,false)) (List.mem_cons_self ..) ?_ ?_ (in_first.mpr one_ne_zero) ?_
  · rw [need_tensor]; exact .inl (.inl rfl)
  · change (1,false) ∈ (graph (atom 1 false 1)).support
    rw [graph_atom]; exact Multiset.mem_singleton_self _
  · rw [touches_atom,in_first]; exact fun h => h rfl

lemma away : ClosedAway (pn 0) side second := by
  constructor
  · change ¬ touches second (graph (atom 0 true 0))
    rw [touches_atom,in_second]
    exact fun h => h.1 rfl
  · intro y m
    rcases List.mem_cons.mp m with rfl | m
    · rw [balanced_pq,in_second,in_second]; simp
    · obtain rfl := List.mem_singleton.mp m
      exact balanced_atom

/-- Both wires have to go. -/
lemma kept : survivor (pn 0) side = second := by
  have g := survivor_greatest (pn 0) side
  refine Set.Subset.antisymm ?_ (g.2 _ away)
  exact forced_second.safe (forced_first.safe (Set.subset_univ _) g.1) g.1

lemma fragment : Prune (pn 0) side (blanks (ctx side)) := by
  unfold Prune
  rw [kept]
  have a (i : ℕ) (n : Bool) (b : Bool) (h : i ∉ second) (q : ℕ) :
      Slice second (hit (atom q b i)) (gap (lit q b)) := by
    have := Slice.lit (K:=second) q b i
    rwa [ite_eq_right h] at this
  refine .cons (.drop (a 0 true false ?_ 0) (a 1 true false ?_ 1)) (.cons (a 1 true true ?_ 1) .nil)
  · rw [in_second]; exact fun h => h.1 rfl
  · rw [in_second]; exact fun h => h.2 rfl
  · rw [in_second]; exact fun h => h.2 rfl

lemma printed : Rep code ([gap (conj A P.dual)] ++ (rest' ++ blanks (ctx side))) :=
  Rep.wk (Rep.fill ((Paint.ax 0 2).rep (Sound.ax 0 2)) (ctx side)) _

/-- The same state waits for every panel of the deletion. -/
lemma waits {K : Set ℕ} (f : Kᶜ.Finite) (h : second ⊆ K) :
    Match (.done code) (panel K) [(conj A P.dual,false)] (look (rest' ++ side)) := by
  refine .done ⟨trivial,simple_tail (Fresh.simple whole.nd),f,by rwa [kept]⟩
    ⟨_,_,⟨rfl,fun _ => fragment⟩,rfl,rfl,rfl⟩ printed ?_ ?_
  · exact .cons ⟨rfl,fun h => by cases h⟩ .nil
  · rw [show look (rest' ++ side) = look rest' ++ look side from List.map_append]
    exact (within_look rest').app ((within_look side).slices fragment)

/-- A damaged tensor with two forced deletions. One state is related to
all its panels. The middle one is drawn as no row. The last fragment
has no vertex, although the returned proof is nonempty. -/
theorem empty_fragment :
    Beat .silent (.joint (gap A) rest' (pn 0) side) (panel Set.univ) ∧
    Beat .silent (panel Set.univ) (panel first) ∧ Beat .silent (panel first) (panel second) ∧
    (∀ K ∈ [Set.univ,first,second],
      Match (.done code) (panel K) [(conj A P.dual,false)] (look (rest' ++ side))) ∧
    (¬ ∃ m, Shown first side m) ∧ Prune (pn 0) side (blanks (ctx side)) ∧
    ends (blanks (ι:=ℕ) (ctx side)) = 0 := by
  refine ⟨.root .brokenL,.one (.root (.delete forced_first)),.one (.root (.delete forced_second)),
    ?_,?_,fragment,by simp [ends]⟩
  · have f : firstᶜ.Finite := by
      rw [show firstᶜ = {0} by ext i; simp [in_first]]
      exact Set.finite_singleton _
    have g : secondᶜ.Finite := by
      rw [show secondᶜ = {0,1} by ext i; simp [in_second]; tauto]
      exact (Set.finite_singleton _).insert _
    intro K m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · exact waits (by simp) (Set.subset_univ _)
    · exact waits f (fun _ h => h.1)
    · exact waits g subset_rfl
  · rw [shown_iff fun y m => accurate_row whole y (List.mem_cons_of_mem _ m)]
    intro h
    have := (balanced_pq.mp (h _ (List.mem_cons_self ..))).mpr (in_first.mpr one_ne_zero)
    exact in_first.mp this rfl

end Faded

end PWS.LKStar.Units.Structural.Stepwise
