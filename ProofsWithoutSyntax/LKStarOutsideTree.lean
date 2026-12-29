import ProofsWithoutSyntax.LKStarOutsidePairs
import ProofsWithoutSyntax.LKStarTreeIso

/-!
# Cut trees of arbitrary Annals proofs

The states of G8c store proofs that pass the test of G6. Here a state stores arbitrary Annals
proofs. For every calculation that has a result on all framed pairs, each step can be taken,
every run ends, and each prescribed order has a result. If the calculation respects
isomorphism, so do the classes of results. The image of LK* needs more.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Free

open PWS.LKStar.Formula Mend
open Image
open Compound (Target Frame Images Reduce)
open Perm (Addr ASeq)

/-- An Annals proof and its finite target. -/
structure Vertex where
  Γ : ASeq
  X : Annals Γ
  target : Target Γ

namespace Vertex

def Has {Γ : ASeq} (n : Vertex) (X : Annals Γ) := ∃ a, n = ⟨Γ,X,a⟩

lemma has_of_eq {Γ : ASeq} {n : Vertex} (a : n.Γ = Γ) : ∃ X : Annals Γ, n.Has X := by
  subst Γ
  exact ⟨n.X,n.target,rfl⟩

def Ok (n : Vertex) : Prop := JoinOK n.X

/-- Isomorphism over one target. -/
inductive Iso : Vertex → Vertex → Prop
  | mk {Γ : ASeq} {X Y : Annals Γ} {a b : Target Γ} (i : X.toData.Iso Y.toData) :
      Iso ⟨Γ,X,a⟩ ⟨Γ,Y,b⟩

lemma Iso.refl (n : Vertex) : n.Iso n := .mk (iso_refl _)

lemma Iso.symm {m n : Vertex} (a : m.Iso n) : n.Iso m := by
  cases a with | mk i => exact .mk (iso_symm i)

lemma Iso.data {Γ : ASeq} {X Y : Annals Γ} {m n : Vertex} (a : m.Iso n) (p : m.Has X)
    (q : n.Has Y) : X.toData.Iso Y.toData := by
  obtain ⟨_,rfl⟩ := p
  obtain ⟨_,rfl⟩ := q
  cases a with | mk i => exact i

end Vertex

variable {V E : Type} [Fintype V] {D : Diagram V E}

/-- The states of G8c without the condition `JoinOK`. -/
structure State (D : Diagram V E) where
  todo : Finset E
  node : V → Vertex
  same : ∀ {u v}, Linked D.d todo u v → node u = node v
  owns : ∀ v, (node v).Γ = D.scope todo v

namespace State

variable (s : State D) {e : E}

def side (e : E) (b : Bool) := s.node (D.d e b)

theorem frame (m : e ∈ s.todo) : Frame (s.side e false).Γ (s.side e true).Γ (D.merged s.todo e)
    (D.port e false) (D.port e true) (D.A e) := by
  rw [side,side,s.owns,s.owns]
  exact D.frame m

theorem merged_target (m : e ∈ s.todo) : Target (D.merged s.todo e) :=
  ⟨D.scope_incomp _ _,(s.frame m).finite (s.side e false).target (s.side e true).target⟩

def install (e : E) (n : Vertex) (a : n.Γ = D.merged s.todo e) : State D where
  todo := s.todo.erase e
  node v := if Touch D.d s.todo e v then n else s.node v
  same := by
    intro u v k
    rcases merge_iff.mp k with p|⟨l,r⟩
    · have iff : Touch D.d s.todo e u ↔ Touch D.d s.todo e v :=
        ⟨fun h => h.along p,fun h => h.along p.symm⟩
      simp only [iff,s.same p]
    · simp [l,r]
  owns := by
    intro v
    split
    next h => exact a.trans (Diagram.scope_congr h.merged)
    next h => exact (s.owns v).trans (Diagram.scope_off h).symm

theorem installed (e : E) (n : Vertex) (a : n.Γ = D.merged s.todo e) :
    (s.install e n a).side e false = n := ite_eq_left (Touch.left _ _ _)

end State

/-- Every input tree of Annals proofs is a state. -/
def start [Fintype E] (X : ∀ v, Annals (D.Γ v)) : State D where
  todo := Finset.univ
  node v := ⟨_,tagProof v (X v),tagged_target v (D.target v)⟩
  same := by
    intro u v k
    obtain rfl := linked_initial.mp k
    rfl
  owns v := (D.scope_initial v).symm

def AtCut (C : Calculation) (i j : Addr) (A : Formula) (l r n : Vertex) : Prop :=
  ∃ f : Frame l.Γ r.Γ n.Γ i j A, C f l.X r.X n.X

structure Move (C : Calculation) (s : State D) (e : E) (t : State D) : Prop where
  pending : e ∈ s.todo
  erase : t.todo = s.todo.erase e
  result : AtCut C (D.port e false) (D.port e true) (D.A e)
    (s.side e false) (s.side e true) (t.side e false)
  off : ∀ v, ¬ Touch D.d s.todo e v → t.node v = s.node v

inductive Steps (C : Calculation) : State D → List E → State D → Prop
  | nil (s) : Steps C s [] s
  | cons {s e t l u} : Move C s e t → Steps C t l u → Steps C s (e :: l) u

def Final (s : State D) (Z : Annals D.Ω) : Prop := s.todo = ∅ ∧ ∀ v, (s.node v).Has Z

def Outcome (C : Calculation) (s : State D) (l : List E) (Z : Annals D.Ω) : Prop :=
  ∃ t, Steps C s l t ∧ Final t Z

variable {s t u : State D} {C : Calculation} {e : E} {l r : List E} {Z : Annals D.Ω}

theorem final_exists (h : s.todo = ∅) : ∃ Z, Final s Z := by
  obtain ⟨u⟩ := D.tree.inhabited
  obtain ⟨Z,a⟩ := Vertex.has_of_eq (n:=s.node u) (by rw [s.owns,h,D.scope_final])
  exact ⟨Z,h,fun v => s.same (u:=u) (v:=v) (by rw [h]; exact D.tree.linked_final _ _) ▸ a⟩

theorem Move.count (h : Move C s e t) : t.todo.card + 1 = s.todo.card := by
  rw [h.erase,Finset.card_erase_add_one h.pending]

theorem Move.merged (h : Move C s e t) {v : V} (p : Touch D.d s.todo e v) :
    t.node v = t.side e false := by
  apply t.same
  rw [h.erase]
  exact p.merged.symm

theorem install_move (m : e ∈ s.todo) {n : Vertex} (a : n.Γ = D.merged s.todo e)
    (k : AtCut C (D.port e false) (D.port e true) (D.A e) (s.side e false) (s.side e true) n) :
    Move C s e (s.install e n a) := by
  refine ⟨m,rfl,?_,fun v h => ite_eq_right h⟩
  rwa [s.installed]

theorem Steps.append (p : Steps C s l t) (q : Steps C t r u) : Steps C s (l ++ r) u := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Steps.count (p : Steps C s l t) : t.todo.card + l.length = s.todo.card := by
  induction p with
  | nil => simp
  | cons h _ ih => rw [List.length_cons,← Nat.add_assoc,ih,h.count]

theorem Steps.order (p : Steps C s l t) (k : t.todo = ∅) : Order s.todo l := by
  induction p with
  | nil => exact order_nil.mpr k
  | cons h _ ih => exact order_cons.mpr ⟨h.pending,h.erase ▸ ih k⟩

/-! ## What totality gives -/

/-- A result on every framed pair of Annals proofs with finite targets. -/
def Total (C : Calculation) : Prop := ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  (f : Frame Γ Δ Ω i j A), Target Γ → Target Δ → Perm.Incomp Ω → ∀ X Y, ∃ Z, C f X Y Z

theorem contract (c : Total C) (m : e ∈ s.todo) : ∃ t, Move C s e t := by
  obtain ⟨Z,k⟩ := c (s.frame m) (s.side e false).target (s.side e true).target
    (s.merged_target m).inc (s.side e false).X (s.side e true).X
  exact ⟨s.install e ⟨_,Z,s.merged_target m⟩ rfl,install_move m rfl ⟨s.frame m,k⟩⟩

/-- Termination needs no hypothesis at all. -/
theorem termination (C : Calculation) (D : Diagram V E) :
    WellFounded fun t s : State D => ∃ e, Move C s e t := by
  apply Subrelation.wf (h₂ := (measure (fun s : State D => s.todo.card)).wf)
  rintro t s ⟨e,h⟩
  exact Nat.lt_of_succ_le h.count.le

theorem terminal_iff (c : Total C) : (∀ e t, ¬ Move C s e t) ↔ s.todo = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e m
    obtain ⟨t,k⟩ := contract c m
    exact h e t k
  · intro h e t k
    exact Finset.notMem_empty e (h ▸ k.pending)

theorem normalize (c : Total C) (a : Order s.todo l) : ∃ t Z, Steps C s l t ∧ Final t Z := by
  induction l generalizing s with
  | nil =>
    obtain ⟨Z,f⟩ := final_exists (order_nil.mp a)
    exact ⟨s,Z,.nil _,f⟩
  | cons e l ih =>
    obtain ⟨m,b⟩ := order_cons.mp a
    obtain ⟨t,k⟩ := contract c m
    obtain ⟨u,Z,p,f⟩ := ih (s:=t) (k.erase.symm ▸ b)
    exact ⟨u,Z,.cons k p,f⟩

/-- Every prefix of a run can be completed in every order of the other cuts. -/
theorem continue_run (c : Total C) (p : Steps C s l t) (a : Order t.todo r) :
    ∃ u Z, Steps C t r u ∧ Steps C s (l ++ r) u ∧ Final u Z :=
  let ⟨u,Z,q,f⟩ := normalize c a
  ⟨u,Z,q,p.append q,f⟩

theorem outcome_iff_order (c : Total C) : (∃ Z, Outcome C s l Z) ↔ Order s.todo l := by
  constructor
  · rintro ⟨Z,t,p,f⟩
    exact p.order f.1
  · intro a
    obtain ⟨t,Z,p,f⟩ := normalize c a
    exact ⟨Z,t,p,f⟩

/-- Trees of arbitrary Annals proofs, in every prescribed order. -/
theorem cut_elimination [Fintype E] (c : Total C) (X : ∀ v, Annals (D.Γ v))
    (a : l.Perm (Finset.univ : Finset E).toList) :
    ∃ t Z, Steps C (start X) l t ∧ Final t Z ∧ l.length = Fintype.card E := by
  obtain ⟨t,Z,q,f⟩ := normalize (s:=start X) c a
  exact ⟨t,Z,q,f,by simpa [f.1,start] using q.count⟩

/-! ## What invariance gives -/

/-- Closed under isomorphism of the inputs and the output. -/
def Fair (C : Calculation) : Prop := ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  (f : Frame Γ Δ Ω i j A) {X X' Y Y' Z Z'}, X.toData.Iso X'.toData → Y.toData.Iso Y'.toData →
    Z.toData.Iso Z'.toData → C f X Y Z → C f X' Y' Z'

structure Same (s t : State D) : Prop where
  names : s.todo = t.todo
  iso : ∀ w, (s.node w).Iso (t.node w)

theorem atCut_map (c : Fair C) {i j : Addr} {A : Formula} {l r n l' r' : Vertex}
    (a : l.Iso l') (b : r.Iso r') (k : AtCut C i j A l r n) : AtCut C i j A l' r' n := by
  obtain ⟨p⟩ := a
  obtain ⟨q⟩ := b
  obtain ⟨f,k⟩ := k
  exact ⟨f,c f p q (iso_refl _) k⟩

theorem lift_step (c : Fair C) (a : Same s t) (k : Move C s e u) :
    ∃ v, Move C t e v ∧ Same u v := by
  let n := u.side e false
  have g : n.Γ = D.merged t.todo e := by
    change (u.node (D.d e false)).Γ = _
    rw [u.owns,k.erase,a.names,Diagram.merged]
  let v := t.install e n g
  have z : Move C t e v := install_move (a.names ▸ k.pending) g
    (atCut_map c (a.iso _) (a.iso _) k.result)
  have r : v.side e false = n := t.installed e n g
  refine ⟨v,z,by rw [k.erase,z.erase,a.names],fun w => ?_⟩
  by_cases p : Touch D.d s.todo e w
  · rw [k.merged p,z.merged (a.names ▸ p),r]
    exact .refl _
  · rw [k.off w p,z.off w (a.names ▸ p)]
    exact a.iso w

theorem lift_run (c : Fair C) (a : Same s t) (p : Steps C s l u) :
    ∃ v, Steps C t l v ∧ Same u v := by
  induction p generalizing t with
  | nil => exact ⟨t,.nil _,a⟩
  | cons k _ ih =>
    obtain ⟨w,b,d⟩ := lift_step c a k
    obtain ⟨v,q,g⟩ := ih d
    exact ⟨v,.cons b q,g⟩

theorem lift_outcome (c : Fair C) (a : Same s t) (h : Outcome C s l Z) :
    ∃ Y, Outcome C t l Y ∧ Z.toData.Iso Y.toData := by
  obtain ⟨u,p,f⟩ := h
  obtain ⟨v,q,b⟩ := lift_run c a p
  obtain ⟨w⟩ := D.tree.inhabited
  obtain ⟨Y,g⟩ := final_exists (b.names ▸ f.1 : v.todo = ∅)
  exact ⟨Y,⟨v,q,g⟩,(b.iso w).data (f.2 w) (g.2 w)⟩

/-- For a fixed order, isomorphic inputs have the same results up to isomorphism. -/
theorem order_classes [Fintype E] (c : Fair C) {X Y : ∀ v, Annals (D.Γ v)}
    (a : ∀ v, (X v).toData.Iso (Y v).toData) (h : Outcome C (start X) l Z) :
    ∃ W, Outcome C (start Y) l W ∧ Z.toData.Iso W.toData := by
  have k : Same (start X) (start Y) := ⟨rfl,fun w => Vertex.Iso.mk (tagProof_iso w (a w))⟩
  exact lift_outcome c k h

/-! ## What needs the test of G6 -/

/-- Results pass the test if the inputs do. -/
def Keeps (C : Calculation) : Prop := ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  (f : Frame Γ Δ Ω i j A) {X Y Z}, Perm.Incomp Ω → JoinOK X → JoinOK Y → C f X Y Z → JoinOK Z

/-- Every current proof passes. -/
def Clean (s : State D) : Prop := ∀ v, (s.node v).Ok

theorem Move.clean (c : Keeps C) (h : Move C s e t) (a : Clean s) : Clean t := by
  intro v
  by_cases p : Touch D.d s.todo e v
  · rw [h.merged p]
    obtain ⟨f,k⟩ := h.result
    exact c f (t.side e false).target.inc (a _) (a _) k
  · rw [h.off v p]
    exact a v

theorem Steps.clean (c : Keeps C) (h : Steps C s l t) (a : Clean s) : Clean t := by
  induction h with
  | nil => exact a
  | cons k _ ih => exact ih (k.clean c a)

theorem Final.joinOK (f : Final s Z) (a : Clean s) : JoinOK Z := by
  obtain ⟨u⟩ := D.tree.inhabited
  have := a u
  obtain ⟨b,e⟩ := f.2 u
  rw [Vertex.Ok,e] at this
  exact this

/-- Results lie in the image if all inputs pass. -/
theorem outcome_images [Fintype E] (c : Keeps C) (X : ∀ v, Annals (D.Γ v))
    (a : ∀ v, JoinOK (X v)) (h : Outcome C (start X) l Z) : Images Z := by
  obtain ⟨t,p,f⟩ := h
  obtain ⟨u⟩ := D.tree.inhabited
  obtain ⟨b,_⟩ := f.2 u
  exact Compound.images b (f.joinOK (p.clean c fun v => (tagProof_join _ _).mpr (a v)))

/-! ## The total relation of G8j-a -/

theorem cut_isTotal : Total @Cut := fun f a b c X Y => cut_total f a b c X Y

theorem cut_fair : Fair @Cut := fun _ _ _ _ _ _ _ a b c h => h.map a b c

theorem cut_keeps : Keeps @Cut := fun f _ _ _ c x y h => ((cut_agrees f x y).mp h).sound c x y

/-- After a step at a compound formula the new proof passes, whatever the inputs are. -/
theorem compound_step (n : ∀ a b, D.A e ≠ lit a b) (h : Move @Cut s e t) : (t.side e false).Ok := by
  obtain ⟨f,k⟩ := h.result
  exact cut_joinOK n f (s.side e false).target (s.side e true).target
    (t.side e false).target.inc k

/-- A run whose last cut is compound ends in the image, for arbitrary inputs. -/
theorem compound_last (n : ∀ a b, D.A e ≠ lit a b) (h : Steps @Cut s l u) (k : Move @Cut u e t)
    (f : Final t Z) : Images Z ∧ Outcome @Cut s (l ++ [e]) Z := by
  refine ⟨?_,t,h.append (.cons k (.nil _)),f⟩
  have ok := compound_step n k
  obtain ⟨b,q⟩ := f.2 (D.d e false)
  change (t.node (D.d e false)).Ok at ok
  rw [q] at ok
  exact Compound.images b ok

/-! ## Agreement with G8c -/

/-- Forget that a proof passes the test. -/
def Vertex.of (n : Node) : Vertex := ⟨n.Γ,n.X,n.target⟩

lemma Vertex.of_inj {m n : Node} (e : Vertex.of m = .of n) : m = n := by
  obtain ⟨Γ,X,a,b⟩ := m
  obtain ⟨Δ,Y,c,d⟩ := n
  cases e
  rfl

lemma Vertex.of_has {Γ : ASeq} {X : Annals Γ} {n : Node} : (Vertex.of n).Has X ↔ n.Has X := by
  obtain ⟨Δ,Y,c,d⟩ := n
  constructor
  · rintro ⟨a,e⟩
    cases e
    exact ⟨a,d,rfl⟩
  · rintro ⟨a,b,e⟩
    cases e
    exact ⟨a,rfl⟩

/-- Forget that the proofs of a state of G8c pass the test. -/
def forget (s : CutTree.State D) : State D where
  todo := s.todo
  node v := .of (s.node v)
  same h := congrArg Vertex.of (s.same h)
  owns := s.owns

lemma forget_clean (s : CutTree.State D) : Clean (forget s) := fun v => (s.node v).ok

lemma forget_start [Fintype E] (p : D.Input) : forget (CutTree.start p) = start p.X := rfl

lemma forget_step {s t : CutTree.State D} : Move @Cut (forget s) e (forget t) ↔ Step s e t := by
  have res : AtCut @Cut (D.port e false) (D.port e true) (D.A e) ((forget s).side e false)
      ((forget s).side e true) ((forget t).side e false) ↔
      CutTree.AtCut @Compound.Reduce (D.port e false) (D.port e true) (D.A e) (s.side e false)
        (s.side e true) (t.side e false) :=
    exists_congr fun f => cut_agrees f (s.side e false).ok (s.side e true).ok
  constructor
  · intro h
    exact ⟨h.pending,h.erase,res.mp h.result,fun v p => Vertex.of_inj (h.off v p)⟩
  · exact fun h => ⟨h.pending,h.erase,res.mpr h.result,fun v p => congrArg Vertex.of (h.off v p)⟩

/-- A clean state is a state of G8c. -/
lemma clean_forget (a : Clean s) : ∃ t : CutTree.State D, forget t = s :=
  ⟨⟨s.todo,fun v => ⟨(s.node v).Γ,(s.node v).X,(s.node v).target,a v⟩,
    fun h => Vertex.of_inj (s.same h),s.owns⟩,rfl⟩

/-- On trees whose inputs pass the test, the runs are exactly those of G8c. -/
theorem outcome_agrees {s : CutTree.State D} :
    Outcome @Cut (forget s) l Z ↔ CutTree.Outcome s l Z := by
  have fin {t : CutTree.State D} : Final (forget t) Z ↔ CutTree.Final t Z :=
    and_congr_right fun _ => forall_congr' fun _ => Vertex.of_has
  constructor
  · rintro ⟨t,p,f⟩
    have key : ∀ {s' t : State D} {l}, Steps @Cut s' l t → ∀ s : CutTree.State D, forget s = s' →
        ∃ t', forget t' = t ∧ Run s l t' := by
      intro s' t l p
      induction p with
      | nil => exact fun s e => ⟨s,e,.nil _⟩
      | cons k _ ih =>
        rintro s rfl
        obtain ⟨w,rfl⟩ := clean_forget (k.clean cut_keeps (forget_clean s))
        obtain ⟨t',e,q⟩ := ih w rfl
        exact ⟨t',e,.cons (forget_step.mp k) q⟩
    obtain ⟨t',rfl,q⟩ := key p s rfl
    exact ⟨t',q,fin.mp f⟩
  · rintro ⟨t,p,f⟩
    refine ⟨forget t,?_,fin.mpr f⟩
    clear f
    induction p with
    | nil => exact .nil _
    | cons k _ ih => exact .cons (forget_step.mpr k) ih

/-! ## Where the image fails -/

/-- One vertex and no cut. -/
def single : Diagram Unit Empty where
  d := fun e => e.elim
  tree := ⟨⟨()⟩,fun _ _ => .refl _,fun e => e.elim⟩
  Γ := fun _ => Hughes.Figure.goal
  target := fun _ => Hughes.Figure.target
  addr := fun e => e.elim
  A := fun e => e.elim
  first := fun e => e.elim
  second := fun e => e.elim
  distinct := fun e => e.elim

/-- A result need not lie in the image, already for a tree without cuts. -/
theorem image_fails : ∃ Z, Outcome @Cut (start (D:=single) fun _ => Hughes.Figure.proof) [] Z ∧
    ¬ Images Z := by
  obtain ⟨Z,f⟩ := final_exists (s:=start (D:=single) fun _ => Hughes.Figure.proof)
    (Finset.eq_empty_of_isEmpty _)
  refine ⟨Z,⟨_,.nil _,f⟩,fun h => Hughes.Figure.fails ?_⟩
  have ok : (((start (D:=single) fun _ => Hughes.Figure.proof).node ()).Ok) := by
    obtain ⟨a,e⟩ := f.2 ()
    rw [e]
    exact h.graph
  exact (tagProof_join (V:=Unit) () Hughes.Figure.proof).mp ok

end PWS.LKStar.CutTree.Free
