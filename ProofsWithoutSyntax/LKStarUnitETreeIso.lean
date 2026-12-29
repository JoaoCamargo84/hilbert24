import ProofsWithoutSyntax.LKStarUnitETreeRun

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers row target joins pairs singles
  joinOK_of_iso)
open PWS.LKStar.Units.Structural.Compound (Target Frame Calculation Lawful Reduce ForestReduce
  WeakReduce Images)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.CutTree (tag tag_eq Walk IsTree Linked Component links block block_eq
  blocks_finite residual Touch merge_iff merged_iff linked_initial linked_erase component_count)

/-! # Fixed-site equivalence and the entire set of attainable classes -/

inductive Node.Iso : Node → Node → Prop
  | mk {Γ : ASeq} {X Y : Annals Γ} {a : Target Γ}
      {h : JoinOK X} {k : JoinOK Y} (i : X.toData.Iso Y.toData) :
      Node.Iso ⟨Γ,X,a,h⟩ ⟨Γ,Y,a,k⟩

lemma Node.Iso.refl (n : Node) : n.Iso n := .mk (iso_refl _)

lemma Node.Iso.symm {m n : Node} (a : m.Iso n) : n.Iso m := by
  cases a with
  | mk i => exact .mk (iso_symm i)

lemma Node.Iso.trans {m n k : Node} (a : m.Iso n) (b : n.Iso k) : m.Iso k := by
  cases a with
  | mk i => cases b with
    | mk j => exact .mk (iso_trans i j)

lemma Node.Iso.data {m n : Node} (a : m.Iso n) {Γ : ASeq} {X Y : Annals Γ}
    (p : m.Has X) (q : n.Has Y) : X.toData.Iso Y.toData := by
  obtain ⟨_,_,rfl⟩ := p
  obtain ⟨_,_,rfl⟩ := q
  cases a with
  | mk i => exact i

theorem atCut_congr {C : Calculation} (K : Lawful C) {i j : Addr} {A : Formula} {l r n l' r' n' : Node}
    (a : l.Iso l') (b : r.Iso r') (c : n.Iso n') :
    AtCut C i j A l r n ↔ AtCut C i j A l' r' n' := by
  obtain ⟨p⟩ := a
  obtain ⟨q⟩ := b
  obtain ⟨k⟩ := c
  exact exists_congr fun _ => K.congr p q k

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u v : State D}
  {e : E} {l : List E} {Z : Annals D.Ω} {C : Calculation}

structure Same (s t : State D) : Prop where
  names : s.todo = t.todo
  iso : ∀ w, (s.node w).Iso (t.node w)

theorem Same.symm (h : Same s t) : Same t s :=
  ⟨h.names.symm, fun w => (h.iso w).symm⟩

theorem same_start [Fintype E] {p q : D.Input}
    (a : ∀ w, (p.X w).toData.Iso (q.X w).toData) : Same (start p) (start q) :=
  ⟨rfl,fun w => .mk (tagProof_iso w (a w))⟩

/-- Keep the *same* merged representative, transporting just the two
input proofs. Unaffected proofs remain those of the second state. -/
theorem lift_step (K : Lawful C) (a : Same s t) (k : Move C s e u) :
    ∃ v, Move C t e v ∧ Same u v ∧ u.side e false = v.side e false := by
  let n := u.side e false
  have g : n.Γ = D.merged t.todo e := by
    change (u.node (D.d e false)).Γ = _
    rw [u.owns,k.erase,a.names,Diagram.merged]
  have b : AtCut C (D.port e false) (D.port e true) (D.A e)
      (t.side e false) (t.side e true) n :=
    (atCut_congr K (a.iso _) (a.iso _) (Node.Iso.refl n)).mp k.result
  let v := t.install e n g
  have z : Move C t e v := install_move (a.names ▸ k.pending) g b
  have r : v.side e false = n := t.installed e n g
  refine ⟨v,z,⟨by rw [k.erase,z.erase,a.names],?_⟩,r.symm⟩
  intro w
  by_cases p : Touch D.d s.todo e w
  · rw [k.merged p,z.merged (a.names ▸ p),r]
    exact Node.Iso.refl _
  · rw [k.off w p,z.off w (a.names ▸ p)]
    exact a.iso w

theorem lift_run (K : Lawful C) (a : Same s t) (p : Steps C s l u) :
    ∃ v, Steps C t l v ∧ Same u v := by
  induction p generalizing t with
  | nil => exact ⟨t,.nil _,a⟩
  | cons k _ ih =>
    obtain ⟨w,b,c,_⟩ := lift_step K a k
    obtain ⟨v,q,g⟩ := ih c
    exact ⟨v,.cons b q,g⟩

theorem Same.final (a : Same s t) (h : Final s Z) :
    ∃ Y, Final t Y ∧ Z.toData.Iso Y.toData := by
  obtain ⟨w⟩ := D.tree.inhabited
  obtain ⟨Y,g⟩ := State.final (a.names ▸ h.1 : t.todo = ∅)
  exact ⟨Y,g,(a.iso w).data (h.2 w) (g.2 w)⟩

/-- Membership of the class of Z. This also works when the order is empty
and the unique input has only been specified up to isomorphism. -/
def Attains (C : Calculation) (s : State D) (l : List E) (Z : Annals D.Ω) : Prop :=
  ∃ X, Outcome C s l X ∧ X.toData.Iso Z.toData

theorem Same.transport (K : Lawful C) (a : Same s t) (k : Attains C s l Z) : Attains C t l Z := by
  obtain ⟨X,⟨u,p,f⟩,i⟩ := k
  obtain ⟨v,q,b⟩ := lift_run K a p
  obtain ⟨Y,g,j⟩ := b.final f
  exact ⟨Y,⟨v,q,g⟩,iso_trans (iso_symm j) i⟩

theorem Same.classes (K : Lawful C) (a : Same s t) (l : List E) (Z : Annals D.Ω) :
    Attains C s l Z ↔ Attains C t l Z :=
  ⟨a.transport K,a.symm.transport K⟩

theorem Attains.images (k : Attains C s l Z) : Images Z := by
  obtain ⟨X,⟨u,_,f⟩,i⟩ := k
  obtain ⟨w⟩ := D.tree.inhabited
  obtain ⟨a,_,_⟩ := f.2 w
  exact Compound.images a (joinOK_of_iso i f.images.graph)

variable [Fintype E] {p q : D.Input}

theorem fixed_order_classes (K : Lawful C) (a : ∀ w, (p.X w).toData.Iso (q.X w).toData)
    (l : List E) (Z : Annals D.Ω) :
    Attains C (start p) l Z ↔ Attains C (start q) l Z :=
  (same_start a).classes K l Z

theorem all_order_classes (K : Lawful C) (a : ∀ w, (p.X w).toData.Iso (q.X w).toData) (Z : Annals D.Ω) :
    (∃ l, Order Finset.univ l ∧ Attains C (start p) l Z) ↔
    (∃ l, Order Finset.univ l ∧ Attains C (start q) l Z) :=
  exists_congr fun l => and_congr_right fun _ => fixed_order_classes K a l Z

end PWS.LKStar.Units.Structural.CutTree
