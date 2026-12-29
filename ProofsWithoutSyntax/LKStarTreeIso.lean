import ProofsWithoutSyntax.LKStarTreeRun

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree

open Image
open Perm (ASeq)

/-! # Fixed-site equivalence and the entire set of attainable classes -/

inductive Node.Iso : Node → Node → Prop
  | mk {Γ : ASeq} {X Y : Annals Γ} {a : Compound.Target Γ}
      {h : JoinOK X} {k : JoinOK Y} (i : X.toData.Iso Y.toData) :
      Node.Iso ⟨Γ,X,a,h⟩ ⟨Γ,Y,a,k⟩

lemma Node.Iso.refl (n : Node) : n.Iso n := .mk (iso_refl _)

lemma Node.Iso.symm {m n : Node} (a : m.Iso n) : n.Iso m := by
  cases a with
  | mk i => exact .mk (iso_symm i)

lemma Node.Iso.data {m n : Node} (a : m.Iso n) {Γ : ASeq} {X Y : Annals Γ}
    (p : m.Has X) (q : n.Has Y) : X.toData.Iso Y.toData := by
  obtain ⟨_,_,rfl⟩ := p
  obtain ⟨_,_,rfl⟩ := q
  cases a with
  | mk i => exact i

theorem atCut_congr {i j : Perm.Addr} {A : Formula} {l r n l' r' n' : Node}
    (a : l.Iso l') (b : r.Iso r') (c : n.Iso n') :
    AtCut (@Compound.Reduce) i j A l r n ↔ AtCut (@Compound.Reduce) i j A l' r' n' := by
  obtain ⟨p⟩ := a
  obtain ⟨q⟩ := b
  obtain ⟨k⟩ := c
  exact exists_congr fun _ => Compound.reduce_congr p q k

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u v : State D}
  {e : E} {l : List E} {Z : Annals D.Ω}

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
theorem lift_step (a : Same s t) (k : Step s e u) :
    ∃ v, Step t e v ∧ Same u v ∧ u.side e false = v.side e false := by
  let n := u.side e false
  have g : n.Γ = D.merged t.todo e := by
    change (u.node (D.d e false)).Γ = _
    rw [u.owns,k.erase,a.names,Diagram.merged]
  have b : AtCut (@Compound.Reduce) (D.port e false) (D.port e true) (D.A e)
      (t.side e false) (t.side e true) n :=
    (atCut_congr (a.iso _) (a.iso _) (Node.Iso.refl n)).mp k.result
  let v := t.install e n g
  have z : Step t e v := install_move (a.names ▸ k.pending) g b
  have r : v.side e false = n := t.installed e n g
  refine ⟨v,z,⟨by rw [k.erase,z.erase,a.names],?_⟩,r.symm⟩
  intro w
  by_cases p : Touch D.d s.todo e w
  · rw [k.merged p,z.merged (a.names ▸ p),r]
    exact Node.Iso.refl _
  · rw [k.off w p,z.off w (a.names ▸ p)]
    exact a.iso w

theorem lift_run (a : Same s t) (p : Run s l u) :
    ∃ v, Run t l v ∧ Same u v := by
  induction p generalizing t with
  | nil => exact ⟨t,.nil _,a⟩
  | cons k _ ih =>
    obtain ⟨w,b,c,_⟩ := lift_step a k
    obtain ⟨v,q,g⟩ := ih c
    exact ⟨v,.cons b q,g⟩

theorem Same.final (a : Same s t) (h : Final s Z) :
    ∃ Y, Final t Y ∧ Z.toData.Iso Y.toData := by
  obtain ⟨w⟩ := D.tree.inhabited
  obtain ⟨Y,g⟩ := State.final (a.names ▸ h.1 : t.todo = ∅)
  exact ⟨Y,g,(a.iso w).data (h.2 w) (g.2 w)⟩

/-- Membership of the class of Z. This also works when the order is empty
and the unique input has only been specified up to isomorphism. -/
def Attains (s : State D) (l : List E) (Z : Annals D.Ω) : Prop :=
  ∃ X, Outcome s l X ∧ X.toData.Iso Z.toData

theorem Same.transport (a : Same s t) (k : Attains s l Z) : Attains t l Z := by
  obtain ⟨X,⟨u,p,f⟩,i⟩ := k
  obtain ⟨v,q,b⟩ := lift_run a p
  obtain ⟨Y,g,j⟩ := b.final f
  exact ⟨Y,⟨v,q,g⟩,iso_trans (iso_symm j) i⟩

theorem Same.classes (a : Same s t) (l : List E) (Z : Annals D.Ω) :
    Attains s l Z ↔ Attains t l Z :=
  ⟨a.transport,a.symm.transport⟩

theorem Attains.images (k : Attains s l Z) : Compound.Images Z := by
  obtain ⟨X,⟨u,_,f⟩,i⟩ := k
  obtain ⟨w⟩ := D.tree.inhabited
  obtain ⟨a,_,_⟩ := f.2 w
  exact Compound.images a (joinOK_of_iso i f.images.graph)

variable [Fintype E] {p q : D.Input}

theorem fixed_order_classes (a : ∀ w, (p.X w).toData.Iso (q.X w).toData)
    (l : List E) (Z : Annals D.Ω) :
    Attains (start p) l Z ↔ Attains (start q) l Z :=
  (same_start a).classes l Z

theorem all_order_classes (a : ∀ w, (p.X w).toData.Iso (q.X w).toData) (Z : Annals D.Ω) :
    (∃ l, Order Finset.univ l ∧ Attains (start p) l Z) ↔
    (∃ l, Order Finset.univ l ∧ Attains (start q) l Z) :=
  exists_congr fun l => and_congr_right fun _ => fixed_order_classes a l Z

end PWS.LKStar.CutTree
