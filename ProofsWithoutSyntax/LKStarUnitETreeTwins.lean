import ProofsWithoutSyntax.LKStarUnitECollapseFirst
import ProofsWithoutSyntax.LKStarUnitETreeWeak

/-! G7e. Twins in trees of cuts.

A weak step removes the twins of its result. Removing them after every
step, only once at the end, or already from the premises of the tree gives
the same weak results, for every prescribed order of the cuts. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Collapse Plain Twin Alike Thins Thin
  collapse_exists collapse_self unitOK_plain)
open PWS.LKStar.Units.Structural.Compound (Target Frame Calculation Lawful Reduce WeakReduce
  Images TwinEq full_lawful weak_lawful reduce_twinEq weakReduce_twinEq twinEq_plain)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.CutTree (tag tag_eq Touch)

/-! ## One cut -/

/-- Every result of C is a result of C' up to twins, also when twins are
added to the premises or removed from them. -/
def Follows (C C' : Calculation) : Prop :=
  ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X X' : Annals Γ} {Y Y' : Annals Δ}
    {U : Annals Ω} (f : Frame Γ Δ Ω i j A), Target Γ → Target Δ → Perm.Incomp Ω →
    JoinOK X → JoinOK X' → JoinOK Y → JoinOK Y' → TwinEq X X' → TwinEq Y Y' → C f X Y U →
      ∃ U', C' f X' Y' U' ∧ TwinEq U U'

theorem full_full : Follows @Reduce @Reduce := fun f a b o hx hx' hy hy' kx ky r =>
  reduce_twinEq f a b o hx hx' hy hy' kx ky r

theorem full_weak : Follows @Reduce @WeakReduce := by
  intro Γ Δ Ω i j A X X' Y Y' U f a b o hx hx' hy hy' kx ky r
  obtain ⟨U',r',t⟩ := reduce_twinEq f a b o hx hx' hy hy' kx ky r
  obtain ⟨W,k⟩ := collapse_exists U'
  exact ⟨W,⟨U',r',k⟩,t.trans (.of_collapse k)⟩

theorem weak_full : Follows @WeakReduce @Reduce := by
  rintro Γ Δ Ω i j A X X' Y Y' Z f a b o hx hx' hy hy' kx ky ⟨U,r,k⟩
  obtain ⟨U',r',t⟩ := reduce_twinEq f a b o hx hx' hy hy' kx ky r
  exact ⟨U',r',(TwinEq.of_collapse k).symm.trans t⟩

theorem weak_weak : Follows @WeakReduce @WeakReduce := fun f a b o hx hx' hy hy' kx ky r =>
  ⟨_,(weakReduce_twinEq f a b o hx hx' hy hy' kx ky).mp r,.refl _⟩

/-! ## Runs -/

inductive Node.Twins : Node → Node → Prop
  | mk {Γ : ASeq} {X Y : Annals Γ} {a : Target Γ} {h : JoinOK X} {k : JoinOK Y} (i : TwinEq X Y) :
      Node.Twins ⟨Γ,X,a,h⟩ ⟨Γ,Y,a,k⟩

lemma Node.Twins.refl (n : Node) : n.Twins n := .mk (.refl _)

lemma Node.Twins.data {m n : Node} (a : m.Twins n) {Γ : ASeq} {X Y : Annals Γ} (p : m.Has X)
    (q : n.Has Y) : TwinEq X Y := by
  obtain ⟨_,_,rfl⟩ := p
  obtain ⟨_,_,rfl⟩ := q
  cases a with
  | mk i => exact i

lemma Node.Twins.symm {m n : Node} (a : m.Twins n) : n.Twins m := by
  cases a with
  | mk i => exact .mk i.symm

variable {C C' : Calculation}

theorem atCut_follow (F : Follows C C') (K : Lawful C') {i j : Addr} {A : Formula}
    {l r n l' r' : Node} (a : l.Twins l') (b : r.Twins r') (h : AtCut C i j A l r n) :
    ∃ n', n'.Γ = n.Γ ∧ AtCut C' i j A l' r' n' ∧ n.Twins n' := by
  obtain ⟨p⟩ := a
  obtain ⟨q⟩ := b
  obtain ⟨Ω,Z,o,g⟩ := n
  obtain ⟨f,k⟩ := h
  obtain ⟨U,k',t⟩ := F f ‹_› ‹_› o.inc ‹_› ‹_› ‹_› ‹_› p q k
  exact ⟨⟨Ω,U,o,K.sound k' o.inc ‹_› ‹_›⟩,rfl,⟨f,k'⟩,.mk t⟩

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D} {e : E} {l : List E}
  {Z U : Annals D.Ω}

/-- The same cuts are pending, and the proofs are equal up to twins. -/
structure TwinState (s t : State D) : Prop where
  names : s.todo = t.todo
  twins : ∀ w, (s.node w).Twins (t.node w)

lemma TwinState.refl (s : State D) : TwinState s s := ⟨rfl,fun _ => .refl _⟩

lemma TwinState.symm (h : TwinState s t) : TwinState t s :=
  ⟨h.names.symm,fun w => (h.twins w).symm⟩

theorem follow_step (F : Follows C C') (K : Lawful C') (a : TwinState s t) (k : Move C s e u) :
    ∃ v, Move C' t e v ∧ TwinState u v := by
  obtain ⟨n,q,r,m⟩ := atCut_follow F K (a.twins _) (a.twins _) k.result
  have g : n.Γ = D.merged t.todo e := by
    refine q.trans ?_
    change (u.node (D.d e false)).Γ = _
    rw [u.owns,k.erase,a.names,Diagram.merged]
  let v := t.install e n g
  have z : Move C' t e v := install_move (a.names ▸ k.pending) g r
  have o : v.side e false = n := t.installed e n g
  refine ⟨v,z,⟨by rw [k.erase,z.erase,a.names],fun w => ?_⟩⟩
  by_cases p : Touch D.d s.todo e w
  · rw [k.merged p,z.merged (a.names ▸ p),o]
    exact m
  · rw [k.off w p,z.off w (a.names ▸ p)]
    exact a.twins w

theorem follow_run (F : Follows C C') (K : Lawful C') (a : TwinState s t) (p : Steps C s l u) :
    ∃ v, Steps C' t l v ∧ TwinState u v := by
  induction p generalizing t with
  | nil => exact ⟨t,.nil _,a⟩
  | cons k _ ih =>
    obtain ⟨w,b,c⟩ := follow_step F K a k
    obtain ⟨v,q,g⟩ := ih c
    exact ⟨v,.cons b q,g⟩

theorem TwinState.final (a : TwinState s t) (h : Final s Z) :
    ∃ Y, Final t Y ∧ TwinEq Z Y := by
  obtain ⟨w⟩ := D.tree.inhabited
  obtain ⟨Y,g⟩ := State.final (a.names ▸ h.1 : t.todo = ∅)
  exact ⟨Y,g,(a.twins w).data (h.2 w) (g.2 w)⟩

theorem follow_attains (F : Follows C C') (K : Lawful C') (a : TwinState s t)
    (h : Attains C s l Z) : ∃ U, Attains C' t l U ∧ TwinEq Z U := by
  obtain ⟨X,⟨u,p,f⟩,i⟩ := h
  obtain ⟨v,q,b⟩ := follow_run F K a p
  obtain ⟨Y,g,j⟩ := b.final f
  exact ⟨Y,⟨Y,⟨v,q,g⟩,iso_refl _⟩,(TwinEq.of_iso (iso_symm i)).trans j⟩

lemma Attains.map (h : Attains C s l Z) (i : Z.toData.Iso U.toData) : Attains C s l U := by
  obtain ⟨X,o,j⟩ := h
  exact ⟨X,o,iso_trans j i⟩

/-! ## When twins are removed does not matter -/

lemma weak_plain (h : Attains @WeakReduce s l Z) (a : l ≠ [] ∨ s.Weak) : Plain Z :=
  (unitOK_plain h.images.graph).mp (weak_outcome h a).unit

/-- For each order of the cuts the weak results are the collapses of the
full results. So twins can stay until the end. -/
theorem weak_iff_collapse (a : l ≠ [] ∨ s.Weak) :
    Attains @WeakReduce s l Z ↔ ∃ U, Attains @Reduce s l U ∧ Collapse U Z := by
  constructor
  · intro h
    obtain ⟨U,k,t⟩ := follow_attains weak_full full_lawful (.refl s) h
    exact ⟨U,k,t.collapse.mp ((collapse_self (weak_plain h a)).mpr (iso_refl _))⟩
  · rintro ⟨U,h,k⟩
    obtain ⟨W,w,t⟩ := follow_attains full_weak weak_lawful (.refl s) h
    have c := t.collapse.mpr ((collapse_self (weak_plain w a)).mpr (iso_refl _))
    exact w.map (c.unique k)

/-- States which are equal up to twins have the same weak results. -/
theorem TwinState.weak (h : TwinState s t) (a : l ≠ [] ∨ s.Weak ∧ t.Weak) :
    Attains @WeakReduce s l Z ↔ Attains @WeakReduce t l Z := by
  have go {s t : State D} (h : TwinState s t) (a : l ≠ [] ∨ s.Weak ∧ t.Weak)
      (k : Attains @WeakReduce s l Z) : Attains @WeakReduce t l Z := by
    obtain ⟨W,w,j⟩ := follow_attains weak_weak weak_lawful h k
    exact w.map (iso_symm ((twinEq_plain (weak_plain k (a.imp_right And.left))
      (weak_plain w (a.imp_right And.right))).mp j))
  exact ⟨go h a,go h.symm (a.imp_right And.symm)⟩

/-! ## Collapsing the inputs -/

variable {Γ : ASeq} {X Y : Annals Γ} {v : V}

lemma tagSite_inj {a b : Site Γ} : tagSite v a = tagSite v b ↔ a = b :=
  (tagSite_bijective v Γ).1.eq_iff

lemma tagProof_twin {x y : X.W} : Twin (tagProof v X) x y ↔ Twin X x y :=
  and_congr_right fun _ => and_congr_left fun _ => tagSite_inj

theorem tagProof_collapse (h : Collapse X Y) : Collapse (tagProof v X) (tagProof v Y) := by
  obtain ⟨⟨e,t⟩,p⟩ := h
  refine ⟨⟨e,⟨t.inj,fun u => congrArg (tagSite v) (t.site u),t.adj,t.colour,fun x => ?_⟩⟩,
    fun x y q => p x y (tagProof_twin.mp q)⟩
  obtain ⟨u,q⟩ := t.reps x
  exact ⟨u,q.imp_right tagProof_twin.mpr⟩

theorem tagProof_twinEq (h : TwinEq X Y) : TwinEq (tagProof v X) (tagProof v Y) :=
  h.imp' (tagProof v) fun _ k => ⟨tagProof_collapse k.1,tagProof_collapse k.2⟩

variable [Fintype E] {p q : D.Input}

theorem start_twins (h : ∀ w, TwinEq (p.X w) (q.X w)) : TwinState (start p) (start q) :=
  ⟨rfl,fun w => .mk (tagProof_twinEq (h w))⟩

/-- Twins can be removed from the inputs of a tree with at least one cut. -/
theorem weak_inputs (h : ∀ w, Collapse (p.X w) (q.X w)) (a : l ≠ []) :
    Attains @WeakReduce (start p) l Z ↔ Attains @WeakReduce (start q) l Z :=
  (start_twins fun w => .of_collapse (h w)).weak (.inl a)

/-- All of it at once. Remove twins before, during or after the run. -/
theorem weak_schedule (h : ∀ w, Collapse (p.X w) (q.X w)) (a : l ≠ []) :
    (Attains @WeakReduce (start p) l Z ↔ Attains @WeakReduce (start q) l Z) ∧
    (Attains @WeakReduce (start p) l Z ↔ ∃ U, Attains @Reduce (start p) l U ∧ Collapse U Z) ∧
    (Attains @WeakReduce (start p) l Z ↔ ∃ U, Attains @Reduce (start q) l U ∧ Collapse U Z) :=
  ⟨weak_inputs h a,weak_iff_collapse (.inl a),(weak_inputs h a).trans (weak_iff_collapse (.inl a))⟩

end PWS.LKStar.Units.Structural.CutTree
