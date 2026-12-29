import ProofsWithoutSyntax.LKStarUnitEGentzenReplay

/-! The scheduled reductions inside LK*W. When the supplied proofs are LK*W
proofs, so is every leaf at every stable checkpoint and the final result. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound (Frame)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

/-- No marked body is present, and every leaf is an LK*W proof. -/
def Term.Pure {E : Type} : {Γ : ASeq} → Term E Γ → Prop
  | _, .leaf p => Strict p
  | _, .cut _ _ _ x y => x.Pure ∧ y.Pure
  | _, .body .. => False

namespace Schedule

open PWS.LKStar.Units.Structural.CutTree (State Diagram Move)
open Elementary (rule forestRule)
variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D}
  {e : E} {vs : List V} {es : List E} {Γ : ASeq}
  {P Q : V → Book} {log : List (E × State D)} {Z : Annals D.Ω}

/-- Every page is an LK*W proof. -/
def PurePages (P : V → Book) : Prop :=
  ∀ v, ∃ (Γ : ASeq) (p : Paper Γ), P v = package p ∧ Strict p

omit [Fintype V] in
lemma PurePages.at {p : Paper Γ} {v : V} (h : PurePages P) (k : P v = package p) :
    Strict p := by
  obtain ⟨_,q,a,b⟩ := h v
  rw [k] at a
  cases a; exact b

lemma Placed.pure {x : Term E Γ} (h : Placed D P x vs) (k : PurePages P) : x.Pure := by
  induction h with
  | leaf v a => exact k.at a
  | join _ _ _ _ _ i j => exact ⟨i,j⟩

lemma Update.pure (h : Update true s P e Q) (k : PurePages P) : PurePages Q := by
  obtain ⟨_,_,Ω,_,_,r,_,_,_,z,u⟩ := h
  intro v
  rw [u]
  split
  · exact ⟨Ω,r,rfl,z.strict⟩
  · exact k v

lemma Scene.pure {x : Term E Γ} (h : Scene s P x) (k : PurePages P) : x.Pure :=
  h.leaves.choose_spec.1.pure k

/-- Every reduction of the schedule connects two terms over LK*W proofs. -/
theorem Ledger.pure {x y : Term E D.Ω} (h : Ledger true D s P x log t y) (k : PurePages P) :
    x.Pure ∧ y.Pure ∧ ∀ q ∈ log, ∃ (s₀ : State D) (a b : Term E D.Ω), a.Pure ∧ b.Pure ∧
      Act true q.1 a b ∧ Directed true a b ∧ Move (rule true) s₀ q.1 q.2 := by
  induction h with
  | nil a => exact ⟨a.pure k,a.pure k,fun _ h => by cases h⟩
  | cons a b c r d o g ih =>
    obtain ⟨i,j,l⟩ := ih (b.pure k)
    refine ⟨a.pure k,j,fun q m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,_,_,a.pure k,i,c,c.directed,project_step a.board g.start.board b r d o⟩
    · exact l q m

variable [Fintype E] {I : D.Input}

/-- The supplied proofs are LK*W proofs. -/
def Supply.Pure (a : Supply I) : Prop := ∀ v, Strict (a.leaf v)

omit [Fintype E] in
lemma Supply.Pure.pages {a : Supply I} (h : a.Pure) : PurePages a.pages :=
  fun v => ⟨_,_,rfl,tag_strict v (h v)⟩

omit [Fintype V] [Fintype E] in
/-- Inputs in the weak image have LK*W proofs. -/
theorem supplied_pure (h : I.Weak) : ∃ a : Supply I, a.Pure := by
  choose p s i using fun v => strict_exists (D.target v) (I.ok v) (h v)
  exact ⟨⟨p,i⟩,s⟩

/-- Every order of the cuts is realized inside LK*W, with the stable
checkpoints of the weak graph run. -/
theorem weak_every_order (a : Supply I) (h : a.Pure) (k : es.Perm Finset.univ.toList) :
    ∃ x log t r, Complete true a es x log t r ∧ Assembled a x ∧ x.Pure ∧ Strict r ∧
      Program true x es (.leaf r) ∧ Travel true x (.leaf r) ∧
      CutTree.Trace (rule true) (CutTree.start I) log t ∧
      CutTree.Trace (forestRule true) (CutTree.start I) log t ∧
      Elementary.Stages true (CutTree.start I) log t ∧
      ∀ q ∈ log, ∃ (s₀ : State D) (a b : Term E D.Ω), a.Pure ∧ b.Pure ∧
        Act true q.1 a b ∧ Directed true a b ∧ Move (rule true) s₀ q.1 q.2 := by
  obtain ⟨x,log,t,r,c,g,p,v,m,_,f,_,z,_⟩ := every_order true a k
  obtain ⟨i,j,l⟩ := c.ledger.pure h.pages
  exact ⟨x,log,t,r,c,g,i,j,p,v,m,f,z,l⟩

/-- A specified weak graph run lifts, with its own checkpoints, to a run on
LK*W proofs with a literal LK*W result. -/
theorem weak_specified (a : Supply I) (h : a.Pure)
    (m : CutTree.Trace (rule true) (CutTree.start I) log t) (k : CutTree.Final t Z) :
    ∃ x r, Complete true a (log.map Prod.fst) x log t r ∧ x.Pure ∧ Strict r ∧
      r.cp.toData.Iso Z.toData := by
  obtain ⟨x,r,c,i⟩ := specified_trace a m k
  obtain ⟨u,v,_⟩ := c.ledger.pure h.pages
  exact ⟨x,r,c,u,v,i⟩

/-- Completed programs on LK*W proofs give exactly the weak graph classes. -/
theorem weak_graph_iff (a : Supply I) (h : a.Pure) :
    (∃ X r, Assembled a X ∧ Program true X es (.leaf r) ∧ Strict r ∧
      r.cp.toData.Iso Z.toData) ↔ CutTree.Attains (rule true) (CutTree.start I) es Z := by
  rw [← graph_iff (w:=true) (a:=a)]
  constructor
  · rintro ⟨X,r,g,p,_,i⟩; exact ⟨X,r,g,p,i⟩
  · rintro ⟨X,r,g,p,i⟩
    obtain ⟨_,_,c⟩ := p.complete g
    exact ⟨X,r,g,p,(c.ledger.pure h.pages).2.1,i⟩

end Schedule

end PWS.LKStar.Units.Structural.Gentzen
