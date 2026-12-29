import ProofsWithoutSyntax.LKStarUnitEGentzenSettle

/-! Control of the recursive procedure. Forget payloads such as the
copied proof, the mask and the still unknown result of a first cut.
Allow any finite number of smaller jobs, with repetition. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A B : Formula} {Z : Annals Ω}
  {f : Frame Γ Δ Ω i j A} {p p' : Paper Γ} {q q' : Paper Δ} {r r' : Paper Ω}
  {xs ys zs : List Addr} {a b c : Code} {L M : Seq} {l m : Rows}
  {E : Type} {e : E} {w : Bool}

/-- The finite prelude at an ordinary interface can always include
the explicit E/D normalization path, without changing the chosen result. -/
def Prelude (p u : Paper Γ) : Prop :=
  (∃ w, Weak.WProves w Γ ∧ u.tree = Weak.Full.ofW w) ∧
  Related p u

theorem prelude_exists (p : Paper Γ) : ∃ u, Prelude p u := by
  obtain ⟨w,h,_,d⟩ := Weak.Full.normalize_exc p.proves p.ord
  have k : FProves (Weak.Full.ofW w) Γ :=
    ⟨Weak.Full.ofW_wf h.1,(Weak.Full.ofW_concl h.1).trans h.2.1,h.2.2⟩
  exact ⟨⟨_,k,Weak.Full.ofW_ordinary _⟩,⟨w,h,rfl⟩,related_equations.mpr d⟩

theorem Elim.preludes (h : Elim f p q r) :
    ∃ u v, Prelude p u ∧ Prelude q v ∧ Elim f u v r := by
  obtain ⟨u,a⟩ := prelude_exists p
  obtain ⟨v,b⟩ := prelude_exists q
  exact ⟨u,v,a,b,h.change a.2 b.2 (.refl _)⟩

/-- Only the receiver is inspected during a traversal. -/
def Code.premises : Code → List Code
  | .one | .ax _ | .cut .. => []
  | .ex _ a | .wk _ a | .par a | .ctr a => [a]
  | .mix _ a b | .tensor _ a b => [a,b]

theorem Code.smaller (h : a ∈ b.premises) : sizeOf a < sizeOf b := by
  cases b <;> simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at h
  all_goals first | subst a | rcases h with rfl | rfl
  all_goals simp
  all_goals omega

inductive Job
  | phase (A : Formula)
  | visit (A : Formula) (receiver : Code)

/-- A superset of the possible child calls of Choose, Send and Pairing.
An arbitrary new receiver is allowed after the finite equation choice. -/
inductive Needs : Job → Job → Prop
  | left (A : Formula) (p : Code) : Needs (.visit A p) (.phase A)
  | right (A : Formula) (p : Code) : Needs (.visit A.dual p) (.phase A)
  | premise (A : Formula) {p q : Code} : p ∈ q.premises → Needs (.visit A p) (.visit A q)
  | fst (A B : Formula) (n : ℕ) (p q : Code) :
      Needs (.phase A) (.visit (.conj A B) (.tensor n p q))
  | snd (A B : Formula) (n : ℕ) (p q : Code) :
      Needs (.phase B) (.visit (.conj A B) (.tensor n p q))

def Job.key : Job → ℕ × ℕ
  | .phase A => (2 * rank A + 1, 0)
  | .visit A p => (2 * rank A, sizeOf p)

theorem call_termination : WellFounded Needs := by
  refine (InvImage.wf Job.key (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf).mono ?_
  intro x y h
  cases h with
  | left => exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  | right A p =>
    apply Prod.Lex.left
    change 2 * rank A.dual < 2 * rank A + 1
    rw [rank_dual]
    exact Nat.lt_succ_self _
  | premise _ h => exact Prod.Lex.right _ (Code.smaller h)
  | fst A B n p q =>
    apply Prod.Lex.left
    change 2 * rank A + 1 < 2 * rank (conj A B)
    rw [rank]; omega
  | snd A B n p q =>
    apply Prod.Lex.left
    change 2 * rank B + 1 < 2 * rank (conj A B)
    rw [rank]; omega

/-- Replace the current job by a finite list of child jobs. This
allows a traversal of both branches followed by either principal order. -/
inductive Dispatch : List Job → List Job → Prop
  | push {x : Job} {l r : List Job} : (∀ y ∈ l, Needs y x) → Dispatch (l ++ r) (x::r)

theorem dispatch_termination : WellFounded Dispatch := by
  suffices add : ∀ x r, Acc Dispatch r → Acc Dispatch (x::r) by
    constructor
    intro r
    induction r with
    | nil => exact .intro _ (by intro _ h; cases h)
    | cons x _ i => exact add x _ i
  intro x
  induction x using call_termination.induction with
  | h x ih =>
    intro r hr
    constructor
    intro z k
    cases k with
    | @push _ l _ e =>
      induction l with
      | nil => exact hr
      | cons y ys i =>
        exact ih y (e y (by simp)) _ (i fun t h => e t (by simp [h]))

theorem charges_pos {w : Mask} (h : busy w = true) : 0 < charges w := by
  induction w with
  | nil => cases h
  | cons x w i =>
    rcases x with ⟨_,_|_⟩
    · exact i h
    · exact Nat.zero_lt_succ _

/-- The progress bit cannot be set by an empty packet or a conversion. -/
theorem Step.active {k : Bool} (h : Step k L a b) (u : k = true) : 0 < a.cuts := by
  induction h with
  | eqn | turn => contradiction
  | dropL | dropR | first | second => exact Nat.zero_lt_succ _
  | layer _ d g =>
    rw [packet_count d g]
    exact charges_pos u
  | under s _ i =>
    have z := i u
    cases s <;> simp only [Code.cuts] <;> omega

theorem Motion.active {k : Bool} {x y : Term E Γ}
    (h : Motion w k x y) (u : k = true) : 0 < x.cuts := by
  induction h with
  | eqn | trim | enter | leave => contradiction
  | inside _ t => exact t.active u
  | left | right => exact Nat.zero_lt_succ _

lemma charges_append (w t : Mask) : charges (w ++ t) = charges w + charges t := by
  induction w with
  | nil => simp [charges]
  | cons x w i =>
    rcases x with ⟨_,_|_⟩ <;> simp only [List.cons_append,charges,i]
    omega

lemma charges_perm {w t : Mask} (h : w.Perm t) : charges w = charges t := by
  induction h with
  | nil => rfl
  | cons x _ i => rcases x with ⟨_,_|_⟩ <;> simp only [charges,i]
  | swap a b =>
    rcases a with ⟨_,_|_⟩ <;> rcases b with ⟨_,_|_⟩ <;> rfl
  | trans _ _ i j => exact i.trans j

lemma Layer.passive {w : Mask} (h : Layer A M c w a b) (g : Free c (A.dual::M))
    (z : busy w = false) : (packet A M c w a).cuts = b.cuts := by
  cases h with
  | plugL | plugR | split | focus => cases z
  | ex s w p =>
    simp only [packet,stack_count g,Code.cuts,charges_perm (s.perm w)]
  | one | ax | wk | par | ctr =>
    simp only [packet,stack_count g,Code.cuts,Code.cuts_fill,charges]
  | mix | tensor =>
    simp only [packet,stack_count g,Code.fuse,Code.rebuild,Code.combine,
      Code.cuts_collect,Code.weave,Code.cuts,charges,charges_append]
    exact Nat.add_add_add_comm _ _ _ _

theorem Step.passive {k : Bool} (h : Step k L a b) (u : k = false) : a.cuts = b.cuts := by
  induction h with
  | eqn e => exact e.src.zero.trans e.dst.zero.symm
  | turn => simp [Code.cuts, Nat.add_comm]
  | layer _ _ g h _ => exact h.passive g u
  | under s _ i =>
    have d := i u
    cases s <;> simp only [Code.cuts,d]
  | _ => contradiction

theorem Motion.passive {k : Bool} {x y : Term E Γ}
    (h : Motion w k x y) (u : k = false) : x.cuts = y.cuts := by
  induction h with
  | eqn | trim => rfl
  | enter _ _ _ _ _ _ h g => simp [Term.cuts,Code.cuts,h.zero,g.zero]
  | leave _ h => exact h.zero
  | inside _ t => exact t.passive u
  | left _ _ _ _ _ i | right _ _ _ _ _ i => simp only [Term.cuts,i u]

theorem reach_context_right {Ξ : ASeq} {p₀ p₁ : Paper Ξ} (C : Weak.Full.Context)
    (a : C.Ordinary) (h : Related p₀ p₁) (b : FProves (C.plug p₀.tree) Δ) :
    ∃ k : FProves (C.plug p₁.tree) Δ, ∀ (p : Paper Γ) (Z : Annals Ω),
      Reach f p ⟨_,b,(Weak.Full.Context.ordinary_plug a).mpr p₀.ord⟩ Z ↔
      Reach f p ⟨_,k,(Weak.Full.Context.ordinary_plug a).mpr p₁.ord⟩ Z := by
  obtain ⟨k,e⟩ := h.context C a b
  exact ⟨k,fun p Z => reach_congr (.refl p) e (iso_refl Z.toData)⟩

end PWS.LKStar.Units.Structural.Gentzen
