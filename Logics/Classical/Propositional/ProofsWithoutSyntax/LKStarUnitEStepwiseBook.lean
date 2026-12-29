import ProofsWithoutSyntax.LKStarUnitEStepwiseBeat
import ProofsWithoutSyntax.LKStarUnitEGentzenBalance
import ProofsWithoutSyntax.LKStarUnitEElementaryConverse

/-! # Panels that only have bookkeeping left

After a frame has returned, G8d may still add copies pointwise, delete
the wires of a damaged tensor one at a time and reattach banks. The
value of this work is a function of the present panel. Every move
keeps it. It is computed without looking at any run. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Redex Tick Steps Fresh SimpleRow Reads Forced remaining)

variable {x y z u v : Slot} {l m d e p q f k a b c g : Rows} {A B : Formula} {K : Set ℕ}

/-! ## The operations are functions -/

/-- The sum of two slots as a function. Two slots of different types
have no sum. The value given to them here is never used. -/
def sum (x y : Slot) : Slot :=
  match x,y with
  | gap _,y => y
  | hit a,gap _ => hit a
  | hit ⟨A,s⟩,hit ⟨B,t⟩ =>
    if h : B = A then hit ⟨A,Atomic.glue A s (h ▸ t)⟩ else hit ⟨A,s⟩

lemma add_eq (h : AddCell x y z) : z = sum x y := by
  cases h with
  | left => rfl
  | right => cases x <;> rfl
  | plus => simp only [sum,dite_true]

lemma add_unique (h : AddCell x y u) (g : AddCell x y v) : u = v :=
  (add_eq h).trans (add_eq g).symm

lemma fold_unique (h : Fold d e k) (g : Fold d e f) : k = f := by
  induction h generalizing f with
  | nil => cases g; rfl
  | cons a _ i => cases g with | cons b j => rw [add_unique a b,i j]

lemma fold_size (h : Fold d e k) : d.length = e.length := by
  have := congrArg List.length h.types.2
  simpa [ctx] using this

lemma slices_unique (s : SimpleRow l) (h : Slices K l m) (g : Slices K l p) : m = p := by
  induction h generalizing p with
  | nil => cases g; rfl
  | @cons x y l m a _ i =>
    cases g with
    | cons b j =>
      obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp s
      have n : (keep K x.draw).support.Nodup := by rw [support_keep]; exact hx.filter _
      rw [Chart.unique n a.spec b.spec,i hl j]

lemma survivor_gap (A : Formula) (l : Rows) : survivor (gap A) l = Set.univ := by
  refine Set.eq_univ_of_univ_subset ((survivor_greatest _ _).2 _ ⟨?_,?_⟩)
  · rw [touches,Cell.draw,keep_empty]; exact inactive_empty
  · exact fun x _ => Gentzen.balanced_all x

lemma keep_all (g : Graph ℕ) : keep Set.univ g = g := by
  simp [keep]

lemma slices_all (s : SimpleRow l) : Slices Set.univ l l := by
  obtain ⟨m,h⟩ := slices_exist (K:=Set.univ) (l:=l) (fun x _ => Gentzen.balanced_all x)
  suffices m = l from this ▸ h
  induction h with
  | nil => rfl
  | @cons x y l m a _ i =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp s
    have n : (keep Set.univ x.draw).support.Nodup := by rw [keep_all]; exact hx
    rw [i hl,Chart.unique n a.spec ⟨rfl,(keep_all _).symm⟩]

lemma prune_blank (s : SimpleRow l) (h : Prune (gap A) l p) : p = l := by
  unfold Prune at h
  rw [survivor_gap] at h
  exact slices_unique s h (slices_all s)

lemma prune_unique (s : SimpleRow l) (h : Prune x l p) (g : Prune x l q) : p = q :=
  slices_unique s h g

lemma split_unique (i : ctx a = ctx b) (e : a ++ c = b ++ g) : a = b ∧ c = g :=
  List.append_inj e (by simpa [ctx] using congrArg List.length i)

/-! ## Panels without a cut -/

/-- Links that only reattach or add copies. -/
def Slack : Link → Prop
  | .push _ | .again _ | .dropL .. | .dropR .. | .weave .. => True
  | _ => False

/-- No cut, no send link and no frame of the strategy is left. The mask
of a damaged tensor may still contain wires that have to go. It lacks
finitely many, and never a wire of the greatest balanced subset. -/
def Book : Panel → Prop
  | .val .. | .zip .. => True
  | .joint x l y m => SimpleRow (x::l) ∧ SimpleRow (y::m)
  | .loss x l K => SimpleRow l ∧ Kᶜ.Finite ∧ survivor x l ⊆ K
  | .one o a => Slack o ∧ Book a
  | _ => False

lemma simple_tail (h : SimpleRow (x::l)) : SimpleRow l :=
  fun y m => h y (List.mem_cons_of_mem _ m)

theorem Redex.book {a b : Panel} (h : Redex a b) (o : Book a) (r : Reads a p k) :
    event a b = .silent ∧ Book b ∧ Reads b p k := by
  cases h with
  | join =>
    obtain ⟨z,rfl,s⟩ := r
    cases s
    exact ⟨rfl,trivial,rfl,rfl⟩
  | @brokenL y l m A =>
    obtain ⟨z,rfl,s⟩ := r
    refine ⟨rfl,⟨trivial,simple_tail o.2,by simp,Set.subset_univ _⟩,?_⟩
    cases s with
    | left _ t => exact ⟨_,_,⟨rfl,fun _ => t⟩,rfl,rfl,rfl⟩
    | @right _ _ _ p B t =>
      obtain rfl := prune_blank (simple_tail o.1) t
      exact ⟨m,[],⟨rfl,fun _ => by
        unfold Prune; rw [survivor_gap]; exact slices_all (simple_tail o.2)⟩,rfl,rfl,rfl⟩
  | @brokenR x l m B =>
    obtain ⟨z,rfl,s⟩ := r
    refine ⟨rfl,⟨trivial,simple_tail o.1,by simp,Set.subset_univ _⟩,?_⟩
    cases s with
    | @left _ _ _ p A t =>
      obtain rfl := prune_blank (simple_tail o.2) t
      exact ⟨l,[],⟨rfl,fun _ => by
        unfold Prune; rw [survivor_gap]; exact slices_all (simple_tail o.1)⟩,rfl,rfl,rfl⟩
    | right _ t => exact ⟨_,_,⟨rfl,fun _ => t⟩,rfl,rfl,rfl⟩
  | delete h =>
    have i := h.safe o.2.2 (survivor_greatest _ _).1
    refine ⟨rfl,⟨o.1,?_,i⟩,r.1,fun _ => r.2 o.2.2⟩
    rw [Elementary.eraseWire,Set.sdiff_eq,Set.compl_inter,compl_compl]
    exact o.2.1.union (Set.finite_singleton _)
  | clear h s =>
    obtain ⟨rfl,t⟩ := r
    have e := Set.Subset.antisymm ((survivor_greatest _ _).2 _ h) o.2.2
    rw [e] at s
    exact ⟨rfl,trivial,slices_unique o.1 (t o.2.2) s,rfl⟩
  | dropL => obtain ⟨_,_,⟨rfl,rfl⟩,_,rfl,rfl⟩ := r; exact ⟨rfl,trivial,rfl,rfl⟩
  | dropR => obtain ⟨_,_,⟨rfl,rfl⟩,_,rfl,rfl⟩ := r; exact ⟨rfl,trivial,rfl,rfl⟩
  | weave i j h s =>
    obtain ⟨_,_,⟨rfl,rfl⟩,w,a,b,c,g,e,d,ha,hb,hc,hg,rfl,t⟩ := r
    obtain ⟨rfl,_⟩ := List.cons.inj e
    obtain ⟨u,v⟩ := split_unique (by rw [ctx_app,ctx_app,i,j,ha,hb]) d
    obtain ⟨rfl,rfl⟩ := split_unique (i.trans ha.symm) u
    obtain ⟨rfl,rfl⟩ := split_unique (h.trans hc.symm) v
    exact ⟨rfl,trivial,rfl,t⟩
  | again => obtain ⟨_,_,⟨rfl,rfl⟩,rfl,t⟩ := r; exact ⟨rfl,trivial,rfl,t⟩
  | nil => obtain ⟨rfl,t⟩ := r; cases t; exact ⟨rfl,trivial,rfl,rfl⟩
  | merge h =>
    obtain ⟨rfl,t⟩ := r
    cases t with
    | cons a t =>
      obtain rfl := add_unique h a
      exact ⟨rfl,⟨trivial,trivial⟩,_,_,⟨rfl,t⟩,rfl,rfl⟩
  | push => obtain ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := r; exact ⟨rfl,trivial,rfl,rfl⟩
  | swap | returnRoute | returnPad | returnPar | returnAdd | second | «seal» =>
    exact o.1.elim
  | _ => exact o.elim

/-- All moves of such a panel are silent and keep its value. -/
theorem Beat.book {j : Label} {a b : Panel} (h : Beat j a b) (o : Book a) (r : Reads a p k) :
    j = .silent ∧ Book b ∧ Reads b p k := by
  induction h generalizing p k with
  | root h => exact Redex.book h o r
  | one _ i =>
    obtain ⟨l,d,r,t⟩ := r
    obtain ⟨e,c,s⟩ := i o.2 r
    exact ⟨e,⟨o.1,c⟩,l,d,s,t⟩
  | left => exact o.elim
  | right => exact o.elim

lemma steps_book {a b : Panel} (h : Steps a b) (o : Book a) (r : Reads a p k) :
    (∃ n, Quiet Beat n a b) ∧ Book b ∧ Reads b p k := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨⟨0,.nil _⟩,o,r⟩
  | head e _ i =>
    obtain ⟨j,e⟩ := beat_iff.mp e
    obtain ⟨rfl,o,r⟩ := e.book o r
    obtain ⟨⟨n,q⟩,t⟩ := i o r
    exact ⟨⟨n+1,.cons e q⟩,t⟩

lemma book_expands {a : Panel} (o : Book a) (r : Reads a p k) : Steps a (.val p k) := by
  induction a generalizing p k with
  | val => obtain ⟨rfl,rfl⟩ := r; exact .refl
  | zip => obtain ⟨rfl,t⟩ := r; exact Elementary.zip_steps _ t
  | joint => obtain ⟨_,rfl,t⟩ := r; exact Elementary.spin_steps t
  | loss => obtain ⟨rfl,t⟩ := r; exact Elementary.clear_steps (t o.2.2) o.2.2
  | one o' a i =>
    obtain ⟨l,d,r,t⟩ := r
    refine (Elementary.under _ (i o.2 r)).trans ?_
    cases o' with
    | push => obtain ⟨rfl,rfl⟩ := t; exact Elementary.step .push
    | again => obtain ⟨rfl,t⟩ := t; exact (Elementary.step .again).trans (Elementary.zip_steps _ t)
    | dropL => obtain ⟨rfl,rfl,rfl⟩ := t; exact Elementary.step .dropL
    | dropR => obtain ⟨rfl,rfl,rfl⟩ := t; exact Elementary.step .dropR
    | weave =>
      obtain ⟨_,_,_,_,_,rfl,rfl,ha,hb,hc,hg,rfl,t⟩ := t
      exact (Elementary.step (.weave ha hb hc hg)).trans (Elementary.zip_steps _ t)
    | _ => exact o.1.elim
  | _ => exact o.elim

/-- The bookkeeping can always be finished. It takes at most `debt a`
silent moves and ends at the value that the panel had from the start. -/
theorem book_steps {a : Panel} (o : Book a) (r : Reads a p k) :
    ∃ n, n ≤ debt a ∧ Quiet Beat n a (.val p k) := by
  obtain ⟨⟨n,q⟩,_⟩ := steps_book (book_expands o r) o r
  exact ⟨n,by have := q.bound; omega,q⟩

/-- A bookkeeping panel is typed by the banks of its value. -/
theorem book_typed {a : Panel} (o : Book a) (r : Reads a p k) :
    Elementary.Typed a (ctx p) (ctx k) := by
  induction a generalizing p k with
  | val => obtain ⟨rfl,rfl⟩ := r; exact .val
  | zip =>
    obtain ⟨rfl,t⟩ := r
    rw [t.types.1]
    exact .zip t.types.2
  | joint =>
    obtain ⟨_,rfl,t⟩ := r
    rw [t.types.2,ctx_cons,ctx_nil,t.types.1]
    exact .joint
  | loss =>
    obtain ⟨rfl,t⟩ := r
    rw [(t o.2.2).types]
    exact .loss o.2.1
  | one o' a i =>
    obtain ⟨l,d,r,t⟩ := r
    refine .one (i o.2 r) ?_
    cases o' with
    | push => obtain ⟨rfl,rfl⟩ := t; exact .push
    | again => obtain ⟨rfl,t⟩ := t; rw [t.types.1,t.types.2]; exact .again
    | dropL => obtain ⟨rfl,rfl,rfl⟩ := t; rw [ctx_app]; exact .dropL
    | dropR => obtain ⟨rfl,rfl,rfl⟩ := t; rw [ctx_app]; exact .dropR
    | weave =>
      obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,t⟩ := t
      rw [t.types.1]
      simp only [ctx_app,ctx_cons,ctx_nil]
      exact .weave t.types.2
    | _ => exact o.1.elim
  | _ => exact o.elim

/-- A bookkeeping panel has one value. -/
theorem book_unique {a : Panel} (o : Book a) (r : Reads a p k) (s : Reads a q f) :
    p = q ∧ k = f := by
  obtain ⟨_,_,t⟩ := steps_book (book_expands o r) o s
  exact ⟨t.1.symm,t.2.symm⟩

end PWS.LKStar.Units.Structural.Stepwise
