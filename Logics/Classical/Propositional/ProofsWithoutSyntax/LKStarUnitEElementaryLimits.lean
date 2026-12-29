import ProofsWithoutSyntax.LKStarUnitEElementaryProgress
import ProofsWithoutSyntax.LKStarUnitECompoundLinked
import ProofsWithoutSyntax.LKStarUnitECompoundPanel

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell


/-! # Scope of the normalisation theorem

Marking a blank summand is a legal local factorisation. It cannot occur
in a traversal with a return. Such a move can be repeated indefinitely,
even with every routing rule switched off. -/

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


theorem return_proper {R : Cut} (h : Sweep forest R A z f w p k) : Proper A w := by
  induction h with
  | ax => simp [Proper]
  | plugL _ g | plugR _ g => simp [Proper,forest,Cell.ty,Cell.val,atom,g]
  | one => simp [Proper]
  | perm e _ ih => exact fun _ hx => ih _ ((route_perm e).mem_iff.mpr hx)
  | gap _ _ ih | par _ ih | sum _ _ _ ih => simpa using ih
  | split g _ ih =>
    change AddCell _ _ _ at g
    cases g with
    | left => simp [Cell.val] at ih
    | right => simp [Cell.val] at ih
    | plus =>
      simp only [proper_true,Cell.ty,Cell.val] at ih ⊢
      exact ⟨⟨ih.1.1,by simp⟩,ih.2.2⟩
  | mix _ _ _ i j => exact proper_app.mpr ⟨i,j⟩
  | tensor _ _ _ i j => exact proper_false.mpr (proper_app.mpr
      ⟨proper_false.mp i,proper_false.mp j⟩)
  | fire h _ _ _ i j =>
    exact proper_true.mpr ⟨⟨h,by simp [forest,Cell.val]⟩,
      proper_app.mpr ⟨proper_false.mp i,proper_false.mp j⟩⟩

/-- With truth as the cut formula no mark can be consumed, since the other
side of the cut is falsum. This is the one new condition for units. -/
theorem return_unmarked {R : Cut} (h : Sweep forest R A z f w p k) (e : A = top) :
    ∀ x, (x,true) ∉ w := by
  induction h with
  | one | ax => simp
  | plugL _ g | plugR _ g => cases g.trans e
  | perm r _ ih => exact fun x m => ih x ((route_perm r).mem_iff.mpr m)
  | gap _ _ ih => simpa using ih
  | par _ ih | sum _ _ _ ih => simpa using ih
  | split _ _ ih => exact (ih _ List.mem_cons_self).elim
  | mix _ _ _ i j => exact fun x m => (List.mem_append.mp m).elim (i x) (j x)
  | tensor _ _ _ i j =>
    simp only [List.mem_cons,Prod.mk.injEq,Bool.true_eq_false,and_false,false_or] at i j ⊢
    exact fun x m => (List.mem_append.mp m).elim (i x) (j x)
  | fire g => cases g.trans e

/-- Without marks the cut formula and the other premise play no part. -/
lemma sweep_unmarked {R : Cut} (h : Sweep forest R A z f w p k) (q : ∀ x, (x,true) ∉ w)
    (C : Formula) (v : Slot) : Sweep forest R C v f w p k := by
  induction h with
  | one i => exact .one i
  | ax a i => exact .ax a i
  | plugL | plugR => simp at q
  | perm r _ ih => exact .perm r (ih fun x m => q x ((route_perm r).mem_iff.mp m))
  | gap B _ ih => exact .gap B (ih fun x m => q x (List.mem_cons_of_mem _ m))
  | par _ ih => exact .par (ih (by simpa using q))
  | sum a b _ ih => exact .sum a b (ih (by simpa using q))
  | split => exact (q _ List.mem_cons_self).elim
  | mix _ _ o i j =>
    exact .mix (i fun x m => q x (List.mem_append_left _ m))
      (j fun x m => q x (List.mem_append_right _ m)) o
  | tensor _ _ o i j =>
    refine .tensor (i fun x m => ?_) (j fun x m => ?_) o
    · exact q x (List.mem_cons_of_mem _ (List.mem_append_left _ (by simpa using m)))
    · exact q x (List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa using m)))
  | fire => exact (q _ List.mem_cons_self).elim

/-- The marks from which a send can return. -/
def Productive (A : Formula) (w : Marks) : Prop :=
  Proper A w ∧ (A = top → ∀ x, (x,true) ∉ w)

theorem send_returns_iff (a : z.ty = A.dual) (h : Sound (z::f)) (g : Sound (input w))
    (r : rank A ≤ n+1) (u : Positive A) :
    (∃ p k, Steps (.send n A z f w) (.val p k)) ↔ Productive A w := by
  constructor
  · rintro ⟨p,k,q⟩
    have s : Sweep forest (run forest n) A z f w p k :=
      steps_back q (p:=p) (k:=k) ⟨rfl,rfl⟩
    exact ⟨return_proper s,return_unmarked s⟩
  rintro ⟨i,o⟩
  by_cases e : A = top
  · subst e
    have v : Sound (gap (lit 0 true) :: f) := by
      rw [bot_gap (x:=z) a] at h
      exact h.ungap.gap _
    obtain ⟨p,k,q⟩ := g.factor.sweep (z:=gap (lit 0 true)) (A:=lit 0 false)
      (run_correct n).1 (run_correct n).2 (fun h => by cases h) rfl v trivial
      (Nat.lt_succ_of_le (by simp [rank])) rfl
      (fun x m => (o rfl x m).elim)
    exact ⟨p,k,send_steps (run_steps _) (sweep_unmarked q (o rfl) _ _)⟩
  obtain ⟨p,k,q⟩ := g.factor.sweep (run_correct n).1 (run_correct n).2
    (fun h => (e h).elim) a h u (Nat.lt_succ_of_le r) rfl i
  exact ⟨p,k,send_steps (run_steps _) q⟩

def extraMarks (x : Slot) (w : Marks) : ℕ → Marks
  | 0 => (x,true)::w
  | i+1 => (gap x.ty,true)::extraMarks x w i

def extra (n : ℕ) (x z : Slot) (f : Rows) (w : Marks) (i : ℕ) : Panel :=
  .send n x.ty z f (extraMarks x w i)

theorem extra_step (i : ℕ) : Redex (extra n x z f w i) (extra n x z f w (i+1)) := by
  cases i with
  | zero => exact .split (.left x)
  | succ => exact .split (.left (gap x.ty))

theorem extra_no_return (i : ℕ) : ¬ Steps (extra n x z f w (i+1)) (.val p k) := by
  intro h
  have g : Sweep forest (run forest n) x.ty z f (extraMarks x w (i+1)) p k :=
    steps_back h (p:=p) (k:=k) ⟨rfl,rfl⟩
  exact (proper_true.mp (return_proper g)).1.2 rfl

/- The very same opening of linked example C admits both the
eight-vertex result and an infinite sequence of growing mark lists. -/
open Compound.Examples in
theorem linked_limits :
    let a := Panel.cut 3 bothPQ ctxC full supply
    Steps a (.val outC doubles) ∧
    ∃ b : ℕ → Panel, Redex a (b 0) ∧ (∀ i, Redex (b i) (b (i+1))) ∧
      ∀ i p k, ¬ Steps (b (i+1)) (.val p k) := by
  refine ⟨run_steps 3 copying_step,extra 2 bothPQ full supply (quiet ctxC),?_,
    fun i => extra_step i,fun i _ _ => extra_no_return i⟩
  exact .left (by simp [Cell.val]) (by simp [full,Compound.par,Cell.val]) True.intro

/-! ## Ports carried by singletons alone

A live truth constant faces falsum, which has no proof tree at all. So a
port whose drawing uses only singletons always faces a blank port and the
box has exactly one step, the erasure. Divergence needs a colour pair. -/

/-- When both ports are live some literal leaf of the port is used. -/
theorem literal_wire : ∀ (A : Formula) (t : Tree ℕ A) (_ : Tree ℕ A.dual),
    (literals A t).Nonempty
  | .lit .., t, _ => Multiset.exists_mem_of_ne_zero (Expansion.nonempty (α:=ℕ) t)
  | .top, _, u => nomatch u
  | .bot, t, _ => nomatch t
  | .conj A B, t, u => by
    obtain ⟨⟨a,b⟩,h⟩ := Multiset.exists_mem_of_ne_zero
      (Expansion.nonempty (α:=Tree ℕ A × Tree ℕ B) t)
    cases u with
    | left c => obtain ⟨i,k⟩ := literal_wire A a c; exact ⟨i,_,h,.inl k⟩
    | right c => obtain ⟨i,k⟩ := literal_wire B b c; exact ⟨i,_,h,.inr k⟩
    | both c _ => obtain ⟨i,k⟩ := literal_wire A a c; exact ⟨i,_,h,.inl k⟩
  | .disj A B, t, u => by
    obtain ⟨⟨c,d⟩,h⟩ := Multiset.exists_mem_of_ne_zero
      (Expansion.nonempty (α:=Tree ℕ A.dual × Tree ℕ B.dual) u)
    cases t with
    | left a => obtain ⟨i,k⟩ := literal_wire A a c; exact ⟨i,k⟩
    | right a => obtain ⟨i,k⟩ := literal_wire B a d; exact ⟨i,k⟩
    | both a _ => obtain ⟨i,k⟩ := literal_wire A a c; exact ⟨i,.inl k⟩

/-- A live port using only truth leaves faces a blank port. -/
theorem singleton_opposite (h : y.ty = x.ty.dual) (a : x.val ≠ none) (b : lits x = ∅) :
    y = gap x.ty.dual := by
  cases x with
  | gap => exact (a rfl).elim
  | hit j =>
    cases y with
    | gap => exact congrArg gap h
    | hit k =>
      obtain ⟨A,t⟩ := j
      obtain ⟨B,u⟩ := k
      cases h
      obtain ⟨i,m⟩ := literal_wire A t u
      exact (Set.notMem_empty i (b ▸ m)).elim

lemma val_stuck : ¬ Tick (.val p k) (.val q f) ∧ ∀ b, ¬ Tick (.val p k) b := by
  have a (b) : ¬ Tick (.val p k) b := by
    intro h
    cases h with
    | root r => cases r
  exact ⟨a _,a⟩

/-- A panel opened at a port without literal wires has exactly one step,
which erases that port. There is nothing to restrict and no divergence. -/
theorem singleton_panel (h : y.ty = x.ty.dual) (a : x.val ≠ none) (b : lits x = ∅) (c : Panel) :
    Tick (.cut (n+1) x l y m) c ↔ c = .val (blanks (ctx l)) m := by
  obtain rfl := singleton_opposite h a b
  constructor
  · intro t
    cases t with
    | root r =>
      cases r with
      | eraseL => exact (a rfl).elim
      | eraseR => rfl
      | left _ k => exact (k rfl).elim
      | right _ k => exact (k rfl).elim
  · rintro rfl
    exact .root .eraseR

/-- An opened panel has an infinite path exactly when both of its ports
are live. The strategy avoids every such path. -/
theorem diverges_iff (h : y.ty = x.ty.dual) :
    (∃ b : ℕ → Panel, b 0 = .cut (n+1) x l y m ∧ ∀ i, Tick (b i) (b (i+1))) ↔
      x.val ≠ none ∧ y.val ≠ none := by
  constructor
  · rintro ⟨b,e,t⟩
    have k := t 0
    rw [e] at k
    have g := t 1
    generalize b (0+1) = c at k g
    cases k with
    | root r =>
      cases r with
      | eraseL => exact (val_stuck (q:=[]) (f:=[])).2 _ g |>.elim
      | eraseR => exact (val_stuck (q:=[]) (f:=[])).2 _ g |>.elim
      | left a c => exact ⟨a,c⟩
      | right a c => exact ⟨a,c⟩
  · rintro ⟨a,b⟩
    by_cases p : Positive x.ty
    · refine ⟨fun i => match i with
        | 0 => .cut (n+1) x l y m
        | i+1 => extra n x y m (quiet l) i,rfl,fun i => ?_⟩
      cases i with
      | zero => exact .root (.left a b p)
      | succ i => exact .root (extra_step i)
    · have q : Positive y.ty := by
        rw [h]
        cases e : x.ty <;> simp_all [Positive,dual]
      refine ⟨fun i => match i with
        | 0 => .cut (n+1) x l y m
        | i+1 => .one .swap (extra n y x l (quiet m) i),rfl,fun i => ?_⟩
      cases i with
      | zero => exact .root (.right a b q)
      | succ i => exact .one (.root (extra_step i))

end PWS.LKStar.Units.Structural.Elementary
