import ProofsWithoutSyntax.LKStarElementaryProgress
import ProofsWithoutSyntax.LKStarCompoundLinked

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell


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

theorem send_returns_iff (a : z.ty = A.dual) (h : Sound (z::f)) (g : Sound (input w))
    (r : rank A ≤ n+1) (u : Positive A) :
    (∃ p k, Steps (.send n A z f w) (.val p k)) ↔ Proper A w := by
  constructor
  · rintro ⟨p,k,q⟩
    exact return_proper (R:=run forest n) (z:=z) (f:=f) (p:=p) (k:=k)
      (steps_back q (p:=p) (k:=k) ⟨rfl,rfl⟩)
  intro i
  obtain ⟨p,k,q⟩ := g.factor.sweep (run_correct n).1 (run_correct n).2
    a h u (Nat.lt_succ_of_le r) rfl i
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

end PWS.LKStar.Elementary
