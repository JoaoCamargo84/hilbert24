import ProofsWithoutSyntax.LKStarUnitECompoundSweepTotal

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Arbitrary finite formula rank -/

open Cell

lemma rank_dual (A : Formula) : rank A.dual = rank A := by
  induction A <;> simp_all [dual,rank]

def Receive (o : Ops) (R : Cut) : Cut := fun x l y m p q =>
  Positive x.ty ∧ Sweep o R x.ty y m ((x,true)::quiet l) p q

inductive Round (o : Ops) (R : Cut) : Cut
  | erase {x y : Slot} {l m p q : Rows} : Erase x l y m p q → Round o R x l y m p q
  | left {x y : Slot} {l m p q : Rows} : x.val ≠ none → y.val ≠ none →
      Receive o R x l y m p q → Round o R x l y m p q
  | right {x y : Slot} {l m p q : Rows} : x.val ≠ none → y.val ≠ none →
      Receive o R y m x l q p → Round o R x l y m p q

def run (o : Ops) : ℕ → Cut
  | 0 => fun _ _ _ _ _ _ => False
  | n+1 => Round o (run o n)

def Calculate (o : Ops) : Cut := fun x l => run o (rank x.ty) x l

variable {R : Cut} {x y : Slot} {l m p q : Rows} {n : ℕ}

lemma turn (e : y.ty = x.ty.dual) : x.ty = y.ty.dual := by simp [e]

lemma Receive.safe (s : Safe R) : Safe (Receive forest R) := by
  rintro x l y m p q ⟨_,h⟩ e _ t
  simpa using h.safe s e t

lemma Round.safe (s : Safe R) : Safe (Round forest R) := by
  intro x l y m p q h e i j
  cases h with
  | erase g => exact erase_safe g e i j
  | left _ _ g => exact Receive.safe s g e i j
  | right _ _ g =>
    obtain ⟨a,b,h⟩ := Receive.safe s g (turn e) j i
    exact ⟨b,a,h.perm List.perm_append_comm⟩

lemma Receive.total (s : Safe R) (t : TotalBelow R n) (k : rank x.ty < n+1)
    (e : y.ty = x.ty.dual) (i : Sound (x :: l)) (j : Sound (y :: m))
    (u : Positive x.ty) (r : x.val ≠ none) (r' : y.val ≠ none) :
    ∃ p q, Receive forest R x l y m p q := by
  obtain ⟨p,q,h⟩ := i.factor.sweep s t (fun _ => r') e j u k (w:=(x,true)::quiet l) (by simp) (by simp [r])
  exact ⟨_,_,u,h⟩

lemma Round.total (s : Safe R) (t : TotalBelow R n) : TotalBelow (Round forest R) (n+1) := by
  intro x l y m k e i j
  cases x with
  | gap => exact ⟨_,_,.erase (.left ..)⟩
  | hit x =>
    cases y with
    | gap => exact ⟨_,_,.erase (.right ..)⟩
    | hit y =>
      by_cases g : Positive (hit x).ty
      · obtain ⟨_,_,h⟩ := Receive.total s t k e i j g (by simp [Cell.val])
          (by simp [Cell.val])
        exact ⟨_,_,.left (by simp [Cell.val]) (by simp [Cell.val]) h⟩
      have u : Positive (hit y).ty := by
        rw [e]
        cases h : (hit x).ty <;> simp_all [Positive,dual]
      obtain ⟨_,_,h⟩ := Receive.total s t (by rw [e,rank_dual]; exact k) (turn e) j i u
        (by simp [Cell.val]) (by simp [Cell.val])
      exact ⟨_,_,.right (by simp [Cell.val]) (by simp [Cell.val]) h⟩

theorem run_correct (n : ℕ) : Safe (run forest n) ∧ TotalBelow (run forest n) (n+1) := by
  induction n with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ h; exact False.elim h
    intro x l y m h
    have := rank_pos x.ty
    omega
  | succ n ih => exact ⟨Round.safe ih.1,Round.total ih.1 ih.2⟩

theorem calculate_safe : Safe (Calculate forest) :=
  fun {x _ _ _ _ _} => (run_correct (rank x.ty)).1

theorem calculate_total (e : y.ty = x.ty.dual) (i : Sound (x :: l)) (j : Sound (y :: m)) :
    ∃ p q, Calculate forest x l y m p q :=
  (run_correct (rank x.ty)).2 (Nat.lt_succ_self _) e i j

end PWS.LKStar.Units.Structural.Compound
