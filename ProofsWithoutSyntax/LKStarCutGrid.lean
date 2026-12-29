import ProofsWithoutSyntax.LKStarCutPair

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Both orientations over the same two tensor occurrences -/

namespace Grid

def side (s : Bool) : Port :=
  ⟨ctx s,[2],0,s,by cases s <;> rfl,input s,Bool,(coordinates s).choose⟩

lemma used (s i : Bool) : (side s).used i :=
  congrArg Site.z ((coordinates s).choose_spec.1 i)

lemma branch (s i : Bool) : ((side s).tip (i,!s)).z = w s :=
  congrArg Site.z ((coordinates s).choose_spec.2.1 i)

lemma partner_adj (s i j : Bool) :
    (side s).g.Adj (i,!s) (j,!s) ↔ i ≠ j := by
  have p : (side s).g.Adj (false,!s) (true,!s) := (coordinates s).choose_spec.2.2
  cases i <;> cases j
  · simp
  · exact iff_of_true p (by decide)
  · exact iff_of_true p.symm (by decide)
  · simp

def hits (s : Bool) : Bool ≃ (side s).Hit where
  toFun i := ⟨i,used s i⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

lemma mult (s : Bool) : (side s).mult = 2 := by
  rw [Port.mult,Nat.card_congr (hits s).symm]
  simp

lemma residual (s : Bool) {z : Addr} (n : z ≠ (side s).x) (m : (side s).Γ z ≠ none) :
    z = w s := by
  change z ≠ [2] at n
  change ctx s z ≠ none at m
  by_contra k
  simp [ctx,Perm.axOp,n,k] at m

lemma goal_eq (s : Bool) : goal (w s) = some (tensor s) := by cases s <;> rfl

lemma frame (s : Bool) : Frame (side s) (side (!s)) goal where
  atom := rfl
  sign := rfl
  left := by
    intro z n m
    have e := residual s n m
    subst z
    cases s <;> rfl
  right := by
    intro z n m
    have e := residual (!s) n m
    subst z
    cases s <;> rfl
  apart := by
    intro z n m a b
    have e := (residual s n m).symm.trans (residual (!s) a b)
    cases s <;> contradiction
  cover := by
    intro z m
    have e : z = [0] ∨ z = [1] := by
      by_contra! k
      simp [goal,Perm.axOp,k] at m
    rcases e with rfl|rfl <;> cases s
    · left; exact ⟨by decide,fun e => by cases e⟩
    · right; exact ⟨by decide,fun e => by cases e⟩
    · right; exact ⟨by decide,fun e => by cases e⟩
    · left; exact ⟨by decide,fun e => by cases e⟩

lemma ok (s : Bool) : Allowed (side s) (side (!s)) :=
  fun _ => ⟨hits (!s) false⟩

def out (s : Bool) := compose (frame s) (ok s)

theorem input_joins (s : Bool) : joins (side s).X = 1 := by
  have a : StrongAt (side s).X 0 := free s
  have c : Nat.card (side s).X.W = 4 := by
    rw [Nat.card_congr (side s).d.e.symm]
    change Nat.card (Bool × Bool) = 4
    simp
  have k := a.data.2.2
  omega

lemma part_at (s t : Bool) : part (side s) (w t) = if s = t then 1 else 0 := by
  split
  next e =>
    subst t
    have a := input_joins s
    rw [part_sum, finsum_eq_single (part (side s)) (w s)
      (fun z ne => part_none (fun n m => ne (residual s n m)))] at a
    exact a
  next ne =>
    apply part_none
    intro n m
    have e := residual s n m
    cases s <;> cases t <;> contradiction

lemma test (s : Bool) : JoinOK (side s).X := (free s).data.2.1

theorem counts (s : Bool) :
    Nat.card (out s).W = 8 ∧ joins (out s) = 3 ∧ (∀ k, StrongAt (out s) k ↔ k = 0) := by
  have j : joins (out s) = 3 := by
    rw [out,compose_joins _ _ (test s) (test (!s)),input_joins,input_joins,mult]
  have f (k) : StrongAt (out s) k ↔ k = 0 := by
    rw [out,compose_mixes_iff _ _ incomp (free s) (free (!s))]
    simp
  have c := ((f 0).mpr rfl).data.2.2
  rw [j] at c
  exact ⟨c,j,f⟩

lemma local_count (s t : Bool) :
    localJoins (out s).C (tensor t) (row (out s).h (w t)) =
    if s = t then 1 else 2 := by
  have e := (frame_row (frame s) (ok s) (test s) (test (!s)) (goal_eq t)).2
  rw [part_at,part_at,mult] at e
  cases s <;> cases t <;> exact e

theorem orientations_distinct : ¬ (out false).toData.Iso (out true).toData := by
  rintro ⟨e,a,_,m⟩
  have j : localJoins (out false).C (tensor false) (row (out false).h (w false)) =
      localJoins (out true).C (tensor false) (row (out true).h (w false)) := by
    apply localJoins_map e a
    intro u p
    have eq : (out true).h (e u) = (out false).h u := m u
    unfold row
    erw [eq]
  rw [local_count,local_count] at j
  contradiction

end Grid

end PWS.LKStar.Atomic
