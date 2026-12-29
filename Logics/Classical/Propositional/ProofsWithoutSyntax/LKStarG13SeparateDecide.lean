import ProofsWithoutSyntax.LKStarG13Balance
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# G13 E1: the criterion is decided from the tables of the inputs

`decideE1` is a program. Only the links, their places and their edges enter, and every input has
such a table (`has_table`). Two links hang together iff they are connected in a finite graph.
-/

namespace PWS.LKStar.G13

open PWS.LKStar.Formula Hughes Hughes.Linking
open PWS.LKStar.G12.Fibres (indices)
open Perm (Addr ASeq)
open Image (Annals)

def decideBeside : ∀ w p q, Decidable (Beside w p q)
  | d :: w, a :: p, b :: q =>
    haveI := decideBeside w p q
    inferInstanceAs (Decidable (a = b ∧ (a ≠ d ∨ Beside w p q)))
  | [], _, _ => isFalse fun h => h
  | _ :: _, [], _ => isFalse fun h => h
  | _ :: _, _ :: _, [] => isFalse fun h => h

instance (w p q : Path) : Decidable (Beside w p q) := decideBeside w p q

/-- The rests of p and q after w start with different letters. -/
def forks (w p q : Path) : Bool :=
  match p.drop w.length, q.drop w.length with
  | a :: _, b :: _ => decide (w <+: p ∧ w <+: q ∧ b = !a)
  | _, _ => false

lemma forks_iff {w p q : Path} : forks w p q = true ↔ Fork w p q := by
  constructor
  · intro h
    unfold forks at h
    split at h
    · rename_i a p' b q' hp hq
      obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩,rfl⟩ := of_decide_eq_true h
      rw [List.drop_left] at hp hq
      subst hp hq
      exact ⟨a,p',q',rfl,rfl⟩
    · cases h
  · rintro ⟨a,p',q',rfl,rfl⟩
    unfold forks
    rw [List.drop_left,List.drop_left]
    exact decide_eq_true ⟨⟨_,rfl⟩,⟨_,rfl⟩,rfl⟩

instance (w p q : Path) : Decidable (Fork w p q) := decidable_of_iff _ forks_iff

section

variable {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Two links have ends in the same subformula beside w. -/
def common (T : Table κ) (U : Table μ) (i j : Addr) (w : Path) (a b : κ ⊕ μ) : Prop :=
  ∃ s t : Bool, match seat T U i j (a,s), seat T U i j (b,t) with
    | some p, some q => Beside w p q
    | _, _ => False

instance (T : Table κ) (U : Table μ) (i j : Addr) (w : Path) (a b : κ ⊕ μ) :
    Decidable (common T U i j w a b) := by
  unfold common
  haveI : ∀ s t : Bool, Decidable (match seat T U i j (a,s), seat T U i j (b,t) with
      | some p, some q => Beside w p q
      | _, _ => False) := fun s t => by split <;> infer_instance
  infer_instance

/-- The steps between links, as a test. -/
def tie (T : Table κ) (U : Table μ) (i j : Addr) (w : Path) (a b : κ ⊕ μ) : Prop :=
  common T U i j w a b ∨ match a, b with
    | .inl k, .inl l => ∃ s t, T.adj (k,s) (l,t) = true ∧ (T.loc (k,s)).1 ≠ i
    | .inr k, .inr l => ∃ s t, U.adj (k,s) (l,t) = true ∧ (U.loc (k,s)).1 ≠ j
    | _, _ => False

instance (T : Table κ) (U : Table μ) (i j : Addr) (w : Path) (a b : κ ⊕ μ) :
    Decidable (tie T U i j w a b) := by
  unfold tie
  haveI : Decidable (match a, b with
      | .inl k, .inl l => ∃ s t, T.adj (k,s) (l,t) = true ∧ (T.loc (k,s)).1 ≠ i
      | .inr k, .inr l => ∃ s t, U.adj (k,s) (l,t) = true ∧ (U.loc (k,s)).1 ≠ j
      | _, _ => False) := by split <;> infer_instance
  infer_instance

omit [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
lemma tie_spec {T : Table κ} {U : Table μ} {i j : Addr} {w : Path} {a b : κ ⊕ μ} :
    tie T U i j w a b ↔ Tie T U i j w a b := by
  constructor
  · rintro (⟨s,t,h⟩|h)
    · split at h
      · rename_i p q e f
        exact .port (x:=(a,s)) (y:=(b,t)) e f h
      · exact h.elim
    · split at h
      · obtain ⟨s,t,h,n⟩ := h; exact .left (u:=(_,s)) (v:=(_,t)) h n
      · obtain ⟨s,t,h,n⟩ := h; exact .right (u:=(_,s)) (v:=(_,t)) h n
      · exact h.elim
  · rintro (⟨h,n⟩|⟨h,n⟩|⟨h,h',m⟩)
    · exact .inr ⟨_,_,h,n⟩
    · exact .inr ⟨_,_,h,n⟩
    · rename_i x y p q
      refine .inl ⟨x.2,y.2,?_⟩
      rw [show seat T U i j (x.1,x.2) = _ from h,show seat T U i j (y.1,y.2) = _ from h']
      exact m

/-- The finite graph of the steps. -/
def web (T : Table κ) (U : Table μ) (i j : Addr) (w : Path) : SimpleGraph (κ ⊕ μ) :=
  SimpleGraph.fromRel (tie T U i j w)

instance (T : Table κ) (U : Table μ) (i j : Addr) (w : Path) :
    DecidableRel (web T U i j w).Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (tie T U i j w a b ∨ tie T U i j w b a))
    (SimpleGraph.fromRel_adj _ _ _).symm

omit [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
lemma web_spec {T : Table κ} {U : Table μ} {i j : Addr} {w : Path} {a b : κ ⊕ μ} :
    (web T U i j w).Reachable a b ↔ Tied T U i j w a b := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl _
    | cons h _ ih =>
      obtain ⟨_,h|h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
      · exact .trans _ _ _ (.rel _ _ (tie_spec.mp h)) ih
      · exact .trans _ _ _ (.symm _ _ (.rel _ _ (tie_spec.mp h))) ih
  · intro h
    induction h with
    | rel a b h =>
      by_cases e : a = b
      · rw [e]
      · exact (SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨e,.inl (tie_spec.mpr h)⟩))
    | refl => exact .refl _
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k

instance (T : Table κ) (U : Table μ) (i j : Addr) (w : Path) (a b : κ ⊕ μ) :
    Decidable (Tied T U i j w a b) := decidable_of_iff _ web_spec

/-- Only connectives above a leaf in use have to be tested. -/
def separateTest (T : Table κ) (U : Table μ) (i j : Addr) : Prop :=
  (∀ u v, (T.loc u).1 = i → (U.loc v).1 = j → ∀ w ∈ (T.loc u).2.inits, w <+: (U.loc v).2 →
    ¬ Tied T U i j w (.inl u.1) (.inr v.1)) ∧
  (∀ u v, (T.loc u).1 = i → T.adj u v = true → ∀ w ∈ (T.loc u).2.inits,
    Fork w (T.loc u).2 (T.loc v).2 → ¬ Tied T U i j w (.inl u.1) (.inl v.1)) ∧
  ∀ u v, (U.loc u).1 = j → U.adj u v = true → ∀ w ∈ (U.loc u).2.inits,
    Fork w (U.loc u).2 (U.loc v).2 → ¬ Tied T U i j w (.inr u.1) (.inr v.1)

instance (T : Table κ) (U : Table μ) (i j : Addr) : Decidable (separateTest T U i j) := by
  unfold separateTest
  haveI : Decidable (∀ u v, (T.loc u).1 = i → (U.loc v).1 = j → ∀ w ∈ (T.loc u).2.inits,
      w <+: (U.loc v).2 → ¬ Tied T U i j w (.inl u.1) (.inr v.1)) := by
    haveI : ∀ (u : Token κ) (v : Token μ), Decidable (∀ w ∈ (T.loc u).2.inits,
      w <+: (U.loc v).2 → ¬ Tied T U i j w (.inl u.1) (.inr v.1)) := fun u v => List.decidableBAll _ _
    infer_instance
  haveI : Decidable (∀ u v, (T.loc u).1 = i → T.adj u v = true → ∀ w ∈ (T.loc u).2.inits,
      Fork w (T.loc u).2 (T.loc v).2 → ¬ Tied T U i j w (.inl u.1) (.inl v.1)) := by
    haveI : ∀ (u v : Token κ), Decidable (∀ w ∈ (T.loc u).2.inits,
      Fork w (T.loc u).2 (T.loc v).2 → ¬ Tied T U i j w (.inl u.1) (.inl v.1)) :=
        fun u v => List.decidableBAll _ _
    infer_instance
  haveI : Decidable (∀ u v, (U.loc u).1 = j → U.adj u v = true → ∀ w ∈ (U.loc u).2.inits,
      Fork w (U.loc u).2 (U.loc v).2 → ¬ Tied T U i j w (.inr u.1) (.inr v.1)) := by
    haveI : ∀ (u v : Token μ), Decidable (∀ w ∈ (U.loc u).2.inits,
      Fork w (U.loc u).2 (U.loc v).2 → ¬ Tied T U i j w (.inr u.1) (.inr v.1)) :=
        fun u v => List.decidableBAll _ _
    infer_instance
  infer_instance

omit [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
lemma separateTest_iff {T : Table κ} {U : Table μ} {i j : Addr} :
    separateTest T U i j ↔ Separate T U i j := by
  have pre {w p q} (h : Fork w p q) : w ∈ p.inits := by
    obtain ⟨_,_,_,rfl,_⟩ := h
    exact (List.mem_inits _ _).mpr ⟨_,rfl⟩
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun w u v hu hp hv hq => a u v hu hv w ((List.mem_inits _ _).mpr hp) hq,
      fun w u v hu n f => b u v hu n w (pre f) f,fun w u v hu n f => c u v hu n w (pre f) f⟩
  · intro h
    exact ⟨fun u v hu hv w hp hq => h.sides w u v hu ((List.mem_inits _ _).mp hp) hv hq,
      fun u v hu n w _ f => h.first w u v hu n f,fun u v hu n w _ f => h.second w u v hu n f⟩

instance (T : Table κ) (U : Table μ) (i j : Addr) : Decidable (Separate T U i j) :=
  decidable_of_iff _ separateTest_iff

end

variable {Γ Δ : ASeq} {i j : Addr} {P : Annals Γ} {Q : Annals Δ}

/-- **The criterion E1 is decided from finite data**: the tables of the inputs and the two ports. -/
def decideE1 {n m : ℕ} (T : Table (Fin n)) (U : Table (Fin m)) (hP : (ofAnnals P).Shows T)
    (hQ : (ofAnnals Q).Shows U) : Decidable (Separate (indices P) (indices Q) i j) :=
  decidable_of_iff (Separate T U i j) (separate_table hP hQ)

end PWS.LKStar.G13
