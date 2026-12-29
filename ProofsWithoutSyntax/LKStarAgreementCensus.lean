import ProofsWithoutSyntax.LKStarHughesNamed
import ProofsWithoutSyntax.LKStarHughesExact

/-!
# Counting results

`census` evaluates all results of Hughes's cut elimination at the cuts of a list and counts
them up to isomorphism, and also those that need a Mix rule. Every number of the theorems comes
from a complete list of pairwise non-isomorphic results.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open Image (Annals)
open Atomic (StrongAt)

/-- Each cut of the list L has a complete list of results for the relation Rel. The lists have
a entries in all, and b of these need a Mix rule. -/
structure Census (Rel : ∀ k : Trial, k.Cut → Annals k.rest → Prop) (L : List Trial) (a b : ℕ) :
    Prop where
  lists : ∃ Ls : List (List (ℕ × ℕ)),
    List.Forall₂ (fun k l => ∃ c : k.Cut, Lists (Rel k c) l) L Ls ∧
      (Ls.map List.length).sum = a ∧
        (Ls.map fun l => l.countP fun n => decide (n.2 ≠ 0)).sum = b

namespace Census

variable {Rel : ∀ k : Trial, k.Cut → Annals k.rest → Prop} {L M : List Trial} {a b a' b' : ℕ}

lemma append (h : Census Rel L a b) (k : Census Rel M a' b') :
    Census Rel (L ++ M) (a + a') (b + b') := by
  obtain ⟨Ls,p,rfl,rfl⟩ := h
  obtain ⟨Ms,q,rfl,rfl⟩ := k
  exact ⟨Ls ++ Ms,List.rel_append p q,by simp,by simp⟩

lemma none (L : List Trial) : Census Rel (L.take 0) 0 0 := ⟨[],.nil,rfl,rfl⟩

lemma take {m n : ℕ} (h : Census Rel (L.take n) a b) (k : Census Rel ((L.drop n).take m) a' b') :
    Census Rel (L.take (n + m)) (a + a') (b + b') := by
  rw [List.take_add]
  exact h.append k

/-- If all results that were counted need a Mix rule, then every result does. -/
theorem mix (h : Census Rel L a a) : ∀ k ∈ L, ∃ c : k.Cut, ∀ Z, Rel k c Z → ¬ StrongAt Z 0 := by
  obtain ⟨Ls,p,e,d⟩ := h
  suffices ∀ l ∈ Ls, ∀ n ∈ l, n.2 ≠ 0 by
    intro k m
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    have len := p.length_eq
    obtain ⟨c,s⟩ := (List.forall₂_iff_get.mp p).2 i hi (len ▸ hi)
    refine ⟨c,fun Z z free => ?_⟩
    obtain ⟨n,o,_,q⟩ := s.entry z
    exact this _ (List.getElem_mem _) n o ((q 0).mp free).symm
  clear p
  subst e
  induction Ls with
  | nil => simp
  | cons l Ls ih =>
    simp only [List.map_cons,List.sum_cons] at d
    have u : l.countP (fun n => decide (n.2 ≠ 0)) ≤ l.length := List.countP_le_length
    have v : (Ls.map fun l => l.countP fun n => decide (n.2 ≠ 0)).sum ≤
        (Ls.map List.length).sum := List.sum_le_sum fun _ _ => List.countP_le_length
    have w : l.countP (fun n => decide (n.2 ≠ 0)) = l.length := by omega
    refine List.forall_mem_cons.mpr ⟨fun n m => ?_,ih (by omega)⟩
    exact of_decide_eq_true (List.countP_eq_length.mp w n m)

end Census

namespace Eval

/-- The numbers of all results and of those with a Mix rule, if every cut has a list. -/
def census (g : (ℕ → Formula) → Tab → Tab) (L : List Trial) : Option (ℕ × ℕ) :=
  List.rec (some (0,0)) (fun k _ r => Option.rec none (fun s => Option.rec none (fun l =>
    some (Nat.add (Eval.size l) s.1,
      Nat.add (Eval.size (sift (fun n : ℕ × ℕ => cond (Nat.beq n.2 0) false true) l)) s.2))
        (listing g k)) r) L

theorem census_spec {g : (ℕ → Formula) → Tab → Tab}
    {Rel : ∀ k : Trial, k.Cut → Annals k.rest → Prop}
    (spec : ∀ {k l}, listing g k = some l → ∃ c : k.Cut, Lists (Rel k c) l) {L : List Trial}
    {a b : ℕ} (h : census g L = some (a,b)) : Census Rel L a b := by
  induction L generalizing a b with
  | nil => cases h; exact ⟨[],.nil,rfl,rfl⟩
  | cons k L ih =>
    have step (r) (e : census g L = r) : census g (k :: L) = Option.rec none (fun s =>
      Option.rec none (fun l => some (Nat.add (Eval.size l) s.1,
        Nat.add (Eval.size (sift (fun n : ℕ × ℕ => cond (Nat.beq n.2 0) false true) l)) s.2))
          (listing g k)) r := by rw [← e]; rfl
    cases e : census g L with
    | none => rw [step _ e] at h; cases h
    | some s =>
      rw [step _ e] at h
      cases v : listing g k with
      | none => rw [v] at h; cases h
      | some l =>
        rw [v] at h
        cases h
        obtain ⟨Ls,p,x,y⟩ := ih e
        refine ⟨l :: Ls,.cons (spec v) p,?_,?_⟩
        · rw [List.map_cons,List.sum_cons,x]
          exact congrArg (· + _) (size_eq l).symm
        · rw [List.map_cons,List.sum_cons,y]
          refine congrArg (· + _) ?_
          rw [size_eq,sift_eq,List.countP_eq_length_filter]
          refine congrArg List.length (List.filter_congr fun n _ => ?_)
          by_cases q : n.2 = 0
          · rw [beq_iff.mpr q]; simp [q]
          · rw [beq_false.mpr q]; simp [q]

theorem early_census {L : List Trial} {a b : ℕ} (h : census hub L = some (a,b)) :
    Census (fun k c => Trial.Early (k:=k) c) L a b := census_spec Trial.early_lists h

theorem late_census {L : List Trial} {a b : ℕ} (h : census (fun _ T => T) L = some (a,b)) :
    Census (fun k c => Trial.Late (k:=k) c) L a b := census_spec Trial.late_lists h

end Eval

end PWS.LKStar.Hughes
