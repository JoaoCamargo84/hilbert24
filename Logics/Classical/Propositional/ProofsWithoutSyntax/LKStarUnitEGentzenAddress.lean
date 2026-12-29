import ProofsWithoutSyntax.LKStarGentzenExchange
import ProofsWithoutSyntax.LKStarUnitDWideSeq
import ProofsWithoutSyntax.LKStarUnitDF

/-! The occurrence interface, shared by conclusions and labelled drawings.
The exchange words are those of the unit-free calculus. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Wide (Enumerates)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

variable {α β : Type} {xs ys zs : List Addr} {l m : List α} {x : Addr}

lemma _root_.PWS.LKStar.Gentzen.Shuffle.unice (s : Shuffle) {xs : List Addr} (h : Nice xs) :
    Nice (s.act xs) :=
  (s.perm xs).pairwise_iff (fun h => And.symm h) |>.mp h

def table : List Addr → List α → Addr → Option α
  | z :: zs, a :: l => fun u => if u = z then some a else table zs l u
  | _, _ => fun _ => none

lemma table_none (l : List α) {z : Addr} (h : z ∉ zs) : table zs l z = none := by
  induction zs generalizing l with
  | nil => rfl
  | cons y zs ih =>
    obtain ⟨n,t⟩ := (by simpa using h : z ≠ y ∧ z ∉ zs)
    cases l <;> simp [table,n,ih _ t]

lemma table_map (f : α → β) (zs : List Addr) (l : List α) (z : Addr) :
    table zs (l.map f) z = (table zs l z).map f := by
  induction zs generalizing l with
  | nil => rfl
  | cons y zs ih =>
    cases l <;> by_cases e : z = y <;> simp [table,e,ih]

lemma table_list (d : zs.Nodup) (h : zs.length = l.length) :
    zs.map (table zs l) = l.map some := by
  induction zs generalizing l with
  | nil => cases l <;> simp_all
  | cons z zs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    obtain _ | ⟨a,l⟩ := l
    · simp at h
    rw [List.map_cons,List.map_cons]
    refine congrArg₂ List.cons (by simp [table]) (Eq.trans ?_ (ih d (by simpa using h)))
    exact List.map_congr_left fun y hy => ite_eq_right (show y ≠ z from fun e => n (e ▸ hy))

lemma table_enum (d : zs.Nodup) (h : zs.length = l.length) :
    Enumerates (table zs l) zs := by
  refine ⟨d,fun z => ⟨fun i k => ?_,fun n => Classical.byContradiction fun m => n (table_none _ m)⟩⟩
  have u := List.mem_map_of_mem (f:=table zs l) i
  rw [table_list d h,k] at u
  simp at u

lemma table_eq {N : Addr → Option α} (e : Enumerates N zs)
    (a : zs.map N = l.map some) : table zs l = N := by
  have h : zs.length = l.length := by simpa using congrArg List.length a
  funext z
  by_cases m : z ∈ zs
  · exact List.map_inj_left.mp ((table_list e.1 h).trans a.symm) z m
  · exact (table_none l m).trans (not_ne_iff.mp (mt (e.2 z).mpr m)).symm

lemma table_inc (d : Nice zs) (h : zs.length = l.length) : Incomp (table zs l) := by
  have e := table_enum d.nodup h
  intro x y a b s
  by_contra n
  let : Std.Symm (fun x y : Addr => ¬ x <:+ y ∧ ¬ y <:+ x) := ⟨fun _ _ h => h.symm⟩
  exact (List.Pairwise.forall d ((e.2 x).mpr a) ((e.2 y).mpr b) n).1 s

lemma table_exchange (s : Shuffle) (d : zs.Nodup) (h : zs.length = l.length) :
    table (s.act zs) (s.act l) = table zs l := by
  apply table_eq
  · exact ⟨(s.perm zs).nodup_iff.mp d,fun z =>
      ((s.perm zs).mem_iff.symm).trans ((table_enum d h).2 z)⟩
  · rw [Shuffle.map,Shuffle.map,table_list d h]

lemma table_add (a : α) (z : Addr) (l : List α) (zs : List Addr) :
    Weak.addRoot z a (table zs l) = table (z :: zs) (a :: l) := rfl

lemma table_un {r : URule} {i j : ℕ} (e : r.digits = [i,j]) (n : Nice (x :: zs))
    (a b c : α) (l : List α) :
    unOp r x (some c) (table ((i::x)::(j::x)::zs) (a::b::l)) =
      table (x :: zs) (c :: l) := by
  funext z
  by_cases h : z = x
  · simp [unOp,table,h]
  by_cases p : z = i::x
  · subst z
    simp [unOp,e,table,h,table_none l (n.not_mem i).2]
  by_cases q : z = j::x
  · subst z
    simp [unOp,e,table,h,table_none l (n.not_mem j).2]
  simp [unOp,e,table,p,q,h]

lemma table_mix (h : xs.length = l.length) (m : List α) (ys : List Addr) :
    mixOp (table xs l) (table ys m) = table (xs ++ ys) (l ++ m) := by
  induction xs generalizing l with
  | nil => rw [List.length_eq_zero_iff.mp h.symm]; rfl
  | cons x xs ih =>
    obtain _ | ⟨a,l⟩ := l
    · simp at h
    funext u
    by_cases e : u = x
    · simp [table,mixOp,e]
    simpa [table,mixOp,e] using congrFun (ih (l:=l) (by simpa using h)) u

lemma table_and (h : xs.length = l.length) (n : Nice (x :: (xs ++ ys)))
    (a b c : α) (m : List α) :
    andOp x (some c) (table ((0::x)::xs) (a::l)) (table ((1::x)::ys) (b::m)) =
      table (x :: (xs ++ ys)) (c :: (l ++ m)) := by
  funext z
  by_cases e : z = x
  · simp [andOp,table,e]
  by_cases p : z = 0::x
  · subst z
    simp [andOp,table,e,table_none (l ++ m) (n.not_mem 0).2]
  by_cases q : z = 1::x
  · subst z
    simp [andOp,table,e,table_none (l ++ m) (n.not_mem 1).2]
  simpa [andOp,table,mixOp,e,p,q] using congrFun (table_mix h m ys) z

lemma table_disj (d : (xs ++ ys).Nodup) (l : List α) (m : List β) :
    Disj (table xs l) (table ys m) := by
  intro z
  by_cases h : z ∈ xs
  · exact .inr (table_none m (fun g => (List.nodup_append.mp d).2.2 z h z g rfl))
  exact .inl (table_none l h)

lemma nice_split (n : Nice (x :: (xs ++ ys))) : Nice ((0::x) :: xs ++ (1::x) :: ys) := by
  have h := n.child2 (d:=0) (e:=1) (by decide)
  have e : ((0::x) :: (1::x) :: (xs ++ ys)).Perm ((0::x) :: xs ++ (1::x) :: ys) :=
    .cons _ List.perm_middle.symm
  exact (e.pairwise_iff fun h => h.symm).mp h

lemma unpack {α β : Type} {u : List α} {v : List β} {w : List β}
    (h : u.length = (v ++ w).length) :
    ∃ a b, u = a ++ b ∧ a.length = v.length ∧ b.length = w.length := by
  refine ⟨u.take v.length,u.drop v.length,(List.take_append_drop ..).symm,?_,?_⟩ <;> simp [h]

end PWS.LKStar.Units.Structural.Gentzen
