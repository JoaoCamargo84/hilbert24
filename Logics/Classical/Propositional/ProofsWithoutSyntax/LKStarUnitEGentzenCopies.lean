import ProofsWithoutSyntax.LKStarUnitEGentzenLight

/-! Context management is literal LK syntax. Every removed copy
contributes one contraction on each whole residual formula. -/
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

namespace Code

def pad : Seq → Code → Code
  | [], p => p
  | A::l, p => .wk A (pad l p)

def roll (n m : ℕ) (p : Code) : Code := .ex (.roll n m) p

def weave (n m d : ℕ) (p : Code) : Code :=
  .ex ((Shuffle.roll d m).after n) p

def fill (n : ℕ) (d : Seq) (p : Code) := (p.pad d).roll d.length n

/-- The input order is the two equal banks followed by the rest.
One iteration places the first two copies together, contracts them,
and parks the result behind the remaining banks. -/
def gather : ℕ → Code → Code
  | 0, p => p
  | n+1, p =>
    let r := ctr (.ex (.keep (.roll n 1)) p)
    (gather n (r.roll 1 (n+n))).roll n 1

/-- Contract two banks after the first n occurrences. -/
def collect (n d : ℕ) (p : Code) : Code :=
  ((p.roll n (d+d)).gather d).roll d n

def combine (n m d : ℕ) (p : Code) := (p.weave n m d).collect (n+m) d

def triple (n m d : ℕ) (p : Code) := (p.combine n m d).collect (n+m) d

def pivot (n : ℕ) (p : Code) := p.roll n 1

end Code

variable {u : Prop} {p q : Code} {L M D F : Seq} {A B : Formula}

lemma Judges.pad (h : Judges u p L) (D : Seq) : Judges u (p.pad D) (D ++ L) := by
  induction D with
  | nil => exact h
  | cons A D i => exact .wk A i

lemma Judges.roll (h : Judges u p (L ++ M ++ F)) :
    Judges u (p.roll L.length M.length) (M ++ L ++ F) :=
  (Shuffle.roll_append L M F) ▸ h.ex (.roll L.length M.length)

lemma Judges.swap (h : Judges u p (L ++ M)) :
    Judges u (p.roll L.length M.length) (M ++ L) :=
  (Shuffle.roll_two L M) ▸ h.ex (.roll L.length M.length)

lemma Judges.fill (h : Judges u p L) (D : Seq) : Judges u (p.fill L.length D) (L ++ D) :=
  (h.pad D).swap

lemma Judges.pivot (h : Judges u p (L ++ A :: F)) :
    Judges u (p.pivot L.length) (A :: (L ++ F)) := by
  have k : Judges u p (L ++ [A] ++ F) := by simpa using h
  exact k.roll

lemma Judges.weave (h : Judges u p (L ++ D ++ (M ++ D) ++ F)) :
    Judges u (p.weave L.length M.length D.length) (L ++ M ++ (D ++ D) ++ F) := by
  have k := h.ex ((Shuffle.roll D.length M.length).after L.length)
  simp only [List.append_assoc,Shuffle.after_append] at k ⊢
  have e := Shuffle.roll_append D M (D ++ F)
  simp only [List.append_assoc] at e
  rw [e] at k
  exact k

lemma Judges.gather (h : Judges u p (D ++ D ++ F)) :
    Judges u (p.gather D.length) (D ++ F) := by
  induction D generalizing p F with
  | nil => exact h
  | cons A D ih =>
    have first : Judges u (.ex (.keep (.roll D.length 1)) p) (A :: A :: (D ++ D ++ F)) := by
      have k := h.ex (.keep (.roll D.length 1))
      have e := Shuffle.roll_append D [A] (D ++ F)
      simp only [List.length_singleton,List.append_assoc,List.singleton_append] at e
      simpa only [List.append_assoc,List.cons_append,Shuffle.act,e] using k
    have middle := (Judges.ctr first)
    rw [show A :: (D ++ D ++ F) = [A] ++ (D ++ D) ++ F by simp] at middle
    have g := middle.roll
    rw [List.append_assoc (D ++ D),List.singleton_append] at g
    have t := (ih g).pivot
    simpa only [List.length_cons,Code.gather,List.length_append,List.length_singleton,
      Code.pivot,List.cons_append] using! t

lemma Judges.collect (h : Judges u p (L ++ (D ++ D) ++ F)) :
    Judges u (p.collect L.length D.length) (L ++ D ++ F) := by
  have i := h.roll
  rw [List.append_assoc (D ++ D)] at i
  have k := i.gather
  rw [← List.append_assoc] at k
  simpa only [List.length_append,Code.collect] using k.roll

lemma Judges.combine (h : Judges u p (L ++ D ++ (M ++ D) ++ F)) :
    Judges u (p.combine L.length M.length D.length) (L ++ M ++ D ++ F) := by
  simpa only [List.length_append,Code.combine] using h.weave.collect

lemma Judges.triple (h : Judges u p (L ++ D ++ (M ++ D) ++ D)) :
    Judges u (p.triple L.length M.length D.length) (L ++ M ++ D) := by
  have k : Judges u (p.combine L.length M.length D.length) (L ++ M ++ (D ++ D) ++ []) := by
    simpa using h.combine
  simpa only [Code.triple,List.length_append,List.append_nil] using k.collect

end PWS.LKStar.Units.Structural.Gentzen
