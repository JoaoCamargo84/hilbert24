import ProofsWithoutSyntax.LKStarUnitEGentzenCopies
import ProofsWithoutSyntax.LKStarUnitEGentzenPaint

/-! Evaluate the explicit contraction banks in arbitrary wire names. -/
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
open PWS.LKStar.Gentzen (Shuffle)

variable {ι : Type} {p q : Code} {x y z : Cell ι} {l m d e k f r : Row ι}

lemma row_size (a : ctx l = ctx m) : l.length = m.length := by
  simpa using congrArg List.length a

lemma Paint.pad (h : Paint p l) (D : Seq) : Paint (p.pad D) (blanks D ++ l) := by
  induction D with
  | nil => exact h
  | cons A D ih => exact Paint.wk A ih

lemma Paint.roll (h : Paint p (l ++ m ++ f)) :
    Paint (p.roll l.length m.length) (m ++ l ++ f) := by
  simpa only [Shuffle.roll_append,Code.roll] using h.ex (.roll l.length m.length)

lemma Paint.swap (h : Paint p (l ++ m)) :
    Paint (p.roll l.length m.length) (m ++ l) := by
  simpa only [Shuffle.roll_two,Code.roll] using h.ex (.roll l.length m.length)

lemma Paint.fill (h : Paint p l) (D : Seq) : Paint (p.fill l.length D) (l ++ blanks D) := by
  simpa [blanks,Code.fill] using (h.pad D).swap

lemma Paint.pivot (h : Paint p (l ++ x :: f)) :
    Paint (p.pivot l.length) (x :: (l ++ f)) := by
  have a : Paint p (l ++ [x] ++ f) := by simpa using h
  exact a.roll

lemma Paint.gather (h : Paint p (d ++ e ++ f)) (c : Fold d e k) :
    Paint (p.gather d.length) (k ++ f) := by
  induction c generalizing p f with
  | nil => exact h
  | @cons x y z d e k a b ih =>
    have de := row_size b.types.2
    have kd := row_size b.types.1
    have first : Paint (.ex (.keep (.roll d.length 1)) p) (x :: y :: (d ++ e ++ f)) := by
      have t := h.ex (.keep (.roll d.length 1))
      have w := Shuffle.roll_append d [y] (e ++ f)
      simp only [List.length_singleton,List.append_assoc,List.singleton_append] at w
      simpa only [List.append_assoc,List.cons_append,Shuffle.act,w] using t
    have g := Paint.ctr a first
    rw [show z :: (d ++ e ++ f) = [z] ++ (d ++ e) ++ f by simp] at g
    have h' := g.roll
    rw [List.append_assoc (d ++ e),List.singleton_append] at h'
    have t := (ih h').pivot
    simpa only [List.length_cons,Code.gather,List.length_append,List.length_singleton,
      Code.pivot,kd,← de,List.cons_append] using! t

lemma Paint.collect (h : Paint p (l ++ (d ++ e) ++ f)) (c : Fold d e k) :
    Paint (p.collect l.length d.length) (l ++ k ++ f) := by
  have i := h.roll
  rw [List.append_assoc (d ++ e)] at i
  have j := i.gather c
  rw [← List.append_assoc] at j
  simpa only [List.length_append,Code.collect,row_size c.types.1,← row_size c.types.2]
    using j.roll

lemma Paint.combine (h : Paint p (l ++ d ++ (m ++ e) ++ f)) (c : Fold d e k) :
    Paint (p.combine l.length m.length d.length) (l ++ m ++ k ++ f) := by
  have i : Paint (p.weave l.length m.length d.length) (l ++ m ++ (d ++ e) ++ f) := by
    have j := h.ex ((Shuffle.roll d.length m.length).after l.length)
    simp only [List.append_assoc,Shuffle.after_append] at j ⊢
    have g := Shuffle.roll_append d m (e ++ f)
    simp only [List.append_assoc] at g
    rw [g] at j
    exact j
  simpa only [List.length_append,Code.combine] using i.collect c

lemma Paint.combineEnd (h : Paint p (l ++ d ++ (m ++ e))) (c : Fold d e k) :
    Paint (p.combine l.length m.length d.length) (l ++ m ++ k) := by
  have g : Paint p (l ++ d ++ (m ++ e) ++ []) := by simpa using h
  simpa using g.combine c


end PWS.LKStar.Units.Structural.Gentzen
