import ProofsWithoutSyntax.LKStarUnitEStepwiseCtl

/-! # Typed contexts with several layers

`Gentzen.Shell` has one inference. A packet, a principal pair and the
context contractions wrap their hole in several. The composition is
still a context in which every directed step can be performed. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Elementary (joinOrder)

inductive Nest (N : Seq) : Seq → (Code → Code) → Prop
  | nil : Nest N N (fun p => p)
  | snoc {L M : Seq} {C C' : Code → Code} : Nest N L C → Gentzen.Shell L M C' →
      Nest N M (fun p => C' (C p))

variable {N L M D E K H : Seq} {A B X Y : Formula} {C : Code → Code} {p q Q : Code}
  {w t : Mask} {k : Bool} {u : Prop}

lemma Nest.typed (c : Nest N L C) (h : LK p N) : LK (C p) L := by
  induction c with
  | nil => exact h
  | snoc _ s i => exact s.typed i

/-- Every directed step is closed under these contexts, with its flag. -/
theorem Nest.step (c : Nest N L C) (h : Step k N p q) : Step k L (C p) (C q) := by
  induction c with
  | nil => exact h
  | snoc _ s i => exact .under s i

theorem Nest.walk (c : Nest N L C) (h : Walk N p q) : Walk L (C p) (C q) := by
  induction c with
  | nil => exact h
  | snoc _ s i => exact i.wrap s

theorem Nest.comp {C' : Code → Code} (c : Nest N L C) (d : Nest L M C') :
    Nest N M (fun p => C' (C p)) := by
  induction d with
  | nil => exact c
  | snoc _ s i => exact i.snoc s

lemma Nest.one (s : Gentzen.Shell N L C) : Nest N L C := Nest.nil.snoc s

lemma Nest.cast (c : Nest N L C) (e : L = M) : Nest N M C := e ▸ c

lemma Nest.ex (c : Nest N L C) (s : Shuffle) : Nest N (s.act L) (fun p => .ex s (C p)) :=
  c.snoc (.ex s)

lemma Nest.pad (c : Nest N L C) (D : Seq) : Nest N (D ++ L) (fun p => (C p).pad D) := by
  induction D with
  | nil => exact c
  | cons A D i => exact i.snoc (.wk A)

lemma Nest.roll (c : Nest N (L ++ M ++ E) C) :
    Nest N (M ++ L ++ E) (fun p => (C p).roll L.length M.length) := by
  simpa only [Code.roll,Shuffle.roll_append] using c.ex (.roll L.length M.length)

lemma Nest.swap (c : Nest N (L ++ M) C) :
    Nest N (M ++ L) (fun p => (C p).roll L.length M.length) := by
  simpa only [Code.roll,Shuffle.roll_two] using c.ex (.roll L.length M.length)

lemma Nest.fill (c : Nest N L C) (D : Seq) :
    Nest N (L ++ D) (fun p => (C p).fill L.length D) := (c.pad D).swap

lemma Nest.pivot (c : Nest N (L ++ A :: E) C) :
    Nest N (A :: (L ++ E)) (fun p => (C p).pivot L.length) := by
  have k : Nest N (L ++ [A] ++ E) C := c.cast (by simp)
  exact k.roll

lemma Nest.gather (c : Nest N (D ++ D ++ E) C) :
    Nest N (D ++ E) (fun p => (C p).gather D.length) := by
  induction D generalizing C E with
  | nil => exact c
  | cons A D ih =>
    have first : Nest N (A :: A :: (D ++ D ++ E))
        (fun p => .ex (.keep (.roll D.length 1)) (C p)) := by
      have k := c.ex (.keep (.roll D.length 1))
      have e := Shuffle.roll_append D [A] (D ++ E)
      simp only [List.length_singleton,List.append_assoc,List.singleton_append] at e
      simpa only [List.append_assoc,List.cons_append,Shuffle.act,e] using k
    have middle := first.snoc .ctr
    have g := (middle.cast (M:=[A] ++ (D ++ D) ++ E) (by simp)).roll
    have g' := g.cast (M:=D ++ D ++ (A :: E)) (by simp)
    simpa only [List.length_cons,Code.gather,List.length_append,List.length_singleton,
      Code.pivot,List.cons_append] using! (ih g').pivot

lemma Nest.collect (c : Nest N (L ++ (D ++ D) ++ E) C) :
    Nest N (L ++ D ++ E) (fun p => (C p).collect L.length D.length) := by
  have i := (c.roll.cast (List.append_assoc (D ++ D) L E)).gather
  simpa only [List.length_append,Code.collect] using
    (i.cast (M:=D ++ L ++ E) (List.append_assoc ..).symm).roll

lemma Nest.combine (c : Nest N (L ++ D ++ (M ++ D) ++ E) C) :
    Nest N (L ++ M ++ D ++ E) (fun p => (C p).combine L.length M.length D.length) := by
  have k := c.ex ((Shuffle.roll D.length M.length).after L.length)
  have j : Nest N (L ++ M ++ (D ++ D) ++ E)
      (fun p => (C p).weave L.length M.length D.length) := by
    simp only [List.append_assoc,Shuffle.after_append] at k ⊢
    have e := Shuffle.roll_append D M (D ++ E)
    simp only [List.append_assoc] at e
    rw [e] at k
    exact k
  simpa only [List.length_append,Code.combine] using j.collect

lemma Nest.combineEnd (c : Nest N (L ++ D ++ (M ++ D)) C) :
    Nest N (L ++ M ++ D) (fun p => (C p).combine L.length M.length D.length) := by
  have k : Nest N (L ++ D ++ (M ++ D) ++ []) C := c.cast (by simp)
  simpa using k.combine

lemma Nest.triple (c : Nest N (L ++ D ++ (M ++ D) ++ D) C) :
    Nest N (L ++ M ++ D) (fun p => (C p).triple L.length M.length D.length) := by
  have j := c.combine.cast (M:=(L ++ M) ++ (D ++ D) ++ []) (by simp)
  simpa only [Code.triple,List.length_append,List.append_nil] using j.collect

/-! ## The context of a packet and of a principal pair -/

lemma stack_nest (h : Charged A w) (g : Free Q (A.dual::D)) (c : Nest N (source w ++ E) C) :
    Nest N (rest w ++ E ++ D) (fun p => stack A D Q w E (C p)) := by
  induction w generalizing E C with
  | nil => exact c.fill D
  | cons x w i =>
    rcases x with ⟨X,_|_⟩
    · have a := (c.cast (M:=[X] ++ source w ++ E) (by simp)).roll
      rw [src_len] at a
      have j := (i (charged_false.mp h) (a.cast (M:=source w ++ (X::E)) (by simp))).cast
        (M:=rest w ++ X :: (E ++ D)) (by simp)
      exact (j.pivot).cast (by simp)
    · obtain ⟨rfl,e⟩ := charged_true.mp h
      have t : Nest N (source w ++ E ++ D) (fun p => .cut X (C p) Q) :=
        (c.cast (M:=X::(source w ++ E)) (by simp)).snoc (.cutL g.admitCuts)
      by_cases b : busy w = true
      · have a := (i e (t.cast (M:=source w ++ (E ++ D)) (by simp))).cast
          (M:=(rest w ++ E) ++ (D ++ D) ++ []) (by simp)
        have z := a.collect.cast (M:=rest ((X,true)::w) ++ E ++ D) (by simp)
        simpa only [stack,b,ite_true] using z
      · have z := t.cast (M:=rest ((X,true)::w) ++ E ++ D)
          (by rw [rest_true,idle (Bool.eq_false_iff.mpr b)])
        simpa only [stack,b,ite_false,Bool.false_eq_true] using z

theorem packet_nest (h : Charged A w) (g : Free Q (A.dual::D)) :
    Nest (source w) (rest w ++ D) (packet A D Q w) :=
  (stack_nest (E:=[]) h g (Nest.nil.cast (by simp))).cast (by simp)

lemma Nest.seam {r : Bool} (c : Nest N ((H ++ D) ++ (K ++ D ++ D)) C) :
    Nest N (joinOrder r K H ++ D) (fun p => seam r K H D (C p)) := by
  cases r with
  | false =>
    have a := (c.cast (M:=(H ++ D) ++ (K ++ D) ++ D) (by simp)).roll
    simpa only [Stepwise.seam,Bool.false_eq_true,ite_false] using! a.triple
  | true =>
    have a := c.cast (M:=H ++ D ++ (K ++ D) ++ D) (by simp)
    simpa only [Stepwise.seam,ite_true] using! a.triple

lemma judges_seam {r : Bool} (h : Judges u p ((H ++ D) ++ (K ++ D ++ D))) :
    Judges u (seam r K H D p) (joinOrder r K H ++ D) := by
  cases r with
  | false =>
    have a : Judges u p ((H ++ D) ++ (K ++ D) ++ D) := by simpa using h
    simpa only [seam,Bool.false_eq_true,ite_false] using! a.roll.triple
  | true =>
    have a : Judges u p (H ++ D ++ (K ++ D) ++ D) := by simpa using h
    simpa only [seam,ite_true] using! a.triple

lemma fuse_left (h : LK q (M ++ D)) :
    Nest (L ++ D) (L ++ M ++ D) (fun p => .fuse L.length M.length D.length p q) := by
  have a := (Nest.one (.mixL (L:=L ++ D) h)).cast (M:=L ++ D ++ (M ++ D)) rfl
  simpa only [Code.fuse,List.length_append] using a.combineEnd

lemma fuse_right (h : LK p (L ++ D)) :
    Nest (M ++ D) (L ++ M ++ D) (.fuse L.length M.length D.length p) := by
  have a := (Nest.one (.mixR (M:=M ++ D) h)).cast (M:=L ++ D ++ (M ++ D)) rfl
  simpa only [Code.fuse,List.length_append] using! a.combineEnd

lemma rebuild_left (h : LK q (Y::(M ++ D))) :
    Nest (X::(L ++ D)) (conj X Y::(L ++ M ++ D))
      (fun p => .rebuild L.length M.length D.length p q) := by
  have a := (Nest.one (.tensorL (A:=X) (L:=L ++ D) h)).cast
    (M:=(conj X Y::L) ++ D ++ (M ++ D)) rfl
  simpa only [Code.rebuild,List.length_append,List.length_cons,List.cons_append]
    using a.combineEnd

lemma rebuild_right (h : LK p (X::(L ++ D))) :
    Nest (Y::(M ++ D)) (conj X Y::(L ++ M ++ D))
      (.rebuild L.length M.length D.length p) := by
  have a := (Nest.one (.tensorR (B:=Y) (M:=M ++ D) h)).cast
    (M:=(conj X Y::L) ++ D ++ (M ++ D)) rfl
  simpa only [Code.rebuild,List.length_append,List.length_cons,List.cons_append]
    using! a.combineEnd

lemma focus_left (h : LK q (Y::(M ++ D))) (g : LK Q ((conj X Y).dual::D)) :
    Nest (X::(L ++ D)) (L ++ M ++ D) (fun p => focus (conj X Y) L M D Q p q) :=
  (((Nest.one (.tensorL (A:=X) (L:=L ++ D) h)).snoc (.cutL g)).cast
    (M:=L ++ D ++ (M ++ D) ++ D) (by simp)).triple

lemma focus_right (h : LK p (X::(L ++ D))) (g : LK Q ((conj X Y).dual::D)) :
    Nest (Y::(M ++ D)) (L ++ M ++ D) (focus (conj X Y) L M D Q p) :=
  (((Nest.one (.tensorR (B:=Y) (M:=M ++ D) h)).snoc (.cutL g)).cast
    (M:=L ++ D ++ (M ++ D) ++ D) (by simp)).triple

lemma focus_main (h : LK p (X::(L ++ D))) (g : LK q (Y::(M ++ D))) :
    Nest ((conj X Y).dual::D) (L ++ M ++ D) (fun Q => focus (conj X Y) L M D Q p q) :=
  ((Nest.one (.cutR (Judges.tensor h g))).cast (M:=L ++ D ++ (M ++ D) ++ D) (by simp)).triple

end PWS.LKStar.Units.Structural.Stepwise
