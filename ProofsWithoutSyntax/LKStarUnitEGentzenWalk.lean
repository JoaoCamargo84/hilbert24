import ProofsWithoutSyntax.LKStarUnitEGentzenSteps

/-! Contextual finite reductions. Progress singles out a genuine cut
rule at a concrete intermediate proof. -/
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

variable {w t : Mask} {A B X Y : Formula} {p q Q r s : Code}
  {L M D E : Seq} {R : Method} {n m : ℕ}

inductive Walk (L : Seq) : Code → Code → Prop
  | refl {p : Code} : LK p L → Walk L p p
  | one {b : Bool} {p q : Code} : Step b L p q → Walk L p q
  | trans {p q r : Code} : Walk L p q → Walk L q r → Walk L p r

def Progress (L : Seq) (p q : Code) := ∃ r s, Walk L p r ∧ Step true L r s ∧ Walk L s q

lemma Progress.walk (h : Progress L p q) : Walk L p q := by
  obtain ⟨r,s,a,b,c⟩ := h
  exact a.trans ((Walk.one b).trans c)

lemma Progress.before (h : Progress L q r) (a : Walk L p q) : Progress L p r := by
  obtain ⟨_,_,u,v,t⟩ := h
  exact ⟨_,_,a.trans u,v,t⟩

lemma Walk.typed (h : Walk L p q) : LK p L ∧ LK q L := by
  induction h with
  | refl i => exact ⟨i,i⟩
  | one i => exact i.typed
  | trans _ _ i j => exact ⟨i.1,j.2⟩

lemma Walk.wrap {C : Code → Code} (h : Walk L p q) (c : Shell L M C) :
    Walk M (C p) (C q) := by
  induction h with
  | refl i => exact .refl (c.typed i)
  | one i => exact .one (.under c i)
  | trans _ _ i j => exact i.trans j

lemma Progress.wrap {C : Code → Code} (h : Progress L p q) (c : Shell L M C) :
    Progress M (C p) (C q) := by
  obtain ⟨_,_,u,v,t⟩ := h
  exact ⟨_,_,u.wrap c,.under c v,t.wrap c⟩

lemma Walk.eqn (h : Convert L p q) : Walk L p q := .one (.eqn h)
lemma Walk.ex (h : Walk L p q) (s : Shuffle) : Walk (s.act L) (.ex s p) (.ex s q) :=
  h.wrap (.ex s)

lemma Walk.mix (h : Walk L p q) (g : Walk M r s) :
    Walk (L ++ M) (.mix L.length p r) (.mix L.length q s) :=
  (h.wrap (.mixL g.typed.1)).trans (g.wrap (.mixR h.typed.2))

lemma Walk.tensor (h : Walk (A::L) p q) (g : Walk (B::M) r s) :
    Walk (conj A B::(L ++ M)) (.tensor L.length p r) (.tensor L.length q s) :=
  (h.wrap (.tensorL g.typed.1)).trans (g.wrap (.tensorR h.typed.2))

lemma Walk.cut (h : Walk (A::L) p q) (g : Walk (A.dual::M) r s) :
    Walk (L ++ M) (.cut A p r) (.cut A q s) :=
  (h.wrap (.cutL g.typed.1)).trans (g.wrap (.cutR h.typed.2))

lemma Walk.roll (h : Walk (L ++ M ++ E) p q) :
    Walk (M ++ L ++ E) (p.roll L.length M.length) (q.roll L.length M.length) := by
  simpa only [Code.roll,Shuffle.roll_append] using h.ex (.roll L.length M.length)

lemma Walk.pivot (h : Walk (L ++ A :: E) p q) :
    Walk (A :: (L ++ E)) (p.pivot L.length) (q.pivot L.length) := by
  have k : Walk (L ++ [A] ++ E) p q := by simpa using h
  exact k.roll

lemma Progress.swap (h : Progress (L ++ M) p q) :
    Progress (M ++ L) (p.roll L.length M.length) (q.roll L.length M.length) := by
  simpa only [Code.roll,Shuffle.roll_two] using h.wrap (.ex (.roll L.length M.length))

lemma Walk.gather (h : Walk (D ++ D ++ E) p q) :
    Walk (D ++ E) (p.gather D.length) (q.gather D.length) := by
  induction D generalizing p q E with
  | nil => exact h
  | cons A D ih =>
    have first : Walk (A :: A :: (D ++ D ++ E)) (.ex (.keep (.roll D.length 1)) p)
        (.ex (.keep (.roll D.length 1)) q) := by
      have k := h.ex (.keep (.roll D.length 1))
      have e := Shuffle.roll_append D [A] (D ++ E)
      simp only [List.length_singleton,List.append_assoc,List.singleton_append] at e
      simpa only [List.append_assoc,List.cons_append,Shuffle.act,e] using k
    have middle := first.wrap .ctr
    rw [show A :: (D ++ D ++ E) = [A] ++ (D ++ D) ++ E by simp] at middle
    have g := middle.roll
    rw [List.append_assoc (D ++ D),List.singleton_append] at g
    simpa only [List.length_cons,Code.gather,List.length_append,List.length_singleton,
      Code.pivot,List.cons_append] using! (ih g).pivot

lemma Walk.collect (h : Walk (L ++ (D ++ D) ++ E) p q) :
    Walk (L ++ D ++ E) (p.collect L.length D.length) (q.collect L.length D.length) := by
  have i := h.roll
  rw [List.append_assoc (D ++ D)] at i
  have k := i.gather
  rw [← List.append_assoc] at k
  simpa only [List.length_append,Code.collect] using k.roll

lemma Walk.combine (h : Walk (L ++ D ++ (M ++ D) ++ E) p q) :
    Walk (L ++ M ++ D ++ E) (p.combine L.length M.length D.length)
      (q.combine L.length M.length D.length) := by
  have k := h.ex ((Shuffle.roll D.length M.length).after L.length)
  have j : Walk (L ++ M ++ (D ++ D) ++ E) (p.weave L.length M.length D.length)
      (q.weave L.length M.length D.length) := by
    simp only [List.append_assoc,Shuffle.after_append] at k ⊢
    have e := Shuffle.roll_append D M (D ++ E)
    simp only [List.append_assoc] at e
    rw [e] at k
    exact k
  simpa only [List.length_append,Code.combine] using j.collect

lemma Walk.combineEnd (h : Walk (L ++ D ++ (M ++ D)) p q) :
    Walk (L ++ M ++ D) (p.combine L.length M.length D.length)
      (q.combine L.length M.length D.length) := by
  rw [← List.append_nil (L ++ D ++ (M ++ D))] at h
  simpa using h.combine

lemma Walk.triple (h : Walk (L ++ D ++ (M ++ D) ++ D) p q) :
    Walk (L ++ M ++ D) (p.triple L.length M.length D.length)
      (q.triple L.length M.length D.length) := by
  have j := h.combine
  rw [List.append_assoc (L ++ M),← List.append_nil ((L ++ M) ++ (D ++ D))] at j
  simpa only [Code.triple,List.length_append,List.append_nil] using j.collect

end PWS.LKStar.Units.Structural.Gentzen
