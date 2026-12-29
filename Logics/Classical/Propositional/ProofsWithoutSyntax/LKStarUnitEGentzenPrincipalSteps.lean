import ProofsWithoutSyntax.LKStarUnitEGentzenWalk

/-! The two principal schemata first create nested cuts. Each following
reduction is lifted under all still present constructors. -/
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

def Reduces (R : Method) : Prop := ∀ {A L M p q r},
    R A L M p q r → Free p (A::L) → Free q (A.dual::M) →
      Free r (L ++ M) ∧ Progress (L ++ M) (.cut A p q) r

lemma Judges.swapHead {u : Prop} (h : Judges u p (A::B::L)) :
    Judges u (.ex .swap p) (B::A::L) := .ex .swap h

theorem Pairing.steps (ih : Reduces R) (c : Pairing R X Y L M D p q s r)
    (h : Free p (X::L)) (g : Free q (Y::M)) (f : Free s (X.dual::Y.dual::D)) :
    Free r (L ++ M ++ D) ∧
    Walk (L ++ M ++ D) (.cut (conj X Y) (.tensor L.length p q) (.par s)) r := by
  cases c with
  | first a b =>
    obtain ⟨u,i⟩ := ih a h f
    obtain ⟨v,j⟩ := ih b g u.pivot
    have t := (Walk.cut (.refl g.admitCuts) i.walk.pivot).trans j.walk
    rw [← List.append_assoc] at v t
    exact ⟨v.roll,(Walk.one (.first h g f)).trans t.roll⟩
  | second a b =>
    obtain ⟨u,i⟩ := ih a g f.swapHead
    obtain ⟨v,j⟩ := ih b h u.pivot
    have t := (Walk.cut (.refl h.admitCuts) i.walk.pivot).trans j.walk
    rw [← List.append_assoc] at v t
    exact ⟨v,(Walk.one (.second h g f)).trans t⟩

lemma free_open {b : Code} (h : Free (.par b) (disj X Y::L)) :
    Free b (X::Y::L) := by cases h; assumption

theorem focus_steps {b c : Code} (ih : Reduces R)
    (h : Walk (X::(L ++ D)) p r) (g : Walk (Y::(M ++ D)) q s)
    (hr : Free r (X::(L ++ D))) (hs : Free s (Y::(M ++ D)))
    (u : Convert (disj X.dual Y.dual::D) Q (.par b))
    (t : Pairing R X Y (L ++ D) (M ++ D) D r s b c) :
    Free (c.triple L.length M.length D.length) (L ++ M ++ D) ∧
    Walk (L ++ M ++ D) (focus (conj X Y) L M D Q p q)
      (c.triple L.length M.length D.length) := by
  obtain ⟨f,w⟩ := t.steps ih hr hs (free_open u.dst)
  have k := Walk.cut (h.tensor g) (.eqn u)
  exact ⟨f.triple,(k.trans w).triple⟩

lemma Judges.combineEnd {u : Prop} (h : Judges u p (L ++ D ++ (M ++ D))) :
    Judges u (p.combine L.length M.length D.length) (L ++ M ++ D) := by
  rw [← List.append_nil (L ++ D ++ (M ++ D))] at h
  simpa using h.combine

lemma Judges.fuse {u : Prop} (h : Judges u p (L ++ D)) (g : Judges u q (M ++ D)) :
    Judges u (Code.fuse L.length M.length D.length p q) (L ++ M ++ D) := by
  simpa only [Code.fuse,List.length_append] using (h.mix g).combineEnd

lemma Judges.rebuild {u : Prop} (h : Judges u p (X::(L ++ D))) (g : Judges u q (Y::(M ++ D))) :
    Judges u (Code.rebuild L.length M.length D.length p q) (conj X Y :: (L ++ M ++ D)) := by
  simpa only [Code.rebuild,List.length_append,List.length_cons,List.cons_append] using
    Judges.combineEnd (L:=conj X Y :: L) (D:=D) (M:=M) (h.tensor g)

lemma Walk.fuse (h : Walk (L ++ D) p r) (g : Walk (M ++ D) q s) :
    Walk (L ++ M ++ D) (Code.fuse L.length M.length D.length p q)
      (Code.fuse L.length M.length D.length r s) := by
  simpa only [Code.fuse,List.length_append] using (h.mix g).combineEnd

lemma Walk.rebuild (h : Walk (X::(L ++ D)) p r) (g : Walk (Y::(M ++ D)) q s) :
    Walk (conj X Y :: (L ++ M ++ D)) (Code.rebuild L.length M.length D.length p q)
      (Code.rebuild L.length M.length D.length r s) := by
  simpa only [Code.rebuild,List.length_append,List.length_cons,List.cons_append] using
    Walk.combineEnd (L:=conj X Y :: L) (D:=D) (M:=M) (h.tensor g)

end PWS.LKStar.Units.Structural.Gentzen
