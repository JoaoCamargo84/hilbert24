import ProofsWithoutSyntax.LKStarUnitEElementaryRules

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

variable {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {x y : α}

lemma forward (f : α → β) (a : ∀ {i j}, r i j → s (f i) (f j))
    (p : Relation.ReflTransGen r x y) : Relation.ReflTransGen s (f x) (f y) := by
  induction p with
  | refl => exact .refl
  | tail _ g ih => exact ih.tail (a g)

lemma step {a b : Panel} (h : Redex a b) : Steps a b := .single (.root h)

lemma under (o : Link) {a b : Panel} (p : Steps a b) :
    Steps (.one o a) (.one o b) :=
  forward _ (fun k => Tick.one k) p

lemma both (o : Branch) {a b c d : Panel} (p : Steps a b) (q : Steps c d) :
    Steps (.two o a c) (.two o b d) :=
  (forward (fun u => Panel.two o u c) (fun k => Tick.left k) p).trans
    (forward (Panel.two o b) (fun k => Tick.right k) q)

variable {n : ℕ} {X Y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {t w : Marks} {i : ℕ} {K : Set ℕ}
  {L D M E : Seq} {j h : Val ℕ}


theorem zip_steps (p : Rows) (h : Fold l m k) : Steps (.zip p l m) (.val p k) := by
  induction h with
  | nil => exact step .nil
  | cons a _ ih => exact (step (.merge a)).trans ((under _ ih).trans (step .push))

theorem clear_steps {K : Set ℕ} (h : Prune X l m) (a : survivor X l ⊆ K) :
    Steps (.loss X l K) (.val m []) := by
  by_cases d : ∃ i, Forced X l K i
  · obtain ⟨i,g⟩ := d
    exact (step (.delete g)).trans (clear_steps h (g.safe a (survivor_greatest X l).1))
  have q := settled (not_exists.mp d)
  have e := Set.Subset.antisymm ((survivor_greatest X l).2 K q) a
  exact step (.clear q (e.symm ▸ h))
termination_by (remaining X l K).card
decreasing_by exact g.decrease

theorem spin_steps (g : Spin X l Y m z p) :
    Steps (.joint X l Y m) (.val [z] p) := by
  cases g with
  | join => exact step .join
  | left _ s =>
    exact (step .brokenL).trans ((under _ (clear_steps s (Set.subset_univ _))).trans (step .dropL))
  | right _ s =>
    exact (step .brokenR).trans ((under _ (clear_steps s (Set.subset_univ _))).trans (step .dropR))

theorem rejoin_steps (g : Rejoin X l d Y m e z p k) :
    Steps (.two .tensor (.val (X::l) d) (.val (Y::m) e)) (.val (z::p) k) := by
  obtain ⟨a,b,c,v,t,i,j,u,w,rfl,g⟩ := g
  exact (step .rebuild).trans ((under _ (spin_steps t)).trans
    ((step (.weave i j u w)).trans (zip_steps _ g)))

end PWS.LKStar.Units.Structural.Elementary
