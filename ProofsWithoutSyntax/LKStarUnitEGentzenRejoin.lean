import ProofsWithoutSyntax.LKStarUnitEGentzenRouting

/-! The copying convention at a binary rule. Even and odd name two
disjoint labellings of the sum of the actual axiom types. -/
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

variable {p q : Code} {x y z : Slot} {l m d e f k a : Rows}

theorem Rep.fuse (h : Rep p (l ++ d)) (u : Rep q (m ++ e)) (v : Parallel l d m e a k) :
    Rep (Code.fuse l.length m.length d.length p q) (a ++ k) := by
  obtain ⟨rfl,c⟩ := v
  have g := (h.rename inj_even).mix (u.rename inj_odd) (apart _ _)
  rw [tag_len,List.length_append,tag_app,tag_app] at g
  simpa only [Code.fuse,tag_len] using g.combineEnd c

theorem Rep.rebuild (h : Rep p (x :: (l ++ d))) (u : Rep q (y :: (m ++ e)))
    (v : Rejoin x l d y m e z a k) :
    Rep (Code.rebuild l.length m.length d.length p q) (z :: (a ++ k)) := by
  obtain ⟨i,j,r,s,t,hi,hj,hr,_,rfl,c⟩ := v
  have h' := h.rename inj_even
  have u' := u.rename inj_odd
  have d' := apart (x::(l ++ d)) (y::(m ++ e))
  simp only [tag_cons,tag_app] at h' u' d'
  have g := h'.spin u' d' t
  simp only [List.length_append,tag_len] at g
  have w := Rep.combineEnd (l:=z::i) (m:=r) g c
  simpa only [List.length_cons,ctx_size hi,ctx_size hj,ctx_size hr,List.cons_append,
    Code.rebuild] using w

end PWS.LKStar.Units.Structural.Gentzen
