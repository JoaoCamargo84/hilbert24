import ProofsWithoutSyntax.LKStarUnitEElementaryPaths

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

/-! # The two temporary cuts. A residual port is bound only after
the first cut has returned. Both schedulings use the same links. -/
variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


def Expands (n : ℕ) (R : Cut) :=
  ∀ {x l y m p q}, R x l y m p q → Steps (.cut n x l y m) (.val p q)

lemma copies_steps (r : Bool) (p q : Rows)
    (i : Fold (if r then b else a) (if r then a else b) g) (j : Fold g c k) :
    Steps (collectCopies r p q a b c) (.val (joinOrder r p q) k) :=
  (under _ (zip_steps _ i)).trans ((step .again).trans (zip_steps _ j))

theorem chain_steps {R : Cut} (s : Expands n R)
    (h : Chain R x (l ++ d) y (m ++ e) u v f (p ++ a) (q ++ b) c)
    (i : ctx p = ctx l) (j : ctx q = ctx m)
    (F : Fold (if r then b else a) (if r then a else b) g) (G : Fold g c k) :
    Steps (expose r n x l d y m e u v f) (.val (joinOrder r p q) k) := by
  obtain ⟨l',w,m',r₁,r₂,hp⟩ := h
  rw [ctx_app (l:=l)] at hp
  exact (under _ (s r₁)).trans ((step .second).trans
    ((under _ (s r₂)).trans ((step (.seal i j hp)).trans (copies_steps r p q F G))))

theorem principal_steps {w' : Rows} {R : Cut} (s : Expands n R)
    (h : Principal R x l d y m e z f w' k) :
    Steps (.two (.fire n z f) (.val (x::l) d) (.val (y::m) e)) (.val w' k) := by
  obtain ⟨u,v,p,q,a,b,c,g,rfl,o,i,j,rfl,F,G⟩ := h
  rcases o with o|o
  · exact (step .firstL).trans (chain_steps (r:=false) s o i j F G)
  · exact (step .firstR).trans (chain_steps (r:=true) s o j i F G)

end PWS.LKStar.Units.Structural.Elementary
