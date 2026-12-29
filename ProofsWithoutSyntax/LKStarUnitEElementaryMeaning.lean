import ProofsWithoutSyntax.LKStarUnitEElementarySimulation

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

/-! # A backward invariant for completed reductions

Only this proof layer uses G8b to interpret open links. The rewrite
rules and their typing make no reference to this interpretation. -/

def collectRel (r : Bool) (p q a b c out k : Rows) :=
  out = joinOrder r p q ∧
    ∃ g, Fold (if r then b else a) (if r then a else b) g ∧ Fold g c k

def finishRel (r : Bool) (L D M : Seq) (l m out k : Rows) :=
  ∃ p q a b c, l = q ++ b ∧ m = p ++ a ++ c ∧
    ctx p = L ∧ ctx q = M ∧ ctx (p ++ a) = L ++ D ∧ collectRel r p q a b c out k

def unary : Link → Rows → Rows → Rows → Rows → Prop
  | .swap, l,d,p,k => p = d ∧ k = l
  | .route w t, l,d,p,k => Route w t l p ∧ k = d
  | .pad A, l,d,p,k => p = gap A :: l ∧ k = d
  | .par, l,d,p,k => ∃ x y m, l = x :: y :: m ∧ p = Compound.par x y :: m ∧ k = d
  | .sum, l,d,p,k => ∃ x y z m, l = x :: y :: m ∧ AddCell x y z ∧ p = z::m ∧ k = d
  | .push x, l,d,p,k => p = l ∧ k = x :: d
  | .again c, l,d,p,k => p = l ∧ Fold d c k
  | .dropL A m B, l,d,p,k => d = [] ∧ p = [gap (conj A B)] ∧ k = m ++ l
  | .dropR A B m, l,d,p,k => d = [] ∧ p = [gap (conj A B)] ∧ k = l ++ m
  | .weave L D M E, l,d,p,k =>
      ∃ z a b c g, l = [z] ∧ d = a ++ b ++ (c ++ g) ∧
        ctx a = L ∧ ctx b = D ∧ ctx c = M ∧ ctx g = E ∧ p = z::(a ++ c) ∧ Fold b g k
  | .wait r n L D M _ y m, l,d,p,k =>
      ∃ w b i j, d = w::b ∧ run forest n y m w (l ++ b) i j ∧ finishRel r L D M i j p k
  | .seal r L D M _, l,d,p,k => finishRel r L D M l d p k

def binary : Branch → Rows → Rows → Rows → Rows → Rows → Rows → Prop
  | .mix, l,d,m,e,p,k => Parallel l d m e p k
  | .tensor, l,d,m,e,p,k =>
      ∃ x a y b z c, l = x::a ∧ m = y::b ∧ p = z::c ∧ Rejoin x a d y b e z c k
  | .fire n z f, l,d,m,e,p,k =>
      ∃ x a y b, l = x::a ∧ m = y::b ∧ Principal (run forest n) x a d y b e z f p k

def Reads : Panel → Rows → Rows → Prop
  | .val l d, p,k => p = l ∧ k = d
  | .cut n x l y m, p,k => run forest n x l y m p k
  | .send n A z f w, p,k => Sweep forest (run forest n) A z f w p k
  | .zip l a b, p,k => p = l ∧ Fold a b k
  | .joint x l y m, p,k => ∃ z, p = [z] ∧ Spin x l y m z k
  | .loss x l K, p,k => k = [] ∧ (survivor x l ⊆ K → Prune x l p)
  | .one o a, p,k => ∃ l d, Reads a l d ∧ unary o l d p k
  | .two o a b, p,k => ∃ l d m e, Reads a l d ∧ Reads b m e ∧ binary o l d m e p k

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


lemma read_one {o : Link} : Reads (.one o (.val l d)) p k ↔ unary o l d p k := by
  simp [Reads]

lemma read_two {o : Branch} :
    Reads (.two o (.val l d) (.val m e)) p k ↔ binary o l d m e p k := by
  simp [Reads]

lemma read_collect {out : Rows} :
    Reads (collectCopies r p q a b c) out k ↔ collectRel r p q a b c out k := by
  simp [Reads,unary,collectCopies,collectRel]
  exact ⟨fun ⟨d,a,t,b⟩ => ⟨t,d,a,b⟩,fun ⟨t,d,a,b⟩ => ⟨d,a,t,b⟩⟩

lemma read_expose {out : Rows} (h : Reads (expose r n x l d y m e u v f) out k) :
    ∃ p q a b c, Chain (run forest n) x (l ++ d) y (m ++ e) u v f (p ++ a) (q ++ b) c ∧
      ctx p = ctx l ∧ ctx q = ctx m ∧ collectRel r p q a b c out k := by
  obtain ⟨t,_,s,w,g,_,_,rfl,i,p,q,a,b,c,rfl,rfl,j,z,eq,m⟩ := h
  exact ⟨p,q,a,b,c,⟨t,w,g,s,i,eq.trans ctx_app.symm⟩,j,z,m⟩

end PWS.LKStar.Units.Structural.Elementary
