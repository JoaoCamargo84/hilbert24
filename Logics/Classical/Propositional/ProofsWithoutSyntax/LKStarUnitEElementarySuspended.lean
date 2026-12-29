import ProofsWithoutSyntax.LKStarUnitEElementaryDistinct

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell


/-! # Distinctness across suspended return links

The extra conditions below are invariants, never tests in a rule.
A frame owns some records now and can later receive more from a
child. We prove separation for *any* return by the child. This is
stated in terms of the raw contextual steps alone. -/

def Accept : Link → Rows → Rows → Prop
  | .push x, l,d => Fresh (l ++ (x::d))
  | .again c, l,d => Fresh (l ++ d ++ c)
  | .dropL _ m _, l,_ => Fresh (m ++ l)
  | .dropR _ _ m, l,_ => Fresh (l ++ m)
  | .wait _ _ _ _ _ _ y m, l,d => Sound (y::m) ∧ Sound (l ++ d)
  | _, _,_ => True

def AcceptBoth : Branch → Rows → Rows → Rows → Rows → Prop
  | .fire _ z f, l,d,m,e => Sound (z::f) ∧ Sound (l ++ d) ∧ Sound (m ++ e)
  | _, _,_,_,_ => True

def Separated : Panel → Prop
  | .val l d => Fresh (l ++ d)
  | .cut _ x l y m => Sound (x::l) ∧ Sound (y::m)
  | .send _ _ z f w => Sound (z::f) ∧ Fresh (input w)
  | .zip p l m => Fresh (p ++ l ++ m)
  | .joint x l y m => Fresh ((x::l) ++ (y::m))
  | .loss x l _ => Fresh (x::l)
  | .one o a => SimpleRow o.cells ∧ Separated a ∧
      ∀ p q, Steps a (.val p q) → Accept o p q
  | .two o a b => SimpleRow o.cells ∧ Separated a ∧ Separated b ∧
      ∀ p q l m, Steps a (.val p q) → Steps b (.val l m) → AcceptBoth o p q l m

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


theorem Separated.simple {a : Panel} (h : Separated a) : SimpleRow a.cells := by
  induction a with
  | val | zip | joint | loss => exact Fresh.simple h
  | cut => exact (Fresh.simple h.1.nd).append (Fresh.simple h.2.nd)
  | send =>
    rw [Panel.cells,← List.cons_append]
    exact (Fresh.simple h.1.nd).append h.2.simple
  | one _ _ i => exact h.1.append (i h.2.1)
  | two _ _ _ i j => exact (h.1.append (i h.2.1)).append (j h.2.2.1)

lemma send_return (ar : z.ty = A.dual) (q : Sound (z::f))
    (path : Steps (.send n A z f w) (.val l d)) : Sound (l ++ d) := by
  have g : Sweep forest (run forest n) A z f w l d :=
    steps_back path (p:=l) (k:=d) ⟨rfl,rfl⟩
  exact (g.safe (run_correct n).1 ar q).2.2

lemma separate_expose (t : Typed (expose r n x l d y m e u v f) L D)
    (i : Sound ((x::l) ++ d)) (j : Sound ((y::m) ++ e)) (w : Sound (u::v::f)) :
    Separated (expose r n x l d y m e u v f) := by
  refine ⟨Fresh.simple j.nd,⟨i,w⟩,fun a b path => ⟨j,?_⟩⟩
  have g : run forest n x (l ++ d) u (v::f) a b :=
    steps_back path (p:=a) (k:=b) ⟨rfl,rfl⟩
  cases t with
  | one t _ => cases t with
    | cut h => exact ((run_correct n).1 g h i w).2.2

lemma separate_collect (r : Bool) (q : Fresh ((m ++ b) ++ (p ++ a ++ c))) :
    Separated (collectCopies r p m a b c) := by
  have e := fresh_collect q r
  refine ⟨e.parts.2.simple,e.parts.1,?_⟩
  intro l d path
  change Fresh (l ++ d ++ c)
  rw [Fresh,ends_app,zip_bag path,← ends_app]
  exact e

lemma separate_merge (u : AddCell x y z) (i : Fresh (p ++ (x::l) ++ (y::m))) :
    Separated (.one (.push z) (.zip p l m)) := by
  have g : Fresh ([z] ++ (p ++ l ++ m)) := by
    rw [List.singleton_append,fresh_sum u]
    simp only [Fresh,ends_cons,ends_app] at i ⊢
    convert i using 1
    ac_rfl
  refine ⟨g.parts.1.simple,g.parts.2,?_⟩
  intro a b path
  change Fresh (a ++ (z::b))
  rw [Fresh,ends_app,ends_cons,add_left_comm,← ends_app,zip_bag path]
  rw [Fresh,List.singleton_append,ends_cons] at g
  exact g

lemma loss_return (path : Steps (.loss x l Set.univ) (.val p k)) : Prune x l p :=
  (steps_back path (p:=p) (k:=k) ⟨rfl,rfl⟩).2 (Set.subset_univ _)

lemma separate_brokenL (q : Fresh (((gap A)::l) ++ (y::m))) :
    Separated (.one (.dropL A l y.ty) (.loss y m Set.univ)) := by
  have a : Fresh (l ++ (y::m)) := q
  refine ⟨a.parts.1.simple,a.parts.2,?_⟩
  intro p k path
  have b := a.perm List.perm_append_comm
  rw [List.cons_append,Fresh,ends_cons] at b
  have c : Fresh (m ++ l) := (Multiset.nodup_add.mp b).2.1
  exact (Fresh.drop (loss_return path) c).perm List.perm_append_comm

lemma separate_brokenR (q : Fresh ((x::l) ++ (gap B::m))) :
    Separated (.one (.dropR x.ty B m) (.loss x l Set.univ)) := by
  have a : Fresh ((x::l) ++ m) := by
    rw [Fresh,ends_app] at q ⊢
    exact q
  refine ⟨a.parts.2.simple,a.parts.1,?_⟩
  intro p k path
  rw [List.cons_append,Fresh,ends_cons] at a
  exact Fresh.drop (loss_return path) (Multiset.nodup_add.mp a).2.1

end PWS.LKStar.Units.Structural.Elementary
