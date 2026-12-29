import ProofsWithoutSyntax.LKStarElementaryRules

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell

/-! The local split checks are necessary. In a supplied calculation
every branch is actually closed under the colour involution, even
though the relation on raw marked rows does not ask for this. -/

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


lemma Paired.of_eq (h : ends l = ends m) (g : Paired m) : Paired l := by
  rwa [Paired,h]

lemma Paired.append (h : Paired l) (g : Paired m) : Paired (l ++ m) := by
  simp only [Paired,ends_app,Multiset.mem_add]
  exact fun u => Or.imp (h u) (g u)

lemma Paired.tensor {h' : Val ℕ} (h : Paired (hit j::l)) (g : Paired (hit h'::m)) :
    Paired (hit (Perm.andVal j h') :: (l ++ m)) := by
  apply Paired.of_eq _ (h.append g)
  simp only [ends_cons,ends_app,Cell.draw,graph_and,support_fork]
  ac_rfl

lemma Paired.merge (g : AddCell x y z) (h : Paired (x::y::l)) : Paired (z::l) := by
  apply Paired.of_eq _ h
  simp only [ends_cons,g.draw,support_merge,add_assoc]

lemma Paired.ax (a i : ℕ) : Paired [hit (atom a false i),hit (atom a true i)] := by
  intro u m
  have r := (Sound.ax a i).raw.choose_spec
  exact r.paired u m

theorem paired {R : Cut} (h : Sweep forest R A z f w l d) : Paired (input w) := by
  induction h with
  | ax | plugL | plugR => exact Paired.ax _ _
  | perm r _ ih =>
    obtain ⟨a,b,k,_,rfl,rfl,_⟩ := r
    apply Paired.of_eq _ ih
    exact bag_perm (((k.map Prod.fst).map Prod.fst).filterMap Cell.val).symm
  | gap _ _ ih => exact ih
  | par _ ih => exact Paired.of_eq (par_ends _ _ _) ih
  | sum u _ _ ih | split u _ ih => exact Paired.merge u ih
  | mix _ _ _ i j => rw [input_app]; exact i.append j
  | tensor _ _ _ i j | fire _ _ _ _ i j =>
    rw [input_cons,input_app]
    exact Paired.tensor i j

end PWS.LKStar.Elementary
