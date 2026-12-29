import ProofsWithoutSyntax.LKStarUnitECompoundObstruction

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers joins pairs singles signing)
open PWS.LKStar.Units.Structural.Image (HasConj HasTensor)

namespace Examples

open Cell
open PWS.LKStar.Units.Structural.Atomic (StrongAt WeakFree FullFree)

/-! ## C. A cross join links two distinct cut witnesses -/

abbrev plus (A : Formula) (s t : Tree ℕ A) : Slot := hit ⟨A,Atomic.glue A s t⟩
abbrev two (a i j : ℕ) : Slot := plus (lit a false) (atom a false i).2 (atom a false j).2
abbrev nn (i j : ℕ) : Slot := hit (Perm.andVal (atom 0 true i) (atom 0 true j))
abbrev full := par (pn 0) (qn 1)
abbrev bothPQ : Slot := plus (conj P Q)
  (Perm.andVal (atom 0 false 0) (atom 1 false 1)).2
  (Perm.andVal (atom 0 false 2) (atom 1 false 3)).2
abbrev ctxC : Rows := [nn 0 2,qn 1,qn 3]
abbrev supply : Rows := [pp 0,qp 1]
abbrev outC : Rows := [nn 0 1,qn 2,qn 3]
abbrev doubles : Rows := [two 0 0 1,two 1 2 3]

lemma full_sound : Sound (full :: supply) := by
  have l : Sound [pn 0,pp 0] := (Sound.ax 0 0).perm (.swap ..)
  have r : Sound [qn 1,qp 1] := (Sound.ax 1 1).perm (.swap ..)
  have h := l.mix r (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag,pn,pp,qn,qp,pos,neg])
  exact Sound.closePar (h.perm (.cons _ (.swap ..)))

lemma expose {α : Type} (a b c d e : α) : [a,b,c,d,e].Perm [b,d,a,c,e] :=
  (List.Perm.swap _ _ _).trans (.cons b (List.perm_middle (l₁:=[a,c]) (l₂:=[e])))

lemma bothPQ_plus : AddCell (PQ 0 1) (PQ 2 3) bothPQ := .plus (conj P Q) _ _

lemma linked_sound : Sound (bothPQ :: ctxC) := by
  have l : Sound [pn 0,PQ 0 1,qn 1] := (pq_sound 0 1 (by decide)).perm (.swap ..)
  have r : Sound [pn 2,PQ 2 3,qn 3] := (pq_sound 2 3 (by decide)).perm (.swap ..)
  have t := l.tensor (l:=[PQ 0 1,qn 1]) (m:=[PQ 2 3,qn 3]) r
    (by simp [Multiset.disjoint_left,ends,live,Cell.val,bag,qn,neg,PQ])
  exact (t.perm (expose _ _ _ _ _)).add bothPQ_plus

abbrev sw := Sweep forest (run forest 2) (conj P Q) full supply

lemma branch (i j : ℕ) :
    sw [(PQ i j,true),(pn i,false),(qn j,false)] [pn 0,qn 1] supply := by
  refine Sweep.fire (a:=atom 0 false i) (b:=atom 1 false j)
    (w:=[(pn i,false)]) (t:=[(qn j,false)]) (l:=[pn i]) (m:=[qn j]) rfl
    (zero_ax 0 i) (zero_ax 1 j) ?_
  let b : Rows := blanks [P,Q]
  exact ⟨pn 0,qn 1,[pn 0],[qn 1],b,b,supply,b,rfl,.inl
    ⟨pn 0 :: b,qn 1,supply,plug 0 i 0 1 [P,Q] (qn 1::supply),
      plug 1 j 1 1 [P,Q] ((pn 0 :: b) ++ supply),rfl⟩,
    rfl,rfl,rfl,fold_nil_both [P,Q],fold_nil_left supply⟩

lemma turn_branch (i j : ℕ) :
    sw [(pn i,false),(PQ i j,true),(qn j,false)] [pn 0,qn 1] supply := by
  refine Sweep.perm ?_ (branch i j)
  exact ⟨[marked (PQ i j),rest (pn i) (pn 0),rest (qn j) (qn 1)],_,.swap _ _ _,
    by simp [Fits,rest,marked,pn,qn,neg,Cell.ty,atom],rfl,rfl,rfl,rfl⟩

lemma two_steps :
    sw [(nn 0 2,false),(PQ 0 1,true),(qn 1,false),(PQ 2 3,true),(qn 3,false)]
      outC doubles := by
  refine Sweep.tensor (a:=atom 0 true 0) (b:=atom 0 true 2)
    (w:=[(PQ 0 1,true),(qn 1,false)]) (t:=[(PQ 2 3,true),(qn 3,false)])
    (l:=[qn 1]) (m:=[qn 1]) (turn_branch 0 1) (turn_branch 2 3) ?_
  exact ⟨[qn 2],[pp 0,qp 2],[qn 3],[pp 1,qp 3],
    Spin.join (atom 0 true 0) (atom 0 true 1) _ _,rfl,rfl,rfl,rfl,rfl,
    Fold.cons (.plus P _ _) (.cons (.plus Q _ _) .nil)⟩

theorem copying_step : Calculate forest bothPQ ctxC full supply outC doubles := by
  refine Round.left (by simp [Cell.val]) (by simp [full,par,Cell.val]) ⟨True.intro,?_⟩
  refine Sweep.split bothPQ_plus (Sweep.perm ?_ two_steps)
  exact ⟨_,_,expose (rest (nn 0 2) (nn 0 1)) (marked (PQ 0 1)) (rest (qn 1) (qn 2))
    (marked (PQ 2 3)) (rest (qn 3) (qn 3)),
    by simp [Fits,rest,marked,nn,qn,neg,Cell.ty,Perm.andVal,atom],rfl,rfl,rfl,rfl⟩


end Examples

end PWS.LKStar.Units.Structural.Compound
