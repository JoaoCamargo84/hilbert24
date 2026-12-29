import ProofsWithoutSyntax.LKStarCompoundLinked

/-!
# A cut below an associated conjunction

The first input has the residual root P ∧ (P̄ ∧ P). The run splits off the outer conjunct, copies
P̄ ∧ P in a cut, and closes the outer conjunction afterwards.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Compound.Examples.Shifted

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val NetAt)
open Cell

/-- P̄ ∧ P -/
abbrev inner (i j : ℕ) : Val ℕ := Perm.andVal (atom 0 true i) (atom 0 false j)
/-- Two copies of it -/
abbrev copies (i j k n : ℕ) : Val ℕ :=
  ⟨conj P.dual P,Atomic.glue _ (inner i j).2 (inner k n).2⟩
abbrev outer (i j k : ℕ) : Slot := hit (Perm.andVal (atom 0 false i) (inner j k))
abbrev after (i j k m n : ℕ) : Slot := hit (Perm.andVal (atom 0 false i) (copies j k m n))
abbrev tail (i j : ℕ) : Val ℕ := Perm.andVal (atom 0 false i) (atom 1 false j)
abbrev three (i j k : ℕ) : Slot := hit (Perm.andVal (atom 0 false i) (tail j k))
abbrev T : Formula := conj P (conj P Q)
abbrev pair (i j : ℕ) : Slot := hit ⟨lit 0 true,Atomic.glue (lit 0 true) (atom 0 true i).2 (atom 0 true j).2⟩

abbrev left : Rows := [outer 2 0 3,qn 1,pn 2,pn 3]
abbrev source : Slot := par (pair 0 1) (qn 2)
abbrev right : Rows := [three 0 1 2]
abbrev out : Rows := [after 4 1 29 3 59,qn 23,pn 4,pair 29 59]
abbrev kept : Rows := [three 1 3 23]

macro "apart_tac" : tactic => `(tactic|
  simp [Multiset.disjoint_left,ends,live,Cell.val,bag,pn,pp,qn,qp,pos,neg])

lemma left_sound : Sound (PQ 0 1 :: left) := by
  have a : Sound [pn 0,pp 0] := (Sound.ax 0 0).perm (.swap ..)
  have b := a.tensor (l:=[pp 0]) (m:=[pn 3]) (Sound.ax 0 3) (by apart_tac)
  have c : Sound [pp 0,hit (inner 0 3),pn 3] := b.perm (.swap ..)
  have d := c.tensor (l:=[hit (inner 0 3),pn 3]) (m:=[qn 1]) (Sound.ax 1 1) (by apart_tac)
  have e : Sound [hit (inner 0 3),PQ 0 1,pn 3,qn 1] := d.perm (.swap ..)
  have f := (Sound.ax 0 2).tensor (l:=[pn 2]) (m:=[PQ 0 1,pn 3,qn 1]) e (by apart_tac)
  refine f.perm ?_
  change [outer 2 0 3,pn 2,PQ 0 1,pn 3,qn 1].Perm [PQ 0 1,outer 2 0 3,qn 1,pn 2,pn 3]
  refine ((List.perm_middle (l₁:=[outer 2 0 3,pn 2]) (a:=PQ 0 1) (l₂:=[pn 3,qn 1]))).trans ?_
  exact .cons _ (.cons _ ((List.perm_append_comm (l₁:=[pn 2,pn 3]) (l₂:=[qn 1]))))

lemma pair_plus (i j : ℕ) : AddCell (pn i) (pn j) (pair i j) := .plus P.dual _ _

lemma right_sound : Sound (source :: right) := by
  have a := (Sound.ax 0 1).tensor (l:=[pn 1]) (m:=[qn 2]) (Sound.ax 1 2) (by apart_tac)
  have b := (Sound.ax 0 0).tensor (l:=[pn 0]) (m:=[pn 1,qn 2]) a (by apart_tac)
  have c : Sound [pn 0,pn 1,qn 2,three 0 1 2] :=
    b.perm (List.perm_append_comm (l₁:=[three 0 1 2]) (l₂:=[pn 0,pn 1,qn 2]))
  exact Sound.closePar (c.add (pair_plus 0 1))

abbrev R := run forest 2
abbrev sw := Sweep forest R (conj P Q) source right

/-! ## The literal cut that copies the inner conjunction -/

abbrev load : Rows := [hit (inner 0 7),pn 7,gap T]
abbrev lit₁ := Sweep forest (run forest 1) P.dual (pp 0) load

lemma hit₁ (i : ℕ) : lit₁ [(pp i,false),(pn i,true)] [pp 0] load := .plugR i rfl

lemma low₁ : lit₁ [(hit (tail 1 2),false),(pn 1,true),(qn 2,false)]
    [hit (tail 0 5),qn 5] [hit (inner 0 14),pn 14,gap T] := by
  refine Sweep.tensor (a:=atom 0 false 1) (b:=atom 1 false 2) (w:=[(pn 1,true)])
    (t:=[(qn 2,false)]) (l:=[]) (m:=[qn 2]) (hit₁ 1) (zero_ax 1 2) ?_
  exact ⟨[],[hit (inner 0 14),pn 14,gap T],[qn 5],blanks (ctx load),
    Spin.join (atom 0 false 0) (atom 1 false 5) _ _,rfl,rfl,rfl,rfl,rfl,
    .cons (.right _) (.cons (.right _) (.cons (.right _) .nil))⟩

lemma both₁ : lit₁ [(three 0 1 2,false),(pn 0,true),(pn 1,true),(qn 2,false)]
    [three 0 1 11,qn 11] [hit (copies 0 14 1 29),pair 14 29,gap T] := by
  refine Sweep.tensor (a:=atom 0 false 0) (b:=tail 1 2) (w:=[(pn 0,true)])
    (t:=[(pn 1,true),(qn 2,false)]) (l:=[]) (m:=[qn 5]) (hit₁ 0) low₁ ?_
  exact ⟨[],[hit (inner 0 14),pn 14,gap T],[qn 11],[hit (inner 1 29),pn 29,gap T],
    Spin.join (atom 0 false 0) (tail 1 11) _ _,rfl,rfl,rfl,rfl,rfl,
    .cons (.plus _ _ _) (.cons (.plus _ _ _) (.cons (.right _) .nil))⟩

lemma first₁ : R (pp 0) load (pair 0 1) [qn 2,three 0 1 2]
    [hit (copies 0 14 1 29),pair 14 29,gap T] [qn 11,three 0 1 11] := by
  refine Round.right (by simp [Cell.val]) (by simp [Cell.val]) ⟨True.intro,?_⟩
  refine Sweep.split (pair_plus 0 1) (Sweep.perm ?_ both₁)
  exact ⟨[rest (three 0 1 2) (three 0 1 11),marked (pn 0),marked (pn 1),rest (qn 2) (qn 11)],
    [marked (pn 0),marked (pn 1),rest (qn 2) (qn 11),rest (three 0 1 2) (three 0 1 11)],
    List.perm_append_comm (l₁:=[_]) (l₂:=[_,_,_]),
    by simp [Fits,rest,marked,qn,neg,Cell.ty,Perm.andVal,atom,dual],rfl,rfl,rfl,rfl⟩

/-! ## The whole run -/

lemma ready₁ : sw [(pp 0,false),(hit (inner 0 3),false),(pn 3,false)]
    [pp 0,hit (inner 0 7),pn 7] [gap T] := by
  have h : sw [(hit (inner 0 3),false),(pp 0,false),(pn 3,false)]
      [hit (inner 0 7),pp 0,pn 7] [gap T] := by
    refine Sweep.tensor (a:=atom 0 true 0) (b:=atom 0 false 3) (w:=[(pp 0,false)])
      (t:=[(pn 3,false)]) (l:=[pp 0]) (m:=[pn 3]) (zero_rev 0 0) (zero_ax 0 3) ?_
    exact ⟨[pp 0],[gap T],[pn 7],[gap T],
      Spin.join (atom 0 true 0) (atom 0 false 7) _ _,rfl,rfl,rfl,rfl,rfl,fold_nil_both [T]⟩
  refine Sweep.perm ?_ h
  exact ⟨[rest (hit (inner 0 3)) (hit (inner 0 7)),rest (pp 0) (pp 0),rest (pn 3) (pn 7)],_,
    .swap _ _ _,by simp [Fits,rest,pp,pn,pos,neg,Cell.ty,Perm.andVal,atom,dual],rfl,rfl,rfl,rfl⟩

lemma fired : sw [(PQ 0 1,true),(hit (inner 0 3),false),(pn 3,false),(qn 1,false)]
    [hit (copies 0 14 1 29),pair 14 29,qn 11] [three 0 1 11] := by
  refine Sweep.fire (a:=atom 0 false 0) (b:=atom 1 false 1)
    (w:=[(hit (inner 0 3),false),(pn 3,false)]) (t:=[(qn 1,false)])
    (l:=[hit (inner 0 7),pn 7]) (m:=[qn 1]) rfl ready₁ (zero_ax 1 1) ?_
  exact ⟨pair 0 1,qn 2,[hit (copies 0 14 1 29),pair 14 29],[qn 11],[gap T],[gap T],
    [three 0 1 11],[gap T],rfl,.inl
      ⟨[hit (copies 0 14 1 29),pair 14 29,gap T],qn 11,[three 0 1 11],first₁,
        plug 1 1 11 1 [T] _,rfl⟩,rfl,rfl,rfl,fold_nil_both [T],.cons (.left (three 0 1 11)) .nil⟩

lemma nested : sw [(outer 2 0 3,false),(pn 2,false),(PQ 0 1,true),(qn 1,false),(pn 3,false)]
    [after 4 1 29 3 59,pn 4,qn 23,pair 29 59] kept := by
  have h : sw [(hit (inner 0 3),false),(PQ 0 1,true),(qn 1,false),(pn 3,false)]
      [hit (copies 0 14 1 29),qn 11,pair 14 29] [three 0 1 11] := by
    refine Sweep.perm ?_ fired
    exact ⟨[marked (PQ 0 1),rest (hit (inner 0 3)) (hit (copies 0 14 1 29)),
      rest (pn 3) (pair 14 29),rest (qn 1) (qn 11)],
      [rest (hit (inner 0 3)) (hit (copies 0 14 1 29)),marked (PQ 0 1),rest (qn 1) (qn 11),
        rest (pn 3) (pair 14 29)],(List.Perm.swap _ _ _).trans (.cons _ (.cons _ (.swap _ _ _))),
      by simp [Fits,rest,marked,pn,qn,neg,Cell.ty,Perm.andVal,atom,dual],rfl,rfl,rfl,rfl⟩
  refine Sweep.tensor (a:=atom 0 false 2) (b:=inner 0 3) (w:=[(pn 2,false)])
    (t:=[(PQ 0 1,true),(qn 1,false),(pn 3,false)]) (l:=[pn 2]) (m:=[qn 11,pair 14 29])
    (zero_ax 0 2) h ?_
  exact ⟨[pn 4],[gap T],[qn 23,pair 29 59],kept,
    Spin.join (atom 0 false 4) (copies 1 29 3 59) _ _,rfl,rfl,rfl,rfl,rfl,.cons (.left (three 1 3 23)) .nil⟩

theorem step : Calculate forest (PQ 0 1) left source right out kept := by
  refine Round.left (by simp [Cell.val]) (by simp [source,par,Cell.val]) ⟨True.intro,?_⟩
  refine Sweep.perm ?_ nested
  refine ⟨[rest (outer 2 0 3) (after 4 1 29 3 59),rest (pn 2) (pn 4),marked (PQ 0 1),
    rest (qn 1) (qn 23),rest (pn 3) (pair 29 59)],
    [marked (PQ 0 1),rest (outer 2 0 3) (after 4 1 29 3 59),rest (qn 1) (qn 23),
      rest (pn 2) (pn 4),rest (pn 3) (pair 29 59)],?_,
    by simp [Fits,rest,marked,pn,qn,neg,Cell.ty,Perm.andVal,atom,dual],rfl,rfl,rfl,rfl⟩
  exact (List.perm_middle (l₁:=[_,_]) (l₂:=[_,_])).trans (.cons _ (.cons _ (.swap _ _ _)))

end PWS.LKStar.Compound.Examples.Shifted
