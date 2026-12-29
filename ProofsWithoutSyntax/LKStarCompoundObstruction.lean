import ProofsWithoutSyntax.LKStarCompoundCoverage

noncomputable section
open scoped Classical

namespace PWS.LKStar.Compound

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val NetAt)

namespace Examples

open Cell
open Atomic (StrongAt WeakFree FullFree)

/-! ## B. Two pairs remain after the last conjunction disappears -/

abbrev otherP := pos 1 1
abbrev otherN := neg 1 1
abbrev focusB : Slot := hit (Perm.andVal (atom 0 false 0) (atom 0 true 2))
abbrev internal := par (pn 0) (pp 0)
abbrev tailB : Rows := [pn 0,pos 1 3,neg 1 3]
abbrev contextB : Rows := [pn 0,otherP,otherN] ++ [pp 2]
abbrev outputB := tailB ++ [pp 0]

lemma soundB : Sound (focusB :: contextB) := by
  have h : Sound [pp 0,pn 0,otherP,otherN] :=
    (Sound.ax 0 0).mix (Sound.ax 1 1) (by simp [Multiset.disjoint_left,ends,bag,live,Cell.val])
  have k : Sound [pn 2,pp 2] := (Sound.ax 0 2).perm (.swap ..)
  exact h.tensor (l:=[pn 0,otherP,otherN]) (m:=[pp 2]) k
    (by simp [Multiset.disjoint_left,ends,bag,live,Cell.val,pp,pn,otherP,otherN,pos,neg])

lemma internal_sound : Sound [internal] :=
  Sound.closePar ((Sound.ax 0 0).perm (.swap ..))

lemma opposite_point :
    run forest 2 (pp 0) tailB (pn 0) [pp 0] tailB [pp 0] := by
  refine Round.right (by simp [Cell.val]) (by simp [Cell.val]) ⟨True.intro,?_⟩
  exact .perm (w:=[(pp 0,false),(pn 0,true)])
    ⟨[rest (pp 0) (pp 0),marked (pn 0)],_,.swap _ _ [],
      by simp [rest,marked,Fits],rfl,rfl,rfl,rfl⟩ (.plugR 0 rfl)

lemma carry_pair :
    Sweep forest (run forest 2) (conj P P.dual) internal []
      (quiet [pp 0,pn 0,otherP,otherN]) (pp 0 :: tailB) [] := by
  refine .mix (w:=quiet [pp 0,pn 0]) (t:=quiet [otherP,otherN])
    (zero_ax 0 0) (zero_ax 1 1) ?_
  exact ⟨rfl,Fold.nil⟩

lemma internal_step :
    Calculate forest focusB contextB internal [] outputB [] := by
  refine Round.left (by simp [Cell.val]) (by simp [internal,par,Cell.val]) ⟨True.intro,?_⟩
  refine Sweep.fire (a:=atom 0 false 0) (b:=atom 0 true 2)
    (w:=quiet [pn 0,otherP,otherN]) (t:=quiet [pp 2]) (l:=tailB) (m:=[pp 2]) rfl
    carry_pair (zero_rev 0 2) ?_
  exact ⟨pn 0,pp 0,tailB,[pp 0],[],[],[],[],rfl,.inl
    ⟨tailB,pp 0,[],opposite_point,plugNeg 0 2 0 1 tailB,rfl⟩,
    rfl,rfl,rfl,Fold.nil,Fold.nil⟩

abbrev leftB := board [port,[0],[2],[3],[1]] [conj P P.dual,P.dual,Q,Q.dual,P]
abbrev rightB := board [port] [(conj P P.dual).dual]
abbrev resultB := board [[0],[2],[3],[1]] [P.dual,Q,Q.dual,P]

lemma only_literals : ¬ HasConj resultB := by
  rintro ⟨z,D,m,w⟩
  simp only [resultB,board] at m
  split_ifs at m <;> cases m <;> exact w

theorem mixfree_obstruction :
    ∃ (X : Annals leftB) (Y : Annals rightB) (Z : Annals resultB),
      Trial P P.dual [[0],[2],[3],[1]] [] focusB internal contextB [] outputB [] X Y Z ∧
      WeakFree X ∧ FullFree X ∧ WeakFree Y ∧ FullFree Y ∧
      Nat.card Z.W = 4 ∧ joins Z = 0 ∧ (∀ k, StrongAt Z k ↔ k = 1) ∧
      ¬ WeakFree Z ∧ ¬ FullFree Z := by
  obtain ⟨X,Y,Z,t⟩ := trial (zs:=[[0],[2],[3],[1]]) (ws:=[]) (A:=P) (B:=P.dual)
    (by constructor <;> simp [port,contextB]) (by constructor <;> simp [port])
    (by constructor <;> simp [contextB]) rfl rfl soundB internal_sound internal_step
  have a := t.first.images
  have b := t.second.images
  have c := t.result.images
  have g : HasConj leftB := ⟨port,conj P P.dual,rfl,True.intro⟩
  have j : Nat.card Y.W = 2 := by
    rw [t.second.size]
    simp [ends,live,Cell.val,bag,internal,par]
  have n : Nat.card Z.W = 4 := by
    rw [t.result.size]
    simp [ends,live,Cell.val,bag,outputB,tailB,pn,pp,pos,neg]
  have w : joins Z = 0 := t.result.count
  have m : ¬ (HasConj resultB ∨ Nat.card Z.W = 2) := not_or.mpr ⟨only_literals,by omega⟩
  refine ⟨X,Y,Z,t,a.weakFree.mpr (.inl g),a.fullFree.mpr (.inl g),
    b.weakFree.mpr (.inr j),b.fullFree.mpr (.inr j),n,w,?_,
    fun r => m (c.weakFree.mp r),fun r => m (c.fullFree.mp r)⟩
  intro k
  have cov : Covers Z := (t.result.view.covered t.result.enum).mpr
    (by simp [AllLive,outputB,tailB,Cell.val])
  exact (c.count k).trans (by rw [n,w,and_iff_right cov]; omega)


end Examples

end PWS.LKStar.Compound
