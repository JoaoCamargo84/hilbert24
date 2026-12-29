import ProofsWithoutSyntax.LKStarUnitECompoundPoints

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

/-! ## A. A missing dual in the residual target -/

abbrev absentQ : Slot := gap Q.dual
abbrev defaultQ := par (pn 0) absentQ

lemma defaultQ_sound : Sound [defaultQ,pp 0] := by
  have t : Sound [pn 0,pp 0] := (Sound.ax 0 0).perm (.swap ..)
  exact Sound.closePar ((t.gap Q.dual).perm (.swap ..))

lemma defaultQ_step :
    Calculate forest (PQ 0 1) [pn 0,qn 1] defaultQ [pp 0] [pn 0,absentQ] [pp 0] := by
  refine Round.left (by simp [Cell.val]) (by simp [defaultQ,par,Cell.val]) ⟨True.intro,?_⟩
  refine Sweep.fire (a:=atom 0 false 0) (b:=atom 1 false 1)
    (w:=[(pn 0,false)]) (t:=[(qn 1,false)]) (l:=[pn 0]) (m:=[qn 1]) rfl
    (zero_ax 0 0) (zero_ax 1 1) ?_
  let b : Rows := [gap P]
  refine ⟨pn 0,absentQ,[pn 0],[absentQ],b,b,[pp 0],b,rfl,.inl ?_,rfl,rfl,rfl,
    fold_nil_both [P],fold_nil_left [pp 0]⟩
  exact ⟨pn 0 :: b,absentQ,[pp 0],plug 0 0 0 1 [P] [absentQ,pp 0],
    Round.erase (.right ..),rfl⟩

abbrev leftA := board [port,[0],[1]] [conj P Q,P.dual,Q.dual]
abbrev rightA := board [port,[2]] [(conj P Q).dual,P]
abbrev resultA := board [[0],[1],[2]] [P.dual,Q.dual,P]

lemma no_pos_q (u : Site resultA) : u.label ≠ .pos 1 := by
  obtain ⟨z,A,h,v⟩ := u
  simp only [resultA,board] at h
  split_ifs at h <;> cases h <;> intro k <;> cases k

/-- This obstruction applies even to Annals proofs outside G6. -/
theorem unhit_q (Z : Annals resultA) : ¬ ∃ v, (Z.h v).z = [1] := by
  rintro ⟨v,e⟩
  obtain ⟨d⟩ := signing Z
  have lab : ∀ w : Site resultA, w.z = [1] → w.label = .neg 1 := by
    rintro ⟨z,A,a,u⟩ b
    change z = [1] at b
    subst z
    have g : resultA [1] = some Q.dual := rfl
    cases g.symm.trans a
    rfl
  have k := (d.label v).symm.trans (lab _ e)
  rcases q : d.e v with ⟨n,s⟩
  rw [q] at k
  cases a : d.name n with
  | none => cases s <;> simp [unitLabel,a] at k
  | some b =>
    cases s with
    | false => simp [unitLabel,a] at k
    | true =>
      have c : b = 1 := by simpa [unitLabel,a] using k
      subst b
      obtain ⟨w,h⟩ := (d.live (n,false)).mpr (by simp [hasEnd,a])
      exact no_pos_q _ ((d.label w).trans (by simp [h,unitLabel,a]))

theorem no_coverage (Z : Annals resultA) : ¬ Covers Z :=
  fun c => unhit_q Z (c [1] (by change some Q.dual ≠ none; simp))

theorem coverage_example :
    ∃ (X : Annals leftA) (Y : Annals rightA) (Z : Annals resultA),
      Trial P Q [[0],[1]] [[2]] (PQ 0 1) defaultQ [pn 0,qn 1] [pp 0]
        [pn 0,absentQ] [pp 0] X Y Z ∧ StrongAt X 0 ∧ StrongAt Y 0 ∧
      Nat.card Z.W = 2 ∧ ¬ Covers Z := by
  obtain ⟨X,Y,Z,t⟩ := trial (zs:=[[0],[1]]) (ws:=[[2]]) (A:=P) (B:=Q)
    (by constructor <;> simp [port]) (by constructor <;> simp [port])
    (by constructor <;> simp) rfl rfl (pq_sound 0 1 (by decide)) defaultQ_sound defaultQ_step
  refine ⟨X,Y,Z,t,?_,?_,?_,no_coverage Z⟩
  · apply (t.first.mixes (by simp [AllLive,PQ,pn,qn,neg,Cell.val]) 0).mpr
    have w : weight [PQ 0 1,pn 0,qn 1] = 1 := rfl
    rw [w]
    simp [wires,ends,live,Cell.val,bag,PQ,pn,qn,neg]
  · apply (t.second.mixes (by simp [AllLive,defaultQ,par,Cell.val]) 0).mpr
    have w : weight [defaultQ,pp 0] = 0 := rfl
    rw [w]
    simp [wires,ends,live,Cell.val,bag,defaultQ,par,pp,pos]
  · rw [t.result.size]
    change (bag [atom 0 true 0,atom 0 false 0]).card = 2
    simp [bag]


end Examples

end PWS.LKStar.Units.Structural.Compound
