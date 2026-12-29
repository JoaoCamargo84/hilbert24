import ProofsWithoutSyntax.LKStarG12SideMark
import ProofsWithoutSyntax.LKStarG11SideMarkNeed
import Mathlib.Tactic.FinCases

/-! # c3: the two schemes that move a mark past a joining rule are needed -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Tint.SideMark

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch Closed In In.wk In.un In.andL In.andR i₀ i₁ base St Keep Keep.sub un_roots ctr_roots comm_spec assoc_spec
  aaL_facts aaR_facts drop_equiv indep_cons base_suffix base_two base_three keep_of suffix_moved
  andS_aa00 andS_aa01 andS_aa10 andS_aa11)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self unS_comm
  mem_unS_child mem_andS_child andS_unL andS_unR input_cases)
open PWS.LKStar.Syn.Need.Col (st_ext NoOr closed_noOr move_eq)
open PWS.LKStar.G12.Erase (Real)

open PWS.LKStar.G12.Tint PWS.LKStar.G12.Tint.Col
open PWS.LKStar.Syn.Need.SideMark (orPair ctrPair orCore ctrCore or_same ctr_same)
open PWS.LKStar.Syn.Need.Act (side l d)
open Weak.WPT

set_option linter.unusedSimpArgs false

/-- States agree with sets given by their members. -/
lemma set_eq {a b : Set Colour} (h : ∀ i c, (i,c) ∈ a ↔ (i,c) ∈ b) : a = b := by
  ext ⟨i,c⟩; exact h i c

lemma on_first (k : Bool) {a b : Set Colour} (h : a = {((0 : Fin 4),true),(1,true)})
    (h' : b = {((2 : Fin 4),true),(3,true)}) : on k .or₂ a b := by
  subst h h'
  refine ⟨fun i => ?_,fun i => ?_,.inl fun i => ?_⟩ <;> fin_cases i <;> simp [mate]

lemma on_second (i : Fin 4) {a b : Set Colour} (h : a = {(i,false)}) (h' : b = {(mate i,false)}) :
    on true .or₂ a b := by
  subst h h'
  exact ⟨fun j => by simp,fun j => by simp,.inr (.inr ⟨rfl,i,rfl,rfl⟩)⟩

set_option maxHeartbeats 2000000 in
lemma or_state : ∃ u, (model true).eval (embed orPair) u ∧ u.at' [3] ≠ ∅ := by
  let M := model true
  have a0 : M.eval (.and [0,1,0] (.ax [0,0,1,0] [0,0,3] 1) (.ax [1,0,1,0] [1,0,3] 2)) _ :=
    ⟨M.one 0 [0,0,1,0] [0,0,3],M.one 1 [1,0,1,0] [1,0,3],
      {(0,true),(1,true)},.inr ⟨0,rfl⟩,.inr ⟨1,rfl⟩,by simp [one],
      .inl (.inl ⟨0,?a0l,?a0r,rfl⟩),rfl⟩
  have b0 : M.eval (.un .or₂ [0,3] (.and [0,1,0] (.ax [0,0,1,0] [0,0,3] 1) (.ax [1,0,1,0] [1,0,3] 2))) _ := ⟨_,a0,?b0,rfl⟩
  have a1 : M.eval (.and [1,1,0] (.ax [0,1,1,0] [0,1,3] 3) (.ax [1,1,1,0] [1,1,3] 4)) _ :=
    ⟨M.one 2 [0,1,1,0] [0,1,3],M.one 3 [1,1,1,0] [1,1,3],
      {(2,true),(3,true)},.inr ⟨2,rfl⟩,.inr ⟨3,rfl⟩,by simp [one],
      .inl (.inl ⟨2,?a1l,?a1r,rfl⟩),rfl⟩
  have b1 : M.eval (.un .or₂ [1,3] (.and [1,1,0] (.ax [0,1,1,0] [0,1,3] 3) (.ax [1,1,1,0] [1,1,3] 4))) _ := ⟨_,a1,?b1,rfl⟩
  have w : M.eval (.and [3] (.un .or₂ [0,3] (.and [0,1,0] (.ax [0,0,1,0] [0,0,3] 1) (.ax [1,0,1,0] [1,0,3] 2))) (.un .or₂ [1,3] (.and [1,1,0] (.ax [0,1,1,0] [0,1,3] 3) (.ax [1,1,1,0] [1,1,3] 4)))) _ := ⟨_,_,{c | c.2 = false},b0,b1,?wd,.inl (.inr ⟨?wl,?wr,rfl⟩),rfl⟩
  have z : M.eval (.un .or₂ [1,0] (.and [3] (.un .or₂ [0,3] (.and [0,1,0] (.ax [0,0,1,0] [0,0,3] 1) (.ax [1,0,1,0] [1,0,3] 2))) (.un .or₂ [1,3] (.and [1,1,0] (.ax [0,1,1,0] [0,1,3] 3) (.ax [1,1,1,0] [1,1,3] 4))))) _ := ⟨_,w,?z,rfl⟩
  refine ⟨_,⟨.none',_,∅,.inl rfl,z,by simp [St.none'],
    .inr ⟨rfl,.inl ⟨St.at_none,.inr ⟨?h₁,?h₂⟩⟩⟩,rfl⟩,?n⟩
  case n => exact Set.nonempty_iff_ne_empty.mp ⟨((0 : Fin 4),false),by simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]⟩
  case wd =>
    refine Set.disjoint_left.mpr fun c h h' => ?_
    fin_cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate] at h h'
  case h₁ => intro j c; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]
  case h₂ =>
    intro i j
    trans ({[3]} : Set Addr)
    · ext w; fin_cases i <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate] <;> grind
    · ext w; fin_cases j <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate] <;> grind
  case z => refine on_first _ ?_ ?_ <;> (refine set_eq fun j c => ?_; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]; done)
  case b0 => refine on_second 0 ?_ ?_ <;> (refine set_eq fun j c => ?_; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]; done)
  case b1 => refine on_second 2 ?_ ?_ <;> (refine set_eq fun j c => ?_; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]; done)
  all_goals (refine set_eq fun j c => ?_; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]; done)

set_option maxHeartbeats 2000000 in
lemma ctr_state : ∃ u, (model false).eval (embed ctrPair) u ∧ u.at' [3] ≠ ∅ := by
  let M := model false
  have a0 : M.eval (.and [0,1,0] (.ax [0,0,1,0] [2,0,3] 1) (.ax [1,0,1,0] [3,0,3] 1)) _ :=
    ⟨M.one 0 [0,0,1,0] [2,0,3],M.one 1 [1,0,1,0] [3,0,3],
      {(0,true),(1,true)},.inr ⟨0,rfl⟩,.inr ⟨1,rfl⟩,by simp [one],
      .inl (.inl ⟨0,?a0l,?a0r,rfl⟩),rfl⟩
  have b0 : M.eval (.un .ctr [0,3] (.and [0,1,0] (.ax [0,0,1,0] [2,0,3] 1) (.ax [1,0,1,0] [3,0,3] 1))) _ := ⟨_,a0,?b0,rfl⟩
  have a1 : M.eval (.and [1,1,0] (.ax [0,1,1,0] [2,1,3] 3) (.ax [1,1,1,0] [3,1,3] 3)) _ :=
    ⟨M.one 2 [0,1,1,0] [2,1,3],M.one 3 [1,1,1,0] [3,1,3],
      {(2,true),(3,true)},.inr ⟨2,rfl⟩,.inr ⟨3,rfl⟩,by simp [one],
      .inl (.inl ⟨2,?a1l,?a1r,rfl⟩),rfl⟩
  have b1 : M.eval (.un .ctr [1,3] (.and [1,1,0] (.ax [0,1,1,0] [2,1,3] 3) (.ax [1,1,1,0] [3,1,3] 3))) _ := ⟨_,a1,?b1,rfl⟩
  have w : M.eval (.and [3] (.un .ctr [0,3] (.and [0,1,0] (.ax [0,0,1,0] [2,0,3] 1) (.ax [1,0,1,0] [3,0,3] 1))) (.un .ctr [1,3] (.and [1,1,0] (.ax [0,1,1,0] [2,1,3] 3) (.ax [1,1,1,0] [3,1,3] 3)))) _ := ⟨_,_,{c | c.2 = false},b0,b1,?wd,.inl (.inr ⟨?wl,?wr,rfl⟩),rfl⟩
  have z : M.eval (.un .or₂ [1,0] (.and [3] (.un .ctr [0,3] (.and [0,1,0] (.ax [0,0,1,0] [2,0,3] 1) (.ax [1,0,1,0] [3,0,3] 1))) (.un .ctr [1,3] (.and [1,1,0] (.ax [0,1,1,0] [2,1,3] 3) (.ax [1,1,1,0] [3,1,3] 3))))) _ := ⟨_,w,?z,rfl⟩
  refine ⟨_,⟨.none',_,∅,.inl rfl,z,by simp [St.none'],
    .inr ⟨rfl,.inl ⟨St.at_none,.inr ⟨?h₁,?h₂⟩⟩⟩,rfl⟩,?n⟩
  case n => exact Set.nonempty_iff_ne_empty.mp ⟨((0 : Fin 4),false),by simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]⟩
  case wd =>
    refine Set.disjoint_left.mpr fun c h h' => ?_
    fin_cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate] at h h'
  case h₁ => intro j c; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]
  case h₂ =>
    intro i j
    trans ({[3]} : Set Addr)
    · ext w; fin_cases i <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate] <;> grind
    · ext w; fin_cases j <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate] <;> grind
  case z => refine on_first _ ?_ ?_ <;> (refine set_eq fun j c => ?_; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]; done)
  case b0 => refine .inr (.inr ⟨rfl,0,?_,?_⟩) <;> (refine set_eq fun j c => ?_; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]; done)
  case b1 => refine .inr (.inr ⟨rfl,2,?_,?_⟩) <;> (refine set_eq fun j c => ?_; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]; done)
  all_goals (refine set_eq fun j c => ?_; fin_cases j <;> cases c <;> simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁,mate]; done)

theorem c3_m2side_or2 : Qc3 s_m2side_or2 :=
  c3_single (k := .m2side_or2) (laws (k := true)) ⟨fun _ => ⟨trivial,trivial⟩,
    fun _ => ⟨trivial,trivial⟩⟩ (no_act _) or_same (fun _ _ _ => trivial)
    (ne_of (z := [3]) (x := [1]) (y := [2]) (n := 0) or_state rfl (by decide) (by decide))

theorem c3_m2side_ctr : Qc3 s_m2side_ctr :=
  c3_single (k := .m2side_ctr) (laws (k := false)) ⟨fun _ => ⟨trivial,trivial⟩,
    fun _ => ⟨trivial,trivial⟩⟩ (no_act _) ctr_same (fun _ _ _ => trivial)
    (ne_of (z := [3]) (x := [1]) (y := [2]) (n := 0) ctr_state rfl (by decide) (by decide))

end PWS.LKStar.G12.Tint.SideMark
