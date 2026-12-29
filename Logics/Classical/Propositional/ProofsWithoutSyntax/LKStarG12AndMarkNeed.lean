import ProofsWithoutSyntax.LKStarG12AndMark
import ProofsWithoutSyntax.LKStarG11AndMarkNeed

/-! # c3: the two schemes that move a mark into a premise of a conjunction are needed -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Tint.AndMark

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
open PWS.LKStar.Syn.Need.AndMark (leftPair rightPair leftCore rightCore left_same right_same in_noOr)
open PWS.LKStar.Syn.Need.Act (side l d)
open Weak.WPT

set_option linter.unusedSimpArgs false

lemma no_act (s : Bool) (o) : ¬ (model s).act ∅ ∅ o := by
  cases s
  · rintro ⟨-,h,-⟩; exact (Set.singleton_ne_empty _ h.symm)
  · rintro ⟨-,h,-⟩; exact (Set.singleton_ne_empty _ h.symm)

lemma left_state : ∃ u, (model true).eval (embed leftPair) u ∧ u.at' [3] ≠ ∅ := by
  let M := model true
  have h₁ : M.eval (.and [4] (.ax [0,4] [3,1,0] 1) (.ax [1,4] [1,3] 2)) _ :=
    ⟨M.one 1 [0,4] [3,1,0],M.one 2 [1,4] [1,3],{2},.inr ⟨1,rfl⟩,.inr ⟨2,rfl⟩,
      by simp [one],.inl ⟨.inr ?_,?_,rfl⟩,rfl⟩
  have h₂ : M.eval (.and [3] (.ax [0,3] [2,1,0] 1) (.and [4] (.ax [0,4] [3,1,0] 1) (.ax [1,4] [1,3] 2))) _ :=
    ⟨M.one 0 [0,3] [2,1,0],_,{2},.inr ⟨0,rfl⟩,h₁,by simp [one,St.and],.inl ⟨.inl ?_,?_,rfl⟩,rfl⟩
  have h₃ : M.eval (.un .ctr [1,0] (.and [3] (.ax [0,3] [2,1,0] 1) (.and [4] (.ax [0,4] [3,1,0] 1) (.ax [1,4] [1,3] 2)))) _ := ⟨_,h₂,?_,rfl⟩
  refine ⟨_,⟨.none',_,∅,.inl rfl,h₃,by simp [St.none'],
    .inr ⟨rfl,.inl ⟨St.at_none,.inr ⟨⟨?_,?_⟩,?_⟩⟩⟩,rfl⟩,?_⟩
  case refine_1 => simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]
  case refine_2 => simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]
  case refine_4 => exact Set.nonempty_iff_ne_empty.mp ⟨2,by simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]⟩
  case refine_3 =>
    intro c hc
    have : c = 0 ∨ c = 1 := by
      simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁] at hc; omega
    rcases this with rfl | rfl <;> refine ⟨by decide,?_⟩ <;> ext w <;>
      simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁] <;> grind
  all_goals first
    | (ext c; simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]; done)
    | (simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]; done)
    | (refine Set.disjoint_left.mpr fun c hc hc' => ?_
       simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁] at hc hc'; omega)

lemma right_state : ∃ u, (model false).eval (embed rightPair) u ∧ u.at' [3] ≠ ∅ := by
  let M := model false
  have h₁ : M.eval (.and [4] (.ax [0,4] [0,3] 2) (.ax [1,4] [3,1,0] 1)) _ :=
    ⟨M.one 2 [0,4] [0,3],M.one 1 [1,4] [3,1,0],{2},.inr ⟨2,rfl⟩,.inr ⟨1,rfl⟩,
      by simp [one],.inl ⟨.inr ?_,?_,rfl⟩,rfl⟩
  have h₂ : M.eval (.and [3] (.and [4] (.ax [0,4] [0,3] 2) (.ax [1,4] [3,1,0] 1)) (.ax [1,3] [2,1,0] 1)) _ :=
    ⟨_,M.one 0 [1,3] [2,1,0],{2},h₁,.inr ⟨0,rfl⟩,by simp [one,St.and],.inl ⟨.inl ?_,?_,rfl⟩,rfl⟩
  have h₃ : M.eval (.un .ctr [1,0] (.and [3] (.and [4] (.ax [0,4] [0,3] 2) (.ax [1,4] [3,1,0] 1)) (.ax [1,3] [2,1,0] 1))) _ := ⟨_,h₂,?_,rfl⟩
  refine ⟨_,⟨.none',_,∅,.inl rfl,h₃,by simp [St.none'],
    .inr ⟨rfl,.inl ⟨St.at_none,.inr ⟨⟨?_,?_⟩,?_⟩⟩⟩,rfl⟩,?_⟩
  case refine_1 => simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]
  case refine_2 => simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]
  case refine_4 => exact Set.nonempty_iff_ne_empty.mp ⟨2,by simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]⟩
  case refine_3 =>
    intro c hc
    have : c = 0 ∨ c = 1 := by
      simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁] at hc; omega
    rcases this with rfl | rfl <;> refine ⟨by decide,?_⟩ <;> ext w <;>
      simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁] <;> grind
  all_goals first
    | (ext c; simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]; done)
    | (simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁]; done)
    | (refine Set.disjoint_left.mpr fun c hc hc' => ?_
       simp [M,St.at',St.and,St.un,St.none',andS,unS,one,model,i₀,i₁] at hc hc'; omega)

theorem c3_m2andL : Qc3 s_m2andL := by
  refine c3_single (k := .m2andL) (laws (s := true)) closed_noOr (no_act _) left_same ?_
    (ne_of (z := [3]) (x := [1]) (y := [2]) (n := 0) left_state rfl (by decide) (by decide))
  exact in_noOr (by decide +kernel)

theorem c3_m2andR : Qc3 s_m2andR := by
  refine c3_single (k := .m2andR) (laws (s := false)) closed_noOr (no_act _) right_same ?_
    (ne_of (z := [3]) (x := [1]) (y := [2]) (n := 0) right_state rfl (by decide) (by decide))
  exact in_noOr (by decide +kernel)

end PWS.LKStar.G12.Tint.AndMark
