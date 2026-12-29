import ProofsWithoutSyntax.LKStarG11AndMark
import ProofsWithoutSyntax.LKStarG11Models

/-! # The two schemes that move a mark into a premise of a conjunction are needed -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.AndMark

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self side l d)
open Col Weak.WPT

lemma no_act (s : Bool) (o) : ¬ (model s).act ∅ ∅ o := by
  cases s
  · rintro ⟨-,h,-⟩; exact (Set.singleton_ne_empty _ h.symm)
  · rintro ⟨-,h,-⟩; exact (Set.singleton_ne_empty _ h.symm)

set_option linter.unusedSimpArgs false

/-- The root `[1,0]` holds two literals whose links end in two conjunctions. -/
def leftPair : Weak.WPT := side (un .ctr [1,0]
  (and [3] (ax [0,3] [2,1,0] 1) (and [4] (ax [0,4] [3,1,0] 1) (ax [1,4] [1,3] 2))))

def rightPair : Weak.WPT := side (un .ctr [1,0]
  (and [3] (and [4] (ax [0,4] [0,3] 2) (ax [1,4] [3,1,0] 1)) (ax [1,3] [2,1,0] 1)))

def leftCore : Weak.WPT := wk [0] (.conj (l 5) (d 1)) (wk [3] (.conj (l 1) (d 2))
  (wk [4] (.conj (l 1) (l 2)) (ax [1] [2] 0)))

def rightCore : Weak.WPT := wk [0] (.conj (l 5) (d 1)) (wk [3] (.conj (d 2) (l 1))
  (wk [4] (.conj (l 2) (l 1)) (ax [1] [2] 0)))

lemma left_same : Check.same 14 leftPair leftCore = true := by decide +kernel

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

/-- No disjunction occurs in the conclusion. -/
def orFree : Formula → Bool
  | .lit _ _ => true
  | .conj A B => orFree A && orFree B
  | .disj _ _ => false

lemma noOr_of {A : Formula} (h : orFree A = true) : NoOr A := by
  induction A with
  | lit => trivial
  | conj A B i j => simp only [orFree,Bool.and_eq_true] at h; exact ⟨i h.1,j h.2⟩
  | disj => cases h

lemma in_noOr {a : Weak.WPT}
    (h : ((Check.keys (embed a)).all fun z => (a.concl z).all orFree) = true) : In NoOr a.concl := by
  intro z A e
  have m : z ∈ Check.keys (embed a) := Check.mem_keys (by rw [embed_concl,e]; simp)
  have := List.all_eq_true.mp h z m
  rw [e] at this
  exact noOr_of (by simpa using this)

lemma right_same : Check.same 14 rightPair rightCore = true := by decide +kernel

theorem m2andL_needed : Needed FreePresents mixless s_m2andL := by
  refine Col.needed_single (k := .m2andL) (laws (s := true)) closed_noOr (no_act _) left_same ?_ rfl
    rfl (ne_of (z := [3]) (x := [1]) (y := [2]) (n := 0) left_state rfl (by decide) (by decide))
  exact in_noOr (by decide +kernel)

theorem m2andR_needed : Needed FreePresents mixless s_m2andR := by
  refine Col.needed_single (k := .m2andR) (laws (s := false)) closed_noOr (no_act _) right_same ?_ rfl
    rfl (ne_of (z := [3]) (x := [1]) (y := [2]) (n := 0) right_state rfl (by decide) (by decide))
  exact in_noOr (by decide +kernel)

end PWS.LKStar.Syn.Need.AndMark
