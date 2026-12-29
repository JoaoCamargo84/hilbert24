import ProofsWithoutSyntax.LKStarG13UnitLeast
import ProofsWithoutSyntax.LKStarG13SizeLeast

/-! # G13 A2 with ⊤ and ⊥: the least size bounds are 3 and 5

An admissible family with units restricts to an admissible family without them, with the same size
bound and still presenting. So the lower bounds of `LKStarG13SizeLeast` hold with units. The families
`trimT` and `tinyT` attain them. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Fam

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units PWS.LKStar.Units.Structural
open PWS.LKStar.Units.Structural.Syn hiding Frame
open PWS.LKStar.Units.Structural.Syn.Top
open PWS.LKStar.Units.Structural.G13.Down

/-- Admissible at `s`, with units. -/
def Admissible (s : ℕ) (𝓜 : List Schema) : Prop :=
  ∀ S ∈ 𝓜, S.Linear ∧ S.StarFree ∧ S.Sound ∧ S.Bounded s

/-- The size bounds at which some finite admissible family has the property `P`. -/
def Sizes (P : List Schema → Prop) : Set ℕ := {s | ∃ 𝓜, Admissible s 𝓜 ∧ P 𝓜}

/-- Restriction to the calculus without units keeps admissibility. -/
theorem admissible_down {s : ℕ} {𝓜 : List Schema} (h : Admissible s 𝓜) :
    LKStar.Syn.Admissible s (𝓜.filterMap restrict) := by
  intro T m
  obtain ⟨S,k,e⟩ := List.mem_filterMap.mp m
  obtain ⟨a,b,c,d⟩ := h S k
  exact ⟨restrict_linear e a,restrict_starFree e b,restrict_sound e c,restrict_bounded e d⟩

theorem trimT_bounded : ∀ S ∈ trimT, S.Bounded 3 := by
  simp only [trimT,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ k => nomatch k⟩ <;>
    (refine ⟨by decide,by decide,fun i => ?_⟩
     simp only [s_o2b,s_wun_or2,s_wun_ctr,s_wmixL,s_wandR,s_o4,s_o3a,s_o3b,s_o3d,s_m2un_or2,
       s_m2un_ctr,s_m2side_or2,s_m2side_ctr,s_m2and,s_m2mixL,s_m2andL,s_m2andR,s_m1R,s_m1L,s_flip,
       s_absorb,s_absorbT]
     first | exact Nat.zero_le _ | (split <;> simp))

theorem trimT_admissible : Admissible 3 trimT := fun S m =>
  have k := trimT_linear m
  ⟨linear_linear S k,linear_starFree S k,linear_sound S k,trimT_bounded S m⟩

theorem tinyT_admissible : Admissible 5 tinyT := fun S m =>
  have k := tinyT_mixless m
  ⟨mixless_linear S k,mixless_starFree S k,mixless_sound S k,mixless_bounded S k⟩

private lemma inside {s : ℕ} {𝓜 : List Schema} (h : Admissible s 𝓜) :
    ∀ S ∈ 𝓜, S.rhs.uses ⊆ S.lhs.uses := fun S m => (h S m).1.1.2.2.1

/-- **A2, setting L3.** With Mix the least size bound of a presenting family is 3. -/
theorem linear_size (wid : pol.wide = true) : IsLeast (Sizes Presents) 3 := by
  refine ⟨⟨_,trimT_admissible,trimT_presents wid⟩,?_⟩
  rintro s ⟨𝓜,a,h⟩
  exact LKStar.Syn.linear_size.2 ⟨_,admissible_down a,presents_down (inside a) h⟩

/-- **A2, setting L4.** Without Mix the least size bound of a presenting family is 5. -/
theorem mixless_size (wid : pol.wide = true) : IsLeast (Sizes FreePresents) 5 := by
  refine ⟨⟨_,tinyT_admissible,tinyT_free_presents wid⟩,?_⟩
  rintro s ⟨𝓜,a,h⟩
  exact LKStar.Syn.mixless_size.2 ⟨_,admissible_down a,free_down (inside a) h⟩

end PWS.LKStar.Units.Structural.G13.Fam
