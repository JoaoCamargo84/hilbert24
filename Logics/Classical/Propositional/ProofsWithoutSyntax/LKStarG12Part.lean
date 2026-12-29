import ProofsWithoutSyntax.LKStarG12MarkMix
import ProofsWithoutSyntax.LKStarG12BarrierNeed
import ProofsWithoutSyntax.LKStarG12MarkWeak
import ProofsWithoutSyntax.LKStarG12MixWeak
import ProofsWithoutSyntax.LKStarG12OrWeak
import ProofsWithoutSyntax.LKStarG12SideMarkNeed
import ProofsWithoutSyntax.LKStarG12AndMarkNeed
import ProofsWithoutSyntax.LKStarG12ActNeed
import ProofsWithoutSyntax.LKStarG12Shape
import ProofsWithoutSyntax.LKStarG12NoM3

/-! # c3: 22 schemes that present equality, and none of them can be deleted -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12

open PWS.LKStar.Syn
open PWS.LKStar.Syn.Need (Nm sch)

/-- The presenting part. -/
def part : List Schema :=
  [s_o2b,s_wun_or2,s_wun_ctr,s_wmixL,s_o4,s_o3a,s_o3b,s_o3d,s_m2un_or2,s_m2un_ctr,s_m2side_or2,
    s_m2side_ctr,s_m2and,s_m2mixL,s_m2andL,s_m2andR,s_m3,s_flip,s_absorb,s_wandR,s_m6R,s_m6L]

lemma part_core : part = @Erase.core Erase.six := rfl

lemma part_sub : part ⊆ linear := part_core ▸ @Erase.core_sub Erase.six

def partNames : List Nm := Erase.basic ++ [.wandR,.m6R,.m6L]

lemma part_names : part = partNames.map sch := rfl

lemma part_nodup : part.Nodup := by
  rw [part_names]
  exact List.Nodup.map (fun _ _ e => Erase.sch_injective e) (by simp [partNames,Erase.basic])

lemma mem_part {n : Nm} : sch n ∈ part ↔ n ∈ partNames := by
  rw [part_names]
  exact ⟨fun m => by
    obtain ⟨k,a,e⟩ := List.mem_map.mp m
    exact Erase.sch_injective e ▸ a,List.mem_map_of_mem⟩

/-- **c3**: a named part that presents equality and from which no scheme can be deleted. -/
theorem c3_part : Qc3Part part := by
  refine ⟨part_nodup,part_sub,part_core ▸ Erase.six_presents,fun S m => ?_⟩
  -- the scheme is needed in the whole family
  have up {n : Nm} (c : Qc3 (sch n)) : ¬ Presents (part.erase (sch n)) := fun h =>
    c (Erase.presents_mono (fun T k => by
      have k := (part_nodup.mem_erase_iff).mp k
      exact (List.mem_erase_of_ne k.1).mpr (part_sub k.2)) List.erase_subset h)
  have sub (T : Schema) : part.erase T ⊆ linear := fun _ k => part_sub (List.mem_of_mem_erase k)
  -- a scheme that is not in the part
  have no {n : Nm} (T : Schema) (k : n ∉ partNames) : sch n ∉ part.erase T := fun h =>
    k (mem_part.mp (List.mem_of_mem_erase h))
  have self (T : Schema) : T ∉ part.erase T := fun h => ((part_nodup.mem_erase_iff).mp h).1 rfl
  simp only [part,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Need.Act.o2_needed _ (sub _) (no (n := .o2a) _ (by simp [partNames,Erase.basic])) (self _)
  · exact up (n := .wun_or2) Need.OrWeak.c3_wun_or2
  · exact up (n := .wun_ctr) Field.Barrier.c3_wun_ctr
  · exact Field.MixWeak.wmix_needed _ (sub _) (self _) (no (n := .wmixR) _ (by simp [partNames,Erase.basic]))
  · exact up (n := .o4) Need.c3_o4
  · exact up (n := .o3a) Need.Act.c3_o3a
  · exact up (n := .o3b) Need.Act.c3_o3b
  · exact Need.Act.o3cd_needed _ (sub _) (no (n := .o3c) _ (by simp [partNames,Erase.basic])) (self _)
  · exact up (n := .m2un_or2) Need.Act.c3_m2un_or2
  · exact up (n := .m2un_ctr) Need.Act.c3_m2un_ctr
  · exact up (n := .m2side_or2) Tint.SideMark.c3_m2side_or2
  · exact up (n := .m2side_ctr) Tint.SideMark.c3_m2side_ctr
  · exact up (n := .m2and) Need.Act.c3_m2and
  · exact Tint.MarkMix.markmix_needed _ (sub _) (no (n := .m2wk) _ (by simp [partNames,Erase.basic])) (self _)
      (no (n := .m2mixR) _ (by simp [partNames,Erase.basic]))
  · exact up (n := .m2andL) Tint.AndMark.c3_m2andL
  · exact up (n := .m2andR) Tint.AndMark.c3_m2andR
  · exact Field.MarkWeak.mark_needed _ (sub _) (self _) (no (n := .m1R) _ (by simp [partNames,Erase.basic]))
      (no (n := .m1L) _ (by simp [partNames,Erase.basic]))
  · exact up (n := .flip) Need.Act.c3_flip
  · exact up (n := .absorb) Need.c3_absorb
  · exact Need.wand_needed _ (sub _) (no (n := .wandL) _ (by simp [partNames,Erase.basic])) (self _)
  · exact Need.Act.right_needed _ (sub _) (no (n := .m1R) _ (by simp [partNames,Erase.basic])) (self _)
  · exact Need.Act.left_needed _ (sub _) (no (n := .m1L) _ (by simp [partNames,Erase.basic])) (self _)

theorem part_length : part.length = 22 := rfl

/-- The schemes that are in every presenting part. -/
def neededNames : List Nm := [.wun_or2,.wun_ctr,.o4,.o3a,.o3b,.m2un_or2,.m2un_ctr,.m2side_or2,
  .m2side_ctr,.m2and,.m2andL,.m2andR,.flip,.absorb]

/-- **c3**: which of the 40 schemes are needed. -/
theorem c3 (n : Nm) (o : Erase.Real n) : Qc3 (sch n) ↔ n ∈ neededNames := by
  constructor
  · intro c
    by_contra k
    cases n with
    | exchange => exact o.1 rfl
    | swap => exact o.2.1 rfl
    | drop => exact o.2.2 rfl
    | o2a => exact Erase.c3_o2a c
    | o2b => exact Erase.c3_o2b c
    | ww => exact Erase.c3_ww c
    | wun_or0 => exact Erase.c3_wun_or0 c
    | wun_or1 => exact Erase.c3_wun_or1 c
    | wmixL => exact Erase.c3_wmixL c
    | wmixR => exact Erase.c3_wmixR c
    | wandL => exact Erase.c3_wandL c
    | wandR => exact Erase.c3_wandR c
    | o3c => exact Erase.c3_o3c c
    | o3d => exact Erase.c3_o3d c
    | m2un_or0 => exact Erase.c3_m2un_or0 c
    | m2un_or1 => exact Erase.c3_m2un_or1 c
    | m2side_or0 => exact Erase.c3_m2side_or0 c
    | m2side_or1 => exact Erase.c3_m2side_or1 c
    | m2wk => exact Erase.c3_m2wk c
    | m2mixL => exact Erase.c3_m2mixL c
    | m2mixR => exact Erase.c3_m2mixR c
    | m2comm => exact Erase.c3_m2comm c
    | m2idem => exact Erase.c3_m2idem c
    | m3 => exact NoM3.c3_m3 c
    | m1R => exact Erase.c3_m1R c
    | m1L => exact Erase.c3_m1L c
    | exch => exact Erase.c3_exch c
    | m6R => exact Erase.c3_m6R c
    | m6L => exact Erase.c3_m6L c
    | _ => exact k (by simp [neededNames])
  · intro m
    simp only [neededNames,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Need.OrWeak.c3_wun_or2,Field.Barrier.c3_wun_ctr,Need.c3_o4,Need.Act.c3_o3a,
      Need.Act.c3_o3b,Need.Act.c3_m2un_or2,Need.Act.c3_m2un_ctr,Tint.SideMark.c3_m2side_or2,
      Tint.SideMark.c3_m2side_ctr,Need.Act.c3_m2and,Tint.AndMark.c3_m2andL,Tint.AndMark.c3_m2andR,
      Need.Act.c3_flip,Need.c3_absorb]

end PWS.LKStar.G12
