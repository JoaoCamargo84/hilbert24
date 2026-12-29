import ProofsWithoutSyntax.LKStarG13UnitLeast

/-! # G13 A1: the tables with ⊤ and ⊥

What a presenting part must contain without constants, it must contain with them (`linear_meets`,
`mixless_meets`). So the needed schemes of L1 and L2 are needed in L3 and L4 (`linear_needed`,
`mixless_needed`), and one scheme with a truth axiom is needed (`linear_constant`,
`mixless_constant`). All schemes outside `trimT` and `tinyT` are redundant (`linear_out`,
`mixless_out`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Fam

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units PWS.LKStar.Units.Structural
open PWS.LKStar.Units.Structural.Weak.Marked hiding Frame Route Walk
open PWS.LKStar.Units.Structural.Syn hiding Frame
open PWS.LKStar.Units.Structural.Syn.Top
open PWS.LKStar.Units.Structural.G13.Away
open PWS.LKStar.Units.Structural.G13.Down
open PWS.LKStar.Syn.Need (Nm sch)
open PWS.LKStar.Syn (Needed Redundant)

lemma down_usch (n : Nm) : restrict (usch n) = some (sch n) := by
  cases n
  exacts [down_s_exchange,down_s_swap,down_s_drop,down_s_o2a,down_s_o2b,down_s_ww,down_s_wun_or0,
    down_s_wun_or1,down_s_wun_or2,down_s_wun_ctr,down_s_wmixL,down_s_wmixR,down_s_wandL,down_s_wandR,
    down_s_o4,down_s_o3a,down_s_o3b,down_s_o3c,down_s_o3d,down_s_m2un_or0,down_s_m2un_or1,
    down_s_m2un_or2,down_s_m2un_ctr,down_s_m2side_or0,down_s_m2side_or1,down_s_m2side_or2,
    down_s_m2side_ctr,down_s_m2wk,down_s_m2and,down_s_m2mixL,down_s_m2mixR,down_s_m2andL,
    down_s_m2andR,down_s_m2comm,down_s_m2idem,down_s_m3,down_s_m1R,down_s_m1L,down_s_flip,
    down_s_exch,down_s_absorb,down_s_m6R,down_s_m6L]

/-- A scheme of the 43 has a name without constants or is one of three. -/
lemma linear_named : ∀ S ∈ Top.linear, (∃ n, S = usch n) ∨
    restrict S = none ∧ S ∈ [s_exchT,s_exchTT,s_absorbT] := by
  simp only [Top.linear,List.forall_mem_cons]
  refine ⟨.inl ⟨.o2a,rfl⟩,.inl ⟨.o2b,rfl⟩,.inl ⟨.ww,rfl⟩,.inl ⟨.wun_or0,rfl⟩,.inl ⟨.wun_or1,rfl⟩,
    .inl ⟨.wun_or2,rfl⟩,.inl ⟨.wun_ctr,rfl⟩,.inl ⟨.wmixL,rfl⟩,.inl ⟨.wmixR,rfl⟩,.inl ⟨.wandL,rfl⟩,
    .inl ⟨.wandR,rfl⟩,.inl ⟨.o4,rfl⟩,.inl ⟨.o3a,rfl⟩,.inl ⟨.o3b,rfl⟩,.inl ⟨.o3c,rfl⟩,
    .inl ⟨.o3d,rfl⟩,.inl ⟨.m2un_or0,rfl⟩,.inl ⟨.m2un_or1,rfl⟩,.inl ⟨.m2un_or2,rfl⟩,
    .inl ⟨.m2un_ctr,rfl⟩,.inl ⟨.m2side_or0,rfl⟩,.inl ⟨.m2side_or1,rfl⟩,.inl ⟨.m2side_or2,rfl⟩,
    .inl ⟨.m2side_ctr,rfl⟩,.inl ⟨.m2wk,rfl⟩,.inl ⟨.m2and,rfl⟩,.inl ⟨.m2mixL,rfl⟩,
    .inl ⟨.m2mixR,rfl⟩,.inl ⟨.m2andL,rfl⟩,.inl ⟨.m2andR,rfl⟩,.inl ⟨.m2comm,rfl⟩,.inl ⟨.m2idem,rfl⟩,
    .inl ⟨.m3,rfl⟩,.inl ⟨.m1R,rfl⟩,.inl ⟨.m1L,rfl⟩,.inl ⟨.flip,rfl⟩,.inl ⟨.exch,rfl⟩,
    .inl ⟨.absorb,rfl⟩,.inl ⟨.m6R,rfl⟩,.inl ⟨.m6L,rfl⟩,.inr ⟨restrict_none rfl,by simp⟩,
    .inr ⟨restrict_none rfl,by simp⟩,.inr ⟨restrict_none rfl,by simp⟩,fun _ m => (nomatch m)⟩

/-- A scheme of the 47 has a name without constants or is one of four. -/
lemma mixless_named : ∀ S ∈ Top.mixless, (∃ n, S = usch n) ∨
    restrict S = none ∧ S ∈ [s_dropT,s_exchT,s_exchTT,s_absorbT] := by
  simp only [Top.mixless,List.forall_mem_cons]
  refine ⟨.inr ⟨restrict_none rfl,by simp⟩,.inl ⟨.exchange,rfl⟩,.inl ⟨.swap,rfl⟩,.inl ⟨.drop,rfl⟩,
    fun S m => (linear_named S m).imp_right fun h => ⟨h.1,List.mem_cons_of_mem _ h.2⟩⟩

lemma named_mem {𝓝 : List Schema} (h : ∀ S ∈ 𝓝, (∃ n, S = usch n) ∨ restrict S = none) {n : Nm}
    (m : sch n ∈ 𝓝.filterMap restrict) : usch n ∈ 𝓝 := by
  obtain ⟨S,m,e⟩ := List.mem_filterMap.mp m
  rcases h S m with ⟨k,rfl⟩ | h
  · rw [down_usch,Option.some_inj] at e
    exact G12.Erase.sch_injective e ▸ m
  · rw [h] at e; cases e

/-- A set of names that every presenting part meets without constants is met with constants, too. -/
theorem linear_meets {l : List Nm} (h : ∀ 𝓛 : List LKStar.Syn.Schema, 𝓛 ⊆ LKStar.Syn.linear →
    (∀ n ∈ l, sch n ∉ 𝓛) → ¬ LKStar.Syn.Presents 𝓛) {𝓝 : List Schema} (s : 𝓝 ⊆ Top.linear)
    (P : Presents 𝓝) : ∃ n ∈ l, usch n ∈ 𝓝 := by
  by_contra k
  push Not at k
  refine h _ (filter_sub s into_linear) (fun n m a => k n m (named_mem (fun S o =>
    (linear_named S (s o)).imp_right And.left) a)) (presents_down (fun S m => ?_) P)
  exact (Top.linear_linear S (s m)).1.2.2.1

theorem mixless_meets {l : List Nm} (h : ∀ 𝓛 : List LKStar.Syn.Schema, 𝓛 ⊆ LKStar.Syn.mixless →
    (∀ n ∈ l, sch n ∉ 𝓛) → ¬ LKStar.Syn.FreePresents 𝓛) {𝓝 : List Schema} (s : 𝓝 ⊆ Top.mixless)
    (P : FreePresents 𝓝) : ∃ n ∈ l, usch n ∈ 𝓝 := by
  by_contra k
  push Not at k
  refine h _ (filter_sub s into_mixless) (fun n m a => k n m (named_mem (fun S o =>
    (mixless_named S (s o)).imp_right And.left) a)) (free_down (fun S m => ?_) P)
  exact (Top.mixless_linear S (s m)).1.2.2.1

/-- **The 14 needed schemes of L1 are needed in L3.** -/
theorem linear_needed : ∀ n ∈ G12.neededNames, Needed Presents Top.linear (usch n) := by
  intro n m 𝓝 s out P
  have o : G12.Erase.Real n := by
    simp only [G12.neededNames,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> simp [G12.Erase.Real]
  obtain ⟨k,e,i⟩ := linear_meets (l := [n]) (fun 𝓛 sub k P =>
    (G12.c3 n o).mpr m (G12.Erase.redundant sub (k n (by simp)) P)) s P
  rw [List.mem_singleton.mp e] at i
  exact out i

/-- **The 17 needed schemes of L2 are needed in L4.** -/
theorem mixless_needed : ∀ n ∈ LKStar.Syn.seventeen, Needed FreePresents Top.mixless (usch n) := by
  intro n m 𝓝 s out P
  obtain ⟨k,e,i⟩ := mixless_meets (l := [n]) (fun 𝓛 sub k P =>
    LKStar.Syn.seventeen_needed n m 𝓛 sub (k n (by simp)) P) s P
  rw [List.mem_singleton.mp e] at i
  exact out i

/-- One scheme with a truth axiom is needed in L3. -/
theorem linear_constant {𝓝 : List Schema} (s : 𝓝 ⊆ Top.linear) (P : Presents 𝓝) :
    ∃ S ∈ [s_exchT,s_exchTT,s_absorbT], S ∈ 𝓝 := by
  obtain ⟨S,m,e⟩ := needs_constant (fun S m => Top.linear_linear S (s m)) (.inl P)
  rcases linear_named S (s m) with ⟨n,rfl⟩ | h
  · rw [down_usch] at e; cases e
  · exact ⟨S,h.2,m⟩

/-- One scheme with a truth axiom is needed in L4. -/
theorem mixless_constant {𝓝 : List Schema} (s : 𝓝 ⊆ Top.mixless) (P : FreePresents 𝓝) :
    ∃ S ∈ [s_dropT,s_exchT,s_exchTT,s_absorbT], S ∈ 𝓝 := by
  obtain ⟨S,m,e⟩ := needs_constant (fun S m => Top.mixless_linear S (s m)) (.inr P)
  rcases mixless_named S (s m) with ⟨n,rfl⟩ | h
  · rw [down_usch] at e; cases e
  · exact ⟨S,h.2,m⟩

/-- A scheme outside the least family of L3 is redundant. -/
theorem linear_out (wid : pol.wide = true) {S : Schema} (h : S ∉ trimT) :
    Redundant Presents Top.linear S := ⟨trimT,trimT_linear,h,trimT_presents wid⟩

/-- A scheme outside the least family of L4 is redundant. -/
theorem mixless_out (wid : pol.wide = true) {S : Schema} (h : S ∉ tinyT) :
    Redundant FreePresents Top.mixless S := ⟨tinyT,tinyT_mixless,h,tinyT_free_presents wid⟩

end PWS.LKStar.Units.Structural.G13.Fam
