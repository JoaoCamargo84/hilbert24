import ProofsWithoutSyntax.LKStarG12Stock

/-! # c3: 22 schemes present equality, and the redundant schemes

The core with M6, or with M1, presents equality (`presents_six`, `presents_one`). So the schemes
outside are redundant. Four more follow from their mirror images. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Erase

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Weak.Marked
open PWS.LKStar.Weak.Marked.Small (Two)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch)

variable {p q t u : MPT} {x y z a b : Addr} {A B D : Formula} {r : URule} {n : ℕ}

section
variable [Fam]

/-! ## The other copy -/

/-- `o2a` is `o2b` after an exchange of the copies. -/
lemma other_copy {𝓜 : List Schema} (s : 𝓜 ⊆ linear) (m : sch .o2b ∈ 𝓜)
    (h : MGood (.un .ctr x (.wk (2::x) A p))) :
    Walk 𝓜 (.un .ctr x (.wk (2::x) A p)) (p.readdress (dropCopy x 3)) := by
  have two : commMap x (2::x) = 3::x := by
    rw [← commMap_symm_three x,Equiv.apply_symm_apply]
  have three : commMap x (3::x) = 2::x := by
    rw [← commMap_symm_two x,Equiv.apply_symm_apply]
  have hσ : ∀ y, p.Principals y → ∀ d, commMap x (d::y) = d :: commMap x y := by
    intro y hy d
    have hy' := h.not_principal_above (d := 2) (by simp [URule.digits])
      (show (MPT.wk (2::x) A p).Principals y from by simp [MPT.Principals,hy])
    refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
      (fun h => hy' (h ▸ List.suffix_cons d y))
    intro h0
    rw [List.reverse_eq_nil_iff] at h0
    subst h0
    exact hy' (by simp [hw])
  have e := Walk.perm (𝓜 := 𝓜) (.ctrComm h)
  have g := (e.old s).good h
  simp only [MPT.readdress,two] at e g
  have s₁ := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) h).1
  have s' := (only_copy (c:=2) (.inr ⟨rfl,rfl⟩) g).1
  refine e.trans ?_
  have k := Walk.rule m s .o2b g
  rw [readdress_twice] at k
  have pri (y) (o : p.Principals y) :
      (p.readdress (commMap x)).Principals (commMap x y) := by
    clear h e g s₁ s' k hσ
    induction p <;> simp only [MPT.readdress,MPT.Principals,Equiv.apply_eq_iff_eq] at * <;> tauto
  rw [readdress_congr h.un.wk.1 (σ := dropCopy x 2 ∘ commMap x) (τ := dropCopy x 3) ?_
    (drop_children h.un.wk s₁) ?_] at k
  · exact k
  · intro y o j
    simp only [Function.comp_apply,hσ y o j]
    exact drop_children g.un.wk s' _ (pri y o) j
  · intro z m
    change dropCopy x 2 (commMap x z) = dropCopy x 3 z
    by_cases f : x <:+ z
    · rw [s₁.only z m f,three]
      exact (drop_append x 2 []).trans (drop_append x 3 []).symm
    · rw [show commMap x z = z from by
        rw [Equiv.apply_eq_iff_eq_symm_apply,commMap_symm_of_not f],drop_out f,drop_out f]

/-- `o2b` is `o2a` after an exchange of the copies. -/
lemma other_copy' {𝓜 : List Schema} (s : 𝓜 ⊆ linear) (m : sch .o2a ∈ 𝓜)
    (h : MGood (.un .ctr x (.wk (3::x) A p))) :
    Walk 𝓜 (.un .ctr x (.wk (3::x) A p)) (p.readdress (dropCopy x 2)) := by
  have two : commMap x (2::x) = 3::x := by
    rw [← commMap_symm_three x,Equiv.apply_symm_apply]
  have three : commMap x (3::x) = 2::x := by
    rw [← commMap_symm_two x,Equiv.apply_symm_apply]
  have hσ : ∀ y, p.Principals y → ∀ d, commMap x (d::y) = d :: commMap x y := by
    intro y hy d
    have hy' := h.not_principal_above (d := 3) (by simp [URule.digits])
      (show (MPT.wk (3::x) A p).Principals y from by simp [MPT.Principals,hy])
    refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
      (fun h => hy' (h ▸ List.suffix_cons d y))
    intro h0
    rw [List.reverse_eq_nil_iff] at h0
    subst h0
    exact hy' (by simp [hw])
  have e := Walk.perm (𝓜 := 𝓜) (.ctrComm h)
  have g := (e.old s).good h
  simp only [MPT.readdress,three] at e g
  have s₁ := (only_copy (c:=2) (.inr ⟨rfl,rfl⟩) h).1
  have s' := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) g).1
  refine e.trans ?_
  have k := Walk.rule m s .o2a g
  rw [readdress_twice] at k
  have pri (y) (o : p.Principals y) :
      (p.readdress (commMap x)).Principals (commMap x y) := by
    clear h e g s₁ s' k hσ
    induction p <;> simp only [MPT.readdress,MPT.Principals,Equiv.apply_eq_iff_eq] at * <;> tauto
  rw [readdress_congr h.un.wk.1 (σ := dropCopy x 3 ∘ commMap x) (τ := dropCopy x 2) ?_
    (drop_children h.un.wk s₁) ?_] at k
  · exact k
  · intro y o j
    simp only [Function.comp_apply,hσ y o j]
    exact drop_children g.un.wk s' _ (pri y o) j
  · intro z m
    change dropCopy x 3 (commMap x z) = dropCopy x 2 z
    by_cases f : x <:+ z
    · rw [s₁.only z m f,two]
      exact (drop_append x 3 []).trans (drop_append x 2 []).symm
    · rw [show commMap x z = z from by
        rw [Equiv.apply_eq_iff_eq_symm_apply,commMap_symm_of_not f],drop_out f,drop_out f]

/-! ## The core presents equality -/

/-- Every scheme but M1 and M6 is a walk of the core. -/
theorem derive {n : Nm} (o : Real n) (n₁ : n ≠ .m1R) (n₂ : n ≠ .m1L) (n₃ : n ≠ .m6R) (n₄ : n ≠ .m6L)
    (m : R n p q) (h : MGood p) (f : p.StarFree) : W p q := by
  cases m with
  | exchange => exact (o.1 rfl).elim
  | swap => exact (o.2.1 rfl).elim
  | drop => exact (o.2.2 rfl).elim
  | o2a => exact other_copy core_sub (List.mem_map_of_mem (List.mem_append_left _ (by simp [basic]))) h
  | o2b => exact (keep .o2b) h
  | ww => exact ww h f
  | wun_or0 b => exact wun' f (.wun b) h
  | wun_or1 b => exact wun' f (.wun b) h
  | wun_or2 b => exact (keep (.wun_or2 b)) h
  | wun_ctr b => exact (keep (.wun_ctr b)) h
  | wmixL => exact (keep .wmixL) h
  | wmixR => exact wk_beside h
  | wandL b => exact wandL b f.1 f.2 h
  | wandR b => exact wandR b f.1 f.2 h
  | o4 => exact (keep .o4) h
  | o3a => exact (keep .o3a) h
  | o3b => exact (keep .o3b) h
  | o3c => exact o3c f h
  | o3d => exact (keep .o3d) h
  | m2un_or0 => exact m2un0 f h
  | m2un_or1 => exact m2un1 f h
  | m2un_or2 => exact (keep .m2un_or2) h
  | m2un_ctr => exact (keep .m2un_ctr) h
  | m2side_or0 n => exact m2side0 f n h
  | m2side_or1 n => exact m2side1 f n h
  | m2side_or2 n => exact (keep (.m2side_or2 n)) h
  | m2side_ctr n => exact (keep (.m2side_ctr n)) h
  | m2wk n => exact m2wk n h f
  | m2and => exact (keep .m2and) h
  | m2mixL a => exact (keep (.m2mixL a)) h
  | m2mixR a => exact markR a h
  | m2andL a n => exact (keep (.m2andL a n)) h
  | m2andR a n => exact (keep (.m2andR a n)) h
  | m2comm => exact m2comm h f
  | m2idem => exact m2idem h f
  | m3 => exact (keep .m3) h
  | m1R => exact (n₁ rfl).elim
  | m1L => exact (n₂ rfl).elim
  | flip => exact (keep .flip) h
  | @exch a b x y m n =>
    have g : MGood (.mix (dax a b m) (dax x y n)) := by
      have ab : a ≠ b := by
        rintro rfl; exact absurd h.1.2 (by simp [MPT.concl,addRoot])
      exact good_unstack (e := dax a b m) (l := [(a,.lit m false),(b,.lit m true)])
        ⟨by simp [ab],fun z B => by
          simp only [MPT.concl,dax,axOp,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
          by_cases e₁ : z = a
          · subst e₁; simp [ab,eq_comm]
          by_cases e₂ : z = b
          · subst e₂; simp [ab.symm,eq_comm]
          simp [e₁,e₂]⟩ ⟨ab,by simp [MPT.concl,axOp]⟩ h
    have c := comm g
    exact (absorb g).symm.trans (c.trans (absorb (Route.good c g)))
  | absorb => exact (keep .absorb) h
  | m6R => exact (n₃ rfl).elim
  | m6L => exact (n₄ rfl).elim

end

lemma kept_mem [F : Fam] {n : Nm} (k : n ∈ F.more) : sch n ∈ core :=
  List.mem_map_of_mem (List.mem_append_right _ k)

/-- The core with M6 presents equality. -/
theorem presents_six (F : Fam) (kR : .m6R ∈ F.more) (kL : .m6L ∈ F.more) : Presents core := by
  refine presents_of core_sub fun n o p q m h f _ => ?_
  have r6 {p q : MPT} (m : R .m6R p q) (h : MGood p) : W p q := Walk.rule (kept_mem kR) core_sub m h
  have l6 {p q : MPT} (m : R .m6L p q) (h : MGood p) : W p q := Walk.rule (kept_mem kL) core_sub m h
  by_cases n₁ : n = .m1R
  · subst n₁
    cases m
    have g := Small.law_m3_back h
    exact (((keep .m3) g.and.1).symm.andL.trans (r6 .m6R g)).trans ((keep .m3) g.and.1).andL
  by_cases n₂ : n = .m1L
  · subst n₂
    cases m
    have g := Small.law_m3_back' h
    exact (((keep .m3) g.and.2).symm.andR.trans (l6 .m6L g)).trans ((keep .m3) g.and.2).andR
  by_cases n₃ : n = .m6R
  · subst n₃; exact r6 m h
  by_cases n₄ : n = .m6L
  · subst n₄; exact l6 m h
  exact derive o n₁ n₂ n₃ n₄ m h f

/-- The core with M1 presents equality. -/
theorem presents_one (F : Fam) (kR : .m1R ∈ F.more) (kL : .m1L ∈ F.more) : Presents core := by
  refine presents_of core_sub fun n o p q m h f _ => ?_
  by_cases n₁ : n = .m1R
  · subst n₁; exact Walk.rule (kept_mem kR) core_sub m h
  by_cases n₂ : n = .m1L
  · subst n₂; exact Walk.rule (kept_mem kL) core_sub m h
  by_cases n₃ : n = .m6R
  · subst n₃; cases m; exact m6R kR f.1 f.2 h
  by_cases n₄ : n = .m6L
  · subst n₄; cases m; exact m6L kL f.1 f.2 h
  exact derive o n₁ n₂ n₃ n₄ m h f

def six : Fam := ⟨[.wandR,.m6R,.m6L],by simp [Real],.inl (by simp)⟩
def sixL : Fam := ⟨[.wandL,.m6R,.m6L],by simp [Real],.inr (by simp)⟩
def one : Fam := ⟨[.wandR,.m1R,.m1L],by simp [Real],.inl (by simp)⟩

lemma six_more : @Fam.more six = [.wandR,.m6R,.m6L] := rfl
lemma sixL_more : @Fam.more sixL = [.wandL,.m6R,.m6L] := rfl
lemma one_more : @Fam.more one = [.wandR,.m1R,.m1L] := rfl

theorem six_presents : Presents (@core six) := presents_six six (by simp [six_more]) (by simp [six_more])

/-- The verdict for a scheme outside a presenting core. -/
lemma not_c3 {F : Fam} (h : Presents (@core F)) {n : Nm} (k : n ∉ basic ++ F.more) :
    ¬ Qc3 (sch n) := by
  intro c
  refine c (redundant (@core_sub F) ?_ h)
  intro m
  obtain ⟨n',k',e⟩ := List.mem_map.mp m
  exact k (sch_injective e ▸ k')

theorem c3_o2a : ¬ Qc3 s_o2a := not_c3 six_presents (n := .o2a) (by simp [six_more,basic])
theorem c3_ww : ¬ Qc3 s_ww := not_c3 six_presents (n := .ww) (by simp [six_more,basic])
theorem c3_wun_or0 : ¬ Qc3 s_wun_or0 := not_c3 six_presents (n := .wun_or0) (by simp [six_more,basic])
theorem c3_wun_or1 : ¬ Qc3 s_wun_or1 := not_c3 six_presents (n := .wun_or1) (by simp [six_more,basic])
theorem c3_wmixR : ¬ Qc3 s_wmixR := not_c3 six_presents (n := .wmixR) (by simp [six_more,basic])
theorem c3_wandL : ¬ Qc3 s_wandL := not_c3 six_presents (n := .wandL) (by simp [six_more,basic])
theorem c3_o3c : ¬ Qc3 s_o3c := not_c3 six_presents (n := .o3c) (by simp [six_more,basic])
theorem c3_m2un_or0 : ¬ Qc3 s_m2un_or0 := not_c3 six_presents (n := .m2un_or0) (by simp [six_more,basic])
theorem c3_m2un_or1 : ¬ Qc3 s_m2un_or1 := not_c3 six_presents (n := .m2un_or1) (by simp [six_more,basic])
theorem c3_m2side_or0 : ¬ Qc3 s_m2side_or0 := not_c3 six_presents (n := .m2side_or0) (by simp [six_more,basic])
theorem c3_m2side_or1 : ¬ Qc3 s_m2side_or1 := not_c3 six_presents (n := .m2side_or1) (by simp [six_more,basic])
theorem c3_m2wk : ¬ Qc3 s_m2wk := not_c3 six_presents (n := .m2wk) (by simp [six_more,basic])
theorem c3_m2mixR : ¬ Qc3 s_m2mixR := not_c3 six_presents (n := .m2mixR) (by simp [six_more,basic])
theorem c3_m2comm : ¬ Qc3 s_m2comm := not_c3 six_presents (n := .m2comm) (by simp [six_more,basic])
theorem c3_m2idem : ¬ Qc3 s_m2idem := not_c3 six_presents (n := .m2idem) (by simp [six_more,basic])
theorem c3_m1R : ¬ Qc3 s_m1R := not_c3 six_presents (n := .m1R) (by simp [six_more,basic])
theorem c3_m1L : ¬ Qc3 s_m1L := not_c3 six_presents (n := .m1L) (by simp [six_more,basic])
theorem c3_exch : ¬ Qc3 s_exch := not_c3 six_presents (n := .exch) (by simp [six_more,basic])

theorem c3_wandR : ¬ Qc3 s_wandR :=
  not_c3 (presents_six sixL (by simp [sixL_more]) (by simp [sixL_more])) (n := .wandR)
    (by simp [sixL_more,basic])
theorem c3_m6R : ¬ Qc3 s_m6R :=
  not_c3 (presents_one one (by simp [one_more]) (by simp [one_more])) (n := .m6R)
    (by simp [one_more,basic])
theorem c3_m6L : ¬ Qc3 s_m6L :=
  not_c3 (presents_one one (by simp [one_more]) (by simp [one_more])) (n := .m6L)
    (by simp [one_more,basic])

/-! ## Schemes that follow from their mirror image -/

/-- It suffices to derive the instances of the scheme itself. -/
lemma not_c3_of {n : Nm} (o : Real n) (h : ∀ p q, R n p q → MGood p → p.StarFree →
    Walk (linear.erase (sch n)) p q) : ¬ Qc3 (sch n) := by
  intro c
  refine c (presents_of List.erase_subset fun m k p q r g f _ => ?_)
  by_cases e : m = n
  · subst e; exact h p q r g f
  · exact Walk.rule ((List.mem_erase_of_ne fun e' => e (sch_injective e')).mpr (real_mem k))
      List.erase_subset r g

lemma rest {m n : Nm} (o : Real m) (e : m ≠ n) (r : R m p q) (h : MGood p) :
    Walk (linear.erase (sch n)) p q :=
  Walk.rule ((List.mem_erase_of_ne fun e' => e (sch_injective e')).mpr (real_mem o))
    List.erase_subset r h

theorem c3_o2b : ¬ Qc3 s_o2b := by
  refine not_c3_of (n := .o2b) (by simp [Real]) ?_
  rintro _ _ ⟨⟩ h f
  letI := six
  exact other_copy' List.erase_subset ((List.mem_erase_of_ne fun e => by
    have := sch_injective (m := .o2a) (n := .o2b) e; cases this).mpr (real_mem (by simp [Real]))) h

theorem c3_wmixL : ¬ Qc3 s_wmixL := by
  refine not_c3_of (n := .wmixL) (by simp [Real]) ?_
  rintro _ _ ⟨⟩ h f
  have a := Walk.perm (𝓜 := linear.erase (sch .wmixL)) (.mixComm h)
  have g := (a.old List.erase_subset).good h
  have b := rest (n := .wmixL) (m := .wmixR) (by simp [Real]) (by simp) .wmixR g
  have g' := (b.old List.erase_subset).good g
  exact a.trans (b.trans (Walk.perm (.mixComm g'.wk)).wk)

theorem c3_m2mixL : ¬ Qc3 s_m2mixL := by
  refine not_c3_of (n := .m2mixL) (by simp [Real]) ?_
  rintro _ _ ⟨⟩ h f
  rename_i y p q k
  have a := (Walk.perm (𝓜 := linear.erase (sch .m2mixL)) (.mixComm h.mark)).mark (x := y)
  have g := (a.old List.erase_subset).good h
  have b := rest (n := .m2mixL) (m := .m2mixR) (by simp [Real]) (by simp) (.m2mixR k) g
  have g' := (b.old List.erase_subset).good g
  exact a.trans (b.trans (Walk.perm (.mixComm g')))

theorem c3_o3d : ¬ Qc3 s_o3d := by
  refine not_c3_of (n := .o3d) (by simp [Real]) ?_
  rintro _ _ ⟨⟩ h f
  rename_i x A B p
  letI := six
  have g := Route.good (fillL h) h
  have a := rest (n := .o3d) (m := .o3a) (by simp [Real]) (by simp) .o3a g
  have b := (rest (n := .o3d) (m := .ww) (by simp [Real]) (by simp) .ww g.un).un (r := .or₂) (x := x)
  have g' := (b.old List.erase_subset).good g
  have c := rest (n := .o3d) (m := .o3b) (by simp [Real]) (by simp) .o3b g'
  have g₂ := (c.old List.erase_subset).good g'
  have d := rest (n := .o3d) (m := .o3c) (by simp [Real]) (by simp) .o3c g₂
  exact a.symm.trans (b.trans (c.trans d))

end PWS.LKStar.G12.Erase
