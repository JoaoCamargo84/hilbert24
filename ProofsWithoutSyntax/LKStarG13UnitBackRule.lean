import ProofsWithoutSyntax.LKStarG13UnitBackStep

/-! # G13 A1, L3 and L4: the 25 schemes on the way back

`rule_back`: an application of one of the 25 schemes becomes an application of the scheme with the
same name, or an equality when the extra literal is involved. `s_absorb` and `s_drop` on the
extra literal become the absorption of a truth axiom with one or more marks. `edge_back` is the same
for one step of a family in a context, and `path_back` for a path. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Away

open PWS.LKStar.Units PWS.LKStar.Units.Structural PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Incomp commMap assocMap Indep)
open PWS.LKStar.Units.Structural.Weak.Marked
open PWS.LKStar.Units.Structural.G13.Fam (W Rt U usch)
open PWS.LKStar.Units.Structural.Syn (Schema)
open PWS.LKStar.Syn.Need (Nm R sch)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

variable {x y z u a b : Addr} {p q t : LP} {S S' : Addr → ℕ} {𝓜 : List Schema} {n : Nm}

/-! ## A mark that only one premise sees -/

lemma bump_out (h : ¬ x <:+ z) : bump S x z = S z := by simp [bump,h]
lemma bump_in (h : x <:+ z) : bump S x z = S z + 1 := by simp [bump,h]

lemma other_mix (g : LG (.mix p q)) (a : p.concl y ≠ none) (o : q.Occurs z) : ¬ y <:+ z := by
  intro s
  obtain ⟨r,hr,k⟩ := LKStar.Weak.Marked.MPT.exists_root g.1.2.1 o
  have hy : (LKStar.Weak.Marked.MPT.mix p q).concl y ≠ none := by
    simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.mixOp,Option.or_eq_none_iff,a]
  have hr' : (LKStar.Weak.Marked.MPT.mix p q).concl r ≠ none := by
    simp [LKStar.Weak.Marked.MPT.concl,LKStar.Perm.mixOp,Option.or_eq_none_iff,hr]
  have e : y = r := (List.suffix_or_suffix_of_suffix s k).elim (g.2 y r hy hr')
    fun m => (g.2 r y hr' hy m).symm
  subst e
  exact (g.1.2.2 y).elim a hr

lemma other_andL (g : LG (.and x p q)) (a : p.concl y ≠ none) (n : y ≠ 0::x) (o : q.Occurs z) :
    ¬ y <:+ z := by
  intro s
  obtain ⟨⟨-,wq,p₀,q₁,px,qx,d⟩,i⟩ := id g
  obtain ⟨r,hr,k⟩ := LKStar.Weak.Marked.MPT.exists_root wq o
  have yx : y ≠ x := by rintro rfl; exact a px
  have y₁ : y ≠ 1::x := by rintro rfl; exact (d _).elim a q₁
  have hy : (LKStar.Weak.Marked.MPT.and x p q).concl y ≠ none := by
    rw [LKStar.Weak.Marked.and_concl_of_ne yx n y₁]; simp [Option.or_eq_none_iff,a]
  have ind := LKStar.Weak.Marked.roots_indep i g.and_self hy yx.symm
  by_cases r₁ : r = 1::x
  · subst r₁
    have ind' := LKStar.Weak.Marked.deeper ind (List.suffix_cons 1 x)
    exact (List.suffix_or_suffix_of_suffix s k).elim ind'.2 ind'.1
  have rx : r ≠ x := by rintro rfl; exact hr qx
  have r₀ : r ≠ 0::x := by rintro rfl; exact (d _).elim p₀ hr
  have hr' : (LKStar.Weak.Marked.MPT.and x p q).concl r ≠ none := by
    rw [LKStar.Weak.Marked.and_concl_of_ne rx r₀ r₁]; simp [Option.or_eq_none_iff,hr]
  have e : y = r := (List.suffix_or_suffix_of_suffix s k).elim (i y r hy hr')
    fun m => (i r y hr' hy m).symm
  subst e
  exact (d y).elim a hr

lemma other_andR (g : LG (.and x p q)) (a : q.concl y ≠ none) (n : y ≠ 1::x) (o : p.Occurs z) :
    ¬ y <:+ z := by
  intro s
  obtain ⟨⟨wp,-,p₀,q₁,px,qx,d⟩,i⟩ := id g
  obtain ⟨r,hr,k⟩ := LKStar.Weak.Marked.MPT.exists_root wp o
  have yx : y ≠ x := by rintro rfl; exact a qx
  have y₀ : y ≠ 0::x := by rintro rfl; exact (d _).elim p₀ a
  have hy : (LKStar.Weak.Marked.MPT.and x p q).concl y ≠ none := by
    rw [LKStar.Weak.Marked.and_concl_of_ne yx y₀ n]; simp [Option.or_eq_none_iff,a]
  have ind := LKStar.Weak.Marked.roots_indep i g.and_self hy yx.symm
  by_cases r₀ : r = 0::x
  · subst r₀
    have ind' := LKStar.Weak.Marked.deeper ind (List.suffix_cons 0 x)
    exact (List.suffix_or_suffix_of_suffix s k).elim ind'.2 ind'.1
  have rx : r ≠ x := by rintro rfl; exact hr px
  have r₁ : r ≠ 1::x := by rintro rfl; exact (d _).elim hr q₁
  have hr' : (LKStar.Weak.Marked.MPT.and x p q).concl r ≠ none := by
    rw [LKStar.Weak.Marked.and_concl_of_ne rx r₀ r₁]; simp [Option.or_eq_none_iff,hr]
  have e : y = r := (List.suffix_or_suffix_of_suffix s k).elim (i y r hy hr')
    fun m => (i r y hr' hy m).symm
  subst e
  exact (d y).elim hr a

lemma ne_cons_drop (ly : Low y) (lx : Low x) {d : ℕ} (n : y ≠ d::x) :
    y.dropLast ≠ d :: x.dropLast := by
  rw [← low_drop_cons lx]; exact drop_ne ly (lx.cons d) n

/-! ## The schemes -/

/-- The names of the schemes of the two families without units. -/
def used : List Nm := [.drop,.o2b,.ww,.wun_or2,.wun_ctr,.wmixL,.wandL,.wandR,.o4,.o3a,.o3b,.o3d,
  .m2un_or2,.m2un_ctr,.m2side_or2,.m2side_ctr,.m2wk,.m2and,.m2mixL,.m2andL,.m2andR,.m1R,.m1L,.flip,
  .absorb]

/-- **An application of a scheme on the way back.** -/
theorem rule_back (wid : pol.wide = true) {L : List Nm} (few : L ⊆ used)
    (fam : ∀ n ∈ L, usch n ∈ 𝓜)
    (ab : .absorb ∈ L → ∀ a k p, Rt 𝓜 (.mix (dots a (k+1)) p) (.wk a .top p))
    (dr : .drop ∈ L → ∀ x A B a k p, Rt 𝓜 (K x A B (dots a (k+1)) p)
      (.wk x (.conj A B) (.wk a .top p)))
    (k : n ∈ L) (m : R n p q) (g : LG p) (h : Fit p.concl) (f : Flat p.concl S) :
    W 𝓜 (back S p) (back S q) := by
  have g₀ : MGood (back S p) := back_good wid g h
  have orL {x : Addr} {t : LP} (w : (LKStar.Weak.Marked.MPT.un .or₂ x t).WF)
      (h : Fit (LKStar.Weak.Marked.MPT.un .or₂ x t).concl) : Low x :=
    ((h.un w).2.resolve_right fun k => nomatch k.2).1
  have orL₁ {x : Addr} {t : LP} {A : LKStar.Formula}
      (w : (LKStar.Weak.Marked.MPT.un (.or₁ A) x t).WF)
      (h : Fit (LKStar.Weak.Marked.MPT.un (.or₁ A) x t).concl) : Low x :=
    ((h.un w).2.resolve_right fun k => nomatch k.2).1
  have ctrS {x : Addr} {t : LP} (w : (LKStar.Weak.Marked.MPT.un .ctr x t).WF)
      (h : Fit (LKStar.Weak.Marked.MPT.un .ctr x t).concl) (n : ¬ Low x) : Side x :=
    ((h.un w).2.resolve_left fun k => n k.1).1
  cases m with
  | @drop x a b A B n p =>
    obtain ⟨lx,hl,hr⟩ := h.and g.1
    obtain ⟨la,⟨rfl,sb⟩ | ⟨m,rfl,lb⟩⟩ := Fit.ax g.and.1.wk.1.1 (hl.wk g.and.1.1).1
    · have nb := sb.not_low
      simp only [LKStar.Weak.Marked.K,LKStar.Weak.Marked.dax,back,lx,lx.cons 0,lx.cons 1,la,nb,
        low_drop_cons lx,ite_true,ite_false,tb] at g₀ ⊢
      exact dr k _ _ _ _ _ _ g₀
    · simp only [LKStar.Weak.Marked.K,LKStar.Weak.Marked.dax,back,lx,lx.cons 0,lx.cons 1,la,lb,
        low_drop_cons lx,ite_true,tb] at g₀ ⊢
      exact W.rule (fam _ k) .drop g₀
  | @absorb a b n p =>
    obtain ⟨hl,hr⟩ := h.mix g.1
    obtain ⟨la,⟨rfl,sb⟩ | ⟨m,rfl,lb⟩⟩ := Fit.ax g.mix.1.1.1 hl
    · have nb := sb.not_low
      simp only [LKStar.Weak.Marked.dax,back,la,nb,ite_true,ite_false,tb] at g₀ ⊢
      exact ab k _ _ _ g₀
    · simp only [LKStar.Weak.Marked.dax,back,la,lb,ite_true,tb] at g₀ ⊢
      exact W.rule (fam _ k) .absorb g₀
  | @o2b x A p =>
    have hp := ((h.un g.1).1.wk g.un.1).1
    by_cases lx : Low x
    · obtain ⟨y,rfl⟩ := low_iff.mp lx
      have e := back_low (S := S) (σ := LKStar.Weak.Marked.dropCopy (y ++ [0]) 2)
        (σ' := dropCopy y 2) g.1.1.1 hp (fun z => drop_low 2 z) fun z n => drop_off 2 lx n
      simp only [back,lx,lx.cons 3,low_drop_cons lx,List.dropLast_concat,ite_true] at g₀ ⊢
      rw [e]
      exact W.rule (fam _ k) .o2b g₀
    · have sx := ctrS g.1 h lx
      have l₃ := (sx.cons 3).not_low
      rw [back_un' lx,back_wk' l₃,back_drop sx g hp f]
      exact .refl _
  | @ww x y A B p =>
    by_cases lx : Low x <;> by_cases ly : Low y <;>
      simp only [back,lx,ly,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) .ww g₀
    all_goals exact .refl _
  | @wun_or2 x y A p b =>
    have lx := orL g.1 h
    by_cases ly : Low y <;> simp only [back,lx,ly,ite_true,ite_false] at g₀ ⊢
    · refine W.rule (fam _ k) (.wun_or2 fun e => ?_) g₀
      rcases List.mem_cons.mp e with e | e
      · exact ne_cons_drop ly lx (fun e => b (e ▸ List.mem_cons_self)) e
      · exact ne_cons_drop ly lx (fun e => b (e ▸ List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
          (List.mem_singleton.mp e)
    · exact .refl _
  | @wun_ctr x y A p b =>
    by_cases lx : Low x <;> by_cases ly : Low y <;>
      simp only [back,lx,ly,ite_true,ite_false] at g₀ ⊢
    · refine W.rule (fam _ k) (.wun_ctr fun e => ?_) g₀
      rcases List.mem_cons.mp e with e | e
      · exact ne_cons_drop ly lx (fun e => b (e ▸ List.mem_cons_self)) e
      · exact ne_cons_drop ly lx (fun e => b (e ▸ List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
          (List.mem_singleton.mp e)
    all_goals exact .refl _
  | @wmixL x A p q =>
    by_cases lx : Low x <;> simp only [back,lx,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) .wmixL g₀
    · exact .refl _
  | @wandL x y A p q b =>
    have lx := (h.and g.1).1
    by_cases ly : Low y <;> simp only [back,ly,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) (.wandL (ne_cons_drop ly lx b)) g₀
    · exact .refl _
  | @wandR x y A p q b =>
    have lx := (h.and g.1).1
    by_cases ly : Low y <;> simp only [back,ly,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) (.wandR (ne_cons_drop ly lx b)) g₀
    · exact .refl _
  | @o4 x A B p q =>
    have lx := (h.and g.1).1
    simp only [LKStar.Weak.Marked.K,back,lx,lx.cons 0,lx.cons 1,low_drop_cons lx,ite_true,tb] at g₀ ⊢
    exact W.rule (fam _ k) .o4 g₀
  | @o3a x A p =>
    have lx := orL g.1 h
    simp only [back,lx,lx.cons 0,low_drop_cons lx,ite_true] at g₀ ⊢
    exact W.rule (fam _ k) .o3a g₀
  | @o3b x B p =>
    have lx := orL g.1 h
    simp only [back,lx,lx.cons 1,low_drop_cons lx,ite_true] at g₀ ⊢
    exact W.rule (fam _ k) .o3b g₀
  | @o3d x A B p =>
    have lx := orL₁ g.1 h
    simp only [back,lx,lx.cons 1,low_drop_cons lx,ite_true,tb] at g₀ ⊢
    exact W.rule (fam _ k) .o3d g₀
  | @m2un_or2 x p =>
    have lx := orL g.mark.1 h
    simp only [back,lx,lx.cons 0,lx.cons 1,low_drop_cons lx,ite_true] at g₀ ⊢
    exact W.rule (fam _ k) .m2un_or2 g₀
  | @m2un_ctr x p =>
    by_cases lx : Low x
    · simp only [back,lx,lx.cons 2,lx.cons 3,low_drop_cons lx,ite_true] at g₀ ⊢
      exact W.rule (fam _ k) .m2un_ctr g₀
    · have sx := ctrS g.mark.1 h lx
      have l₂ := (sx.cons 2).not_low
      have l₃ := (sx.cons 3).not_low
      simp only [back,lx,l₂,l₃,ite_false]
      refine .of_eq (back_congr p _ _ fun z o => ?_)
      have a := cons_apart (show 2 ≠ 3 by decide) x
      rcases occ_cone g.mark o with i | ⟨d,hd,w,rfl⟩
      · have i₂ := fun s => i.1 ((List.suffix_cons 2 x).trans s)
        have i₃ := fun s => i.1 ((List.suffix_cons 3 x).trans s)
        rw [bump_out i.1,bump_out i₃,bump_out i₂]
      · have up : x <:+ w ++ d :: x := (List.suffix_cons d x).trans (List.suffix_append w _)
        obtain rfl | rfl : d = 2 ∨ d = 3 := by simpa [LKStar.Perm.URule.digits] using hd
        · have n₃ : ¬ 3::x <:+ w ++ 2::x := fun s =>
            a (List.suffix_or_suffix_of_suffix (List.suffix_append w _) s)
          rw [bump_in up,bump_out n₃,bump_in (List.suffix_append w _)]
        · have n₂ : ¬ 2::x <:+ w ++ 3::x := fun s =>
            a (List.suffix_or_suffix_of_suffix s (List.suffix_append w _))
          rw [bump_in up,bump_in (List.suffix_append w _),bump_out n₂]
  | @m2side_or2 x y p n =>
    have lx := orL g.mark.1 h
    by_cases ly : Low y <;> simp only [back,lx,ly,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) (.m2side_or2 (drop_ne ly lx n)) g₀
    · exact .refl _
  | @m2side_ctr x y p n =>
    by_cases lx : Low x <;> by_cases ly : Low y <;>
      simp only [back,lx,ly,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) (.m2side_ctr (drop_ne ly lx n)) g₀
    all_goals exact .refl _
  | @m2wk x y A p n =>
    by_cases lx : Low x <;> by_cases ly : Low y <;>
      simp only [back,lx,ly,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) (.m2wk (drop_ne ly lx n)) g₀
    all_goals exact .refl _
  | @m2and x p q =>
    have lx := (Fit.and g.mark.1 h).1
    simp only [back,lx,lx.cons 0,lx.cons 1,low_drop_cons lx,ite_true] at g₀ ⊢
    exact W.rule (fam _ k) .m2and g₀
  | @m2mixL y p q a =>
    by_cases ly : Low y <;> simp only [back,ly,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) (.m2mixL (live_back wid g.mark.mix.1.1 (Fit.mix g.mark.1 h).1 ly a)) g₀
    · exact .of_eq (congrArg _ (back_congr q _ _ fun z o => bump_out (other_mix g.mark a o)))
  | @m2andL x y p q a n =>
    have lx := (Fit.and g.mark.1 h).1
    by_cases ly : Low y <;> simp only [back,ly,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) (.m2andL (live_back wid g.mark.and.1.1 (Fit.and g.mark.1 h).2.1 ly a)
        (ne_cons_drop ly lx n)) g₀
    · exact .of_eq (congrArg _ (back_congr q _ _ fun z o => bump_out (other_andL g.mark a n o)))
  | @m2andR x y p q a n =>
    have lx := (Fit.and g.mark.1 h).1
    by_cases ly : Low y <;> simp only [back,ly,ite_true,ite_false] at g₀ ⊢
    · exact W.rule (fam _ k) (.m2andR (live_back wid g.mark.and.2.1 (Fit.and g.mark.1 h).2.2 ly a)
        (ne_cons_drop ly lx n)) g₀
    · exact .of_eq (congrArg (MPT.and _ · _)
        (back_congr p _ _ fun z o => bump_out (other_andR g.mark a n o)))
  | @m1R x A p q =>
    have lx := (h.and g.1).1
    simp only [back,lx.cons 0,lx.cons 1,low_drop_cons lx,ite_true] at g₀ ⊢
    exact W.rule (fam _ k) .m1R g₀
  | @m1L x B p q =>
    have lx := (h.and g.1).1
    simp only [back,lx.cons 0,lx.cons 1,low_drop_cons lx,ite_true] at g₀ ⊢
    exact W.rule (fam _ k) .m1L g₀
  | @flip x y n =>
    obtain ⟨lx,⟨rfl,sy⟩ | ⟨m,rfl,ly⟩⟩ := Fit.ax g.1.1 h
    · have ny := sy.not_low
      simp only [LKStar.Weak.Marked.dax,back,lx,ny,ite_true,ite_false]
      rw [bump_in (List.suffix_refl y)]
      exact .refl _
    · simp only [LKStar.Weak.Marked.dax,back,lx,ly,ite_true] at g₀ ⊢
      exact W.rule (fam _ k) .flip g₀
  | _ => exact absurd (few k) (by simp [used])

/-! ## Steps and paths of a family -/

/-- The data that two families must share. -/
structure Match (L : List Nm) (𝓕 : List LKStar.Syn.Schema) (𝓜 : List Schema) : Prop where
  few : L ⊆ used
  names : ∀ T ∈ 𝓕, ∃ n ∈ L, sch n = T
  fam : ∀ n ∈ L, usch n ∈ 𝓜
  absorb : .absorb ∈ L → ∀ a k p, Rt 𝓜 (.mix (dots a (k+1)) p) (.wk a .top p)
  drop : .drop ∈ L → ∀ x A B a k p, Rt 𝓜 (K x A B (dots a (k+1)) p)
    (.wk x (.conj A B) (.wk a .top p))

variable {L : List Nm} {𝓕 : List LKStar.Syn.Schema}

theorem edge_back (wid : pol.wide = true) (M : Match L 𝓕 𝓜) (e : LKStar.Syn.Edge 𝓕 p q) (g : LG p)
    (h : Fit p.concl) (f : Flat p.concl S) : W 𝓜 (back S p) (back S q) := by
  cases e with
  | scheme k m =>
    obtain ⟨n,hn,rfl⟩ := M.names _ k
    obtain ⟨C,l,r,⟨V,θ,w,rfl,rfl,gl,gr,-⟩,rfl,rfl⟩ := m
    obtain ⟨hl,fl⟩ := ctx_inherit C S g h f
    rw [back_plug,back_plug]
    exact (rule_back wid M.few M.fam M.absorb M.drop hn (LKStar.Syn.Need.instance_of n V θ w) gl hl
      fl).ctx _
  | perm C m =>
    obtain ⟨hl,fl⟩ := ctx_inherit C S g h f
    rw [back_plug,back_plug]
    exact (rotation_back wid m (LKStar.Weak.Marked.Context.good g) hl fl).ctx _

theorem path_back (wid : pol.wide = true) (M : Match L 𝓕 𝓜) {Γ : ASeq} (s : Side b)
    {ok : LP → Prop} (i : ∀ t, ok t → LKStar.Weak.Marked.MProves t (goal b Γ))
    (k : LKStar.MixFree.PathIn ok (LKStar.Syn.Edge 𝓕) p q) :
    W 𝓜 (back (fun _ => 0) p) (back (fun _ => 0) q) := by
  obtain ⟨a,c,k⟩ := k
  suffices ∀ u v : Subtype ok, Relation.EqvGen
      (fun u v : Subtype ok => LKStar.Syn.Edge 𝓕 u.val v.val) u v →
      W 𝓜 (back (fun _ => 0) u.val) (back (fun _ => 0) v.val) from this _ _ k
  intro u v k
  induction k with
  | rel u v m =>
    have w := i _ u.2
    exact edge_back wid M m w.good (by rw [w.2.1]; exact fit_goal s) flat_zero
  | refl => exact .refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma away_mixes (p : Weak.WPT) : ∀ b : Addr,
    LKStar.MixFree.wMixes (away b p) = MixFree.wMixes p := by
  induction p with
  | one | ax => exact fun _ => rfl
  | un _ _ _ i | wk _ _ _ i => exact fun b => i b
  | and _ _ _ i j | mix _ _ i j =>
    intro b; simp only [away,LKStar.MixFree.wMixes,MixFree.wMixes,i,j]

end PWS.LKStar.Units.Structural.G13.Away
