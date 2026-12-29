import ProofsWithoutSyntax.LKStarG11Gone

/-! # G11-b: marks are pushed to the axioms, without M3 or without M6 -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Slim

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Plain Nrm kill hat kill_kill kill_congr kill_none occurs_kill
  concl_kill)

variable {b : Bool} {p q t u v : MPT} {x y z w : Addr} {A B C D E F : Formula}
  {r : URule} {f g : Addr → Prop} {n m d c : ℕ}

/-! ## A mark on a unary rule with a weakened input -/

lemma mark_orR (h : MGood (.mark x (.un .or₂ x p))) (e : Walk b p (.wk (0::x) C v)) :
    Walk b (.mark x (.un .or₂ x p)) (.un .or₂ x (.mark (1::x) p)) := by
  have a₁ := (e.un (r := .or₂) (x := x)).mark (x := x)
  have h₁ := a₁.good h
  have a₂ := (Walk.rule (b := b) .o3a h₁.mark).mark (x := x)
  have h₂ := a₂.good h₁
  have a₃ : Walk b _ (.un (.or₁ C) x (.mark (1::x) v)) := Walk.rule .m2un h₂
  have h₃ := a₃.good h₂
  have a₄ := Route.fillL (b := b) h₃
  have h₄ := a₄.good h₃
  have a₅ := (Route.intoMark (b := b) (by simp) h₄.un).un (r := .or₂) (x := x)
  exact a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans e.symm.mark.un))))

lemma mark_orL (h : MGood (.mark x (.un .or₂ x p))) (e : Walk b p (.wk (1::x) C v)) :
    Walk b (.mark x (.un .or₂ x p)) (.un .or₂ x (.mark (0::x) p)) := by
  have a₁ := (e.un (r := .or₂) (x := x)).mark (x := x)
  have h₁ := a₁.good h
  have a₂ := (Walk.rule (b := b) .o3b h₁.mark).mark (x := x)
  have h₂ := a₂.good h₁
  have a₃ : Walk b _ (.un (.or₀ C) x (.mark (0::x) v)) := Walk.rule .m2un h₂
  have h₃ := a₃.good h₂
  have a₄ := Route.fillR (b := b) h₃
  have h₄ := a₄.good h₃
  have a₅ := (Route.intoMark (b := b) (by simp) h₄.un).un (r := .or₂) (x := x)
  exact a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans e.symm.mark.un))))

lemma mark_ctr (i : Copies d c) (h : MGood (.mark x (.un .ctr x p)))
    (e : Walk b p (.wk (d::x) C v)) :
    Walk b (.mark x (.un .ctr x p)) (.un .ctr x (.mark (c::x) p)) := by
  have dc : d ≠ c := by rcases i with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have a₁ := (e.un (r := .ctr) (x := x)).mark (x := x)
  have h₁ := a₁.good h
  have a₂ := (Walk.rule (b := b) (.o2 i) h₁.mark).mark (x := x)
  have m : v.concl (c::x) ≠ none := by
    rw [(only_copy i h₁.mark).2.1]; simp
  have h₂ : MGood (.un .ctr x (.wk (d::x) C (.mark (c::x) v))) :=
    (plug_good (.un .ctr x (.wk (d::x) C .hole)) (p := v) (q := .mark (c::x) v) rfl
      (iff_of_true h₁.mark.un.wk.1 ⟨h₁.mark.un.wk.1,m⟩)).mp h₁.mark
  have a₃ := Walk.rule (b := b) (.o2 i) h₂
  simp only [MPT.readdress,show dropCopy x c (c::x) = x from drop_append x c []] at a₃
  have a₄ := (Route.intoMark (b := b) (by simpa using dc) h₂.un).un (r := .ctr) (x := x)
  exact a₁.trans (a₂.trans (a₃.symm.trans (a₄.trans e.symm.mark.un)))

lemma dax_idem {u' : Addr} (h : MGood (.mark y (dax u' w n))) (k : y = u' ∨ y = w) :
    Walk b (.mark y (dax u' w n)) (dax u' w n) := by
  rcases k with rfl | rfl
  · exact .rule .m2idem h
  · have e := Walk.rule (b := b) .m2comm h
    have g := e.good h
    have e₁ := (Walk.rule (b := b) .flip g.mark).mark (x := u')
    exact e.trans (e₁.trans (.rule .m2idem (e₁.good g)))

lemma leg_ax (m : (MPT.ax x y n).concl z ≠ none) : z = x ∨ z = y := by
  simp only [MPT.concl,axOp] at m
  split_ifs at m <;> simp_all

lemma kill_two {i j : ℕ} (k : Nrm p) (h : MGood (.un r x p)) (e : Inputs r x = [i::x,j::x]) :
    kill (i::x <:+ ·) (kill (j::x <:+ ·) p) = kill (x <:+ ·) p := by
  rw [kill_kill k]
  exact kill_congr fun z o => by
    rw [Small.above_inputs h o,e]; simp

lemma kill_one {i : ℕ} (k : Nrm p) (h : MGood (.un r x p)) (e : Inputs r x = [i::x]) :
    kill (i::x <:+ ·) p = kill (x <:+ ·) p :=
  kill_congr fun z o => by rw [Small.above_inputs h o,e]; simp

/-- The marks on two inputs, one after the other. -/
lemma push_two {i j : ℕ} (k : Nrm p) (h : MGood (.un r x p)) (e : Inputs r x = [i::x,j::x])
    (g : MGood (.mark (i::x) (.mark (j::x) p)))
    (s : ∀ (f : Addr → Prop) (y : Addr), y ∈ Inputs r x → MGood (.mark y (kill f p)) →
      Walk b (.mark y (kill f p)) (kill (y <:+ ·) (kill f p))) :
    Walk b (.mark (i::x) (.mark (j::x) p)) (kill (x <:+ ·) p) := by
  have o : kill (fun _ => False) p = p := kill_none k (by simp)
  have a := s (fun _ => False) (j::x) (by simp [e]) (by rw [o]; exact g.mark)
  rw [o] at a
  have a' := a.mark (x := i::x)
  have c := s (j::x <:+ ·) (i::x) (by simp [e]) (a'.good g)
  rw [← kill_two k h e]
  exact a'.trans c

/-- **Without M3, a mark on a root that is not gone is pushed to the axioms.** -/
theorem push_live (k : Nrm p) (h : MGood (.mark y p)) (d : ¬ Gone y p) :
    Walk true (.mark y p) (kill (y <:+ ·) p) := by
  suffices ∀ g : Addr → Prop, MGood (.mark y (kill g p)) →
      Walk true (.mark y (kill g p)) (kill (y <:+ ·) (kill g p)) by
    have o : kill (fun _ => False) p = p := kill_none k (by simp)
    have a := this (fun _ => False) (by rwa [o])
    rwa [o] at a
  clear h
  induction k generalizing y with
  | @ax a c n =>
    intro g h
    have m := h.1.2
    rw [concl_kill] at m
    have e := leg_ax m
    by_cases i : g a ∨ g c
    · rw [show kill g (.ax a c n) = dax a c n from ite_eq_left i] at h ⊢
      exact dax_idem h e
    rw [show kill g (.ax a c n) = .ax a c n from ite_eq_right i] at h ⊢
    rw [show kill (y <:+ ·) (.ax a c n) = dax a c n from ite_eq_left (by
      rcases e with rfl | rfl
      · exact .inl (List.suffix_refl _)
      · exact .inr (List.suffix_refl _))]
    rcases e with rfl | rfl
    · exact .refl _
    · exact .rule .flip h
  | @dax a c n =>
    intro g h
    exact dax_idem h (leg_ax h.1.2)
  | @wk x A p k i =>
    intro g h
    by_cases e : y = x
    · subst y
      refine (d (gone_of_absent (p := p) fun z o => ?_)).elim
      have a : MGood (.wk x A (kill g p)) := h.mark
      exact Small.not_above a.wk (fun c hc => a.apart c hc) (occurs_kill.mpr o)
    · have a := Walk.rule (b := true) (.m2wk e) h
      exact a.trans (i d g (a.good h).wk).wk
  | @un r x p k i =>
    intro g h
    by_cases e : y = x
    · subst y
      have w : MGood (.un r x (kill g p)) := h.mark
      have K := k.kill (f := g)
      have step (f : Addr → Prop) (j : ℕ) (dj : ¬ Gone (j::x) p)
          (hh : MGood (.mark (j::x) (kill f (kill g p)))) :
          Walk true (.mark (j::x) (kill f (kill g p))) (kill (j::x <:+ ·) (kill f (kill g p))) := by
        rw [kill_kill k] at hh ⊢
        exact i dj _ hh
      have step₀ (j : ℕ) (dj : ¬ Gone (j::x) p) (hh : MGood (.mark (j::x) (kill g p))) :=
        i dj g hh
      have none_kill (j : ℕ) (gj : Gone (j::x) p) (f : Addr → Prop) :
          kill (j::x <:+ ·) (kill f (kill g p)) = kill f (kill g p) :=
        kill_gone K.kill (gone_kill.mpr (gone_kill.mpr gj))
      have inp (j : ℕ) (hj : j ∈ r.digits) : (kill g p).concl (j::x) ≠ none :=
        URule.input_ne_none w.1.2.1 (List.mem_map.mpr ⟨j,hj,rfl⟩)
      have ex (j : ℕ) (hj : j ∈ r.digits) (gj : Gone (j::x) p) :=
        expose (b := true) K w.un (inp j hj) (gone_kill.mpr gj)
      change Walk true _ (.un r x (kill (x <:+ ·) (kill g p)))
      have two {i j : ℕ} (e : Inputs r x = [i::x,j::x])
          (sL : Gone (i::x) p → Walk true (.mark x (.un r x (kill g p)))
            (.un r x (.mark (j::x) (kill g p))))
          (sR : Gone (j::x) p → Walk true (.mark x (.un r x (kill g p)))
            (.un r x (.mark (i::x) (kill g p)))) :
          Walk true (.mark x (.un r x (kill g p))) (.un r x (kill (x <:+ ·) (kill g p))) := by
        by_cases gi : Gone (i::x) p
        · have gj : ¬ Gone (j::x) p := fun gj => d (gone_iff.mpr fun z o s => by
            obtain ⟨l,m,s'⟩ := (Small.above_inputs w (occurs_kill.mpr (Hot.occurs (p := p) o))).mp s
            rw [e] at m
            simp only [List.mem_cons,List.not_mem_nil,or_false] at m
            rcases m with rfl | rfl
            · exact gone_iff.mp gi z o s'
            · exact gone_iff.mp gj z o s')
          have a := sL gi
          have b := step₀ j gj (a.good h).un
          rw [← kill_two K w e]
          have nk := none_kill i gi (j::x <:+ ·)
          rw [nk]
          exact a.trans b.un
        · by_cases gj : Gone (j::x) p
          · have a := sR gj
            have b := step₀ i gi (a.good h).un
            rw [← kill_two K w e,kill_gone K (gone_kill.mpr gj)]
            exact a.trans b.un
          · have a := Walk.rule (b := true) .m2un h
            have ga := a.good h
            rw [e] at a ga
            refine a.trans (push_two K w e ga.un fun f y m hh => ?_).un
            rw [e] at m
            simp only [List.mem_cons,List.not_mem_nil,or_false] at m
            rcases m with rfl | rfl
            · exact step f i gi hh
            · exact step f j gj hh
      have one {i : ℕ} (e : Inputs r x = [i::x]) :
          Walk true (.mark x (.un r x (kill g p))) (.un r x (kill (x <:+ ·) (kill g p))) := by
        have gi : ¬ Gone (i::x) p := fun gi => d (gone_iff.mpr fun z o s => by
          obtain ⟨j,m,s'⟩ := (Small.above_inputs w (occurs_kill.mpr (Hot.occurs (p := p) o))).mp s
          rw [e] at m
          obtain rfl := List.mem_singleton.mp m
          exact gone_iff.mp gi z o s')
        have a := Walk.rule (b := true) .m2un h
        have ga := a.good h
        rw [e] at a ga
        rw [← kill_one K w e]
        exact a.trans (step₀ i gi ga.un).un
      cases r with
      | or₀ B => exact one (i := 0) rfl
      | or₁ B => exact one (i := 1) rfl
      | or₂ =>
        refine two (i := 0) (j := 1) rfl (fun gi => ?_) (fun gj => ?_)
        · obtain ⟨C,v,a,-⟩ := ex 0 (by simp [URule.digits]) gi
          exact mark_orR h a
        · obtain ⟨C,v,a,-⟩ := ex 1 (by simp [URule.digits]) gj
          exact mark_orL h a
      | ctr =>
        refine two (i := 2) (j := 3) rfl (fun gi => ?_) (fun gj => ?_)
        · obtain ⟨C,v,a,-⟩ := ex 2 (by simp [URule.digits]) gi
          exact mark_ctr (.inl ⟨rfl,rfl⟩) h a
        · obtain ⟨C,v,a,-⟩ := ex 3 (by simp [URule.digits]) gj
          exact mark_ctr (.inr ⟨rfl,rfl⟩) h a
    · have a := Walk.rule (b := true) (.m2side e) h
      exact a.trans (i d g (a.good h).un).un
  | @and x p q k l i j =>
    intro g h
    have w : MGood (.and x (kill g p) (kill g q)) := h.mark
    have K := k.kill (f := g)
    have L := l.kill (f := g)
    by_cases e : y = x
    · subst y
      have a := Walk.rule (b := true) .m2and h
      have ga := a.good h
      change Walk true _ (.and x (kill (x <:+ ·) (kill g p)) (kill (x <:+ ·) (kill g q)))
      rw [← kill_congr (f := (0::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveL w o,
        ← kill_congr (f := (1::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveR w o]
      refine a.trans ?_
      by_cases gi : Gone (0::x) p
      · rw [kill_gone K (gone_kill.mpr gi)]
        have hp : MGood (.and x (kill g p) (.mark (1::x) (kill g q))) :=
          (plug_good (.andL x .hole (.mark (1::x) (kill g q)))
            (p := .mark (0::x) (kill g p)) (q := kill g p) rfl
            (iff_of_true ga.and.1.1 ga.and.1.mark.1)).mp ga
        have a₁ := (Walk.rule (b := true) (.m6L rfl) hp).symm
        refine a₁.trans ?_
        by_cases gj : Gone (1::x) q
        · rw [kill_gone L (gone_kill.mpr gj)]
          obtain ⟨C,v,s,-⟩ := expose (b := true) K w.and.1 h.mark.1.2.2.1 (gone_kill.mpr gi)
          have s₁ := s.andL (x := x) (t := kill g q)
          have s₂ := s.andL (x := x) (t := .mark (1::x) (kill g q))
          exact s₂.trans ((Walk.rule .m1R (s₁.good w)).symm.trans s₁.symm)
        · exact (j gj g ga.and.2).andR
      · by_cases gj : Gone (1::x) q
        · rw [kill_gone L (gone_kill.mpr gj)]
          have hp : MGood (.and x (.mark (0::x) (kill g p)) (kill g q)) :=
            (plug_good (.andR x (.mark (0::x) (kill g p)) .hole)
              (p := .mark (1::x) (kill g q)) (q := kill g q) rfl
              (iff_of_true ga.and.2.1 ga.and.2.mark.1)).mp ga
          exact (Walk.rule (b := true) (.m6R rfl) hp).symm.trans (i gi g ga.and.1).andL
        · exact (i gi g ga.and.1).andL.trans (j gj g ga.and.2).andR
    · have m : (MPT.and x (kill g p) (kill g q)).concl y ≠ none := h.1.2
      change Walk true _ (.and x (kill (y <:+ ·) (kill g p)) (kill (y <:+ ·) (kill g q)))
      have ind := roots_indep w.2 w.and_self m (Ne.symm e)
      have c := m
      rw [and_concl_of_ne e (ind.symm.ne_cons 0) (ind.symm.ne_cons 1)] at c
      by_cases c₁ : (kill g p).concl y = none
      · have c₂ : (kill g q).concl y ≠ none := by simpa [c₁] using c
        have ab := fun z o => Small.other_side (z := z) w m e c₁
          (fun z hz => (Small.rootsL w hz).imp_right fun s => .inr s.2) w.and.1 o
        rw [kill_none K ab]
        have gq : ¬ Gone y q := fun gq => d ⟨ind.2,gone_kill.mp (gone_of_absent ab),gq⟩
        have a := Walk.rule (b := true) (.m2andR c₂ (ind.symm.ne_cons 1)) h
        exact a.trans (j gq g (a.good h).and.2).andR
      · have c₂ := (w.1.2.2.2.2.2.2 y).resolve_left c₁
        have ab := fun z o => Small.other_side (z := z) w m e c₂
          (fun z hz => .inr ((Small.rootsR w hz).imp_right fun s => s.2)) w.and.2 o
        rw [kill_none (p := kill g q) L ab]
        have gp : ¬ Gone y p := fun gp => d ⟨ind.2,gp,gone_kill.mp (gone_of_absent ab)⟩
        have a := Walk.rule (b := true) (.m2andL c₁ (ind.symm.ne_cons 0)) h
        exact a.trans (i gp g (a.good h).and.1).andL

end PWS.LKStar.Weak.Marked.Slim
