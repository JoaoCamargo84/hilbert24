import ProofsWithoutSyntax.LKStarG11Stack

/-! # G11-b: every dead axiom beside a listed provable sequent

`share` copies a stack for the two premises of a conjunction. `clear` applies `supply` at every
dead axiom of a proof. Then a root all of whose axioms are dead becomes a weakening. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Slim

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Plain Nrm kill hat kill_kill kill_congr kill_none occurs_kill
  concl_kill nrm_hat)

variable {b : Bool} {p q s t u v ρ : MPT} {x y z w a c d : Addr} {A B C D E F : Formula}
  {r : URule} {f g : Addr → Prop} {n m : ℕ} {l k j : List (Addr × Formula)}

/-! ## Marks with M3 -/

/-- Marks with the same set of closed axioms. -/
lemma marks_push_all {l : List Addr} (k : Nrm p)
    (i : ∀ (g : Addr → Prop) (y : Addr), MGood (.mark y (kill g p)) →
      Walk false (.mark y (kill g p)) (kill (y <:+ ·) (kill g p)))
    (h : MGood (marks l (kill g p))) :
    Walk false (marks l (kill g p)) (kill (fun z => (∃ i ∈ l, i <:+ z) ∨ g z) p) := by
  induction l with
  | nil =>
    rw [kill_congr (f := fun z => (∃ i ∈ [], i <:+ z) ∨ g z) (g := g) (fun z _ => by simp)]
    exact .refl _
  | cons c l ih =>
    have a := ih h.mark
    have b := (a.mark (x := c)).good h
    refine a.mark.trans ((i _ _ b).trans ?_)
    rw [kill_kill k,kill_congr (g := fun z => (∃ i ∈ c::l, i <:+ z) ∨ g z)
      (fun z _ => by simp [or_assoc])]
    exact .refl _

/-- With M3, every mark on a root can be pushed to the axioms. -/
theorem push_all (k : Nrm p) (g : Addr → Prop) (y : Addr) (h : MGood (.mark y (kill g p))) :
    Walk false (.mark y (kill g p)) (kill (y <:+ ·) (kill g p)) := by
  induction k generalizing g y with
  | @ax a b n =>
    have m := h.1.2
    rw [concl_kill] at m
    have c : y = a ∨ y = b := by
      by_contra c
      push Not at c
      exact m (by simp [MPT.concl,axOp,c.1,c.2])
    by_cases d : g a ∨ g b
    · rw [show kill g (.ax a b n) = dax a b n from ite_eq_left d] at h ⊢
      exact dax_idem h c
    rw [show kill g (.ax a b n) = .ax a b n from ite_eq_right d] at h ⊢
    rw [show kill (y <:+ ·) (.ax a b n) = dax a b n from ite_eq_left (by
      rcases c with rfl | rfl
      · exact .inl (List.suffix_refl _)
      · exact .inr (List.suffix_refl _))]
    rcases c with rfl | rfl
    · exact .refl _
    · exact .rule .flip h
  | @dax a b n =>
    have m := h.1.2
    have c : y = a ∨ y = b := by
      by_contra c
      push Not at c
      exact m (by simp [kill,dax,MPT.concl,axOp,c.1,c.2])
    exact dax_idem h c
  | @wk x A p k i =>
    by_cases e : y = x
    · subst y
      have a : MGood (.wk x A (kill g p)) := h.mark
      have s : kill (x <:+ ·) (.wk x A (kill g p)) = .wk x A (kill g p) := by
        change MPT.wk x A (kill (x <:+ ·) (kill g p)) = _
        rw [kill_none k.kill fun z o => Small.not_above a.wk (fun c hc => a.apart c hc) o]
      change Walk false (.mark x (.wk x A (kill g p))) (kill (x <:+ ·) (.wk x A (kill g p)))
      rw [s]
      exact .rule (.m3 rfl) h
    · have a := (Route.rule (b := false) (.m2wk e)) h
      exact a.trans (i g y (a.good h).wk).wk
  | @un r x p k i =>
    by_cases e : y = x
    · subst y
      have a := (Route.rule (b := false) .m2un) h
      have b := marks_push_all k i (a.good h).un
      refine a.trans (b.un.trans ?_)
      change Walk false _ (.un r x (kill (x <:+ ·) (kill g p)))
      rw [kill_kill k]
      have w : MGood (.un r x (kill g p)) := h.mark
      rw [kill_congr (g := fun z => x <:+ z ∨ g z) fun z o => by
        rw [Small.above_inputs w (occurs_kill.mpr o)]]
      exact .refl _
    · have a := (Route.rule (b := false) (.m2side e)) h
      exact a.trans (i g y (a.good h).un).un
  | @and x p q k l i j =>
    have w : MGood (.and x (kill g p) (kill g q)) := h.mark
    by_cases e : y = x
    · subst y
      have a := (Route.rule (b := false) .m2and) h
      have b := a.good h
      refine a.trans ((i g _ b.and.1).andL.trans ((j g _ b.and.2).andR.trans ?_))
      change Walk false _ (.and x (kill (x <:+ ·) (kill g p)) (kill (x <:+ ·) (kill g q)))
      rw [kill_congr (f := (0::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveL w o,
        kill_congr (f := (1::x <:+ ·)) (g := (x <:+ ·)) fun z o => Small.aboveR w o]
      exact .refl _
    · have m : (MPT.and x (kill g p) (kill g q)).concl y ≠ none := h.1.2
      change Walk false _ (.and x (kill (y <:+ ·) (kill g p)) (kill (y <:+ ·) (kill g q)))
      have d := roots_indep w.2 w.and_self m (Ne.symm e)
      have c := m
      rw [and_concl_of_ne e (d.symm.ne_cons 0) (d.symm.ne_cons 1)] at c
      by_cases c₁ : (kill g p).concl y = none
      · have c₂ : (kill g q).concl y ≠ none := by simpa [c₁] using c
        rw [kill_none k.kill fun z o => Small.other_side w m e c₁
          (fun z hz => (Small.rootsL w hz).imp_right fun s => .inr s.2) w.and.1 o]
        have a := (Route.rule (b := false) (.m2andR c₂ (d.symm.ne_cons 1))) h
        exact a.trans (j g y (a.good h).and.2).andR
      · have c₂ := (w.1.2.2.2.2.2.2 y).resolve_left c₁
        rw [kill_none (p := kill g q) l.kill fun z o => Small.other_side w m e c₂
          (fun z hz => .inr ((Small.rootsR w hz).imp_right fun s => s.2)) w.and.2 o]
        have a := (Route.rule (b := false) (.m2andL c₁ (d.symm.ne_cons 0))) h
        exact a.trans (i g y (a.good h).and.1).andL

theorem walk_hat (k : Plain p) (h : MGood p) : Walk false p (hat p) := by
  induction p with
  | ax => exact .refl _
  | star => exact k.1.elim
  | mix => exact absurd k.2 (by simp [mMixes])
  | wk _ _ _ i => exact (i k h.wk).wk
  | un _ _ _ i => exact (i k h.un).un
  | mark y p i =>
    have a := (i k h.mark).mark (x := y)
    have g := a.good h
    have e : kill (fun _ => False) (hat p) = hat p := kill_none (nrm_hat (p := p) k) (by simp)
    have c := push_all (nrm_hat (p := p) k) (fun _ => False) y (by rwa [e])
    rw [e] at c
    exact a.trans c
  | and _ _ _ i j => exact (i (plain_and k).1 h.and.1).andL.trans (j (plain_and k).2 h.and.2).andR

/-! ## Moving a root into a copy -/

def pushTo (i : ℕ) (x : Addr) (n : ℕ) : Addr ≃ Addr := (liftCopy x i n).symm

variable {i : ℕ}

lemma pushTo_main (x : Addr) (n : ℕ) : pushTo i x n x = i::x :=
  (Equiv.symm_apply_eq _).mpr (liftCopy_eq x i n [] (by simp)).symm

lemma pushTo_out (n : ℕ) (a : ¬ x <:+ y) : pushTo i x n y = y := stemEquiv_symm_of_not _ a

lemma pushTo_append (l : Addr) (b : l.length ≤ n) : pushTo i x n (l++x) = l++i::x :=
  (Equiv.symm_apply_eq _).mpr (liftCopy_eq x i n l b).symm

lemma pushTo_respects (h : MGood p) (m : p.concl x ≠ none) (b : bound p < n) :
    Respects (pushTo i x n) p := by
  intro y a d
  by_cases f : x <:+ y
  · obtain ⟨l,rfl⟩ := f
    have g := principal_bound a
    rw [List.length_append] at g
    rw [show d::(l++x) = (d::l)++x from rfl,pushTo_append (d::l) (by simp; omega),
      pushTo_append l (by omega)]
    rfl
  have u : ¬ x <:+ d::y := by
    intro e
    rcases List.suffix_cons_iff.mp e with rfl | e
    · exact cons_ne_self d y (h.eq_of_occurs m (MPT.occurs_of_principals a)
        (List.suffix_cons d y)).symm
    exact f e
  rw [pushTo_out n u,pushTo_out n f]

lemma pushTo_concl (h : MGood p) (m : p.concl x = some D) (b : bound p < n) (y : Addr) :
    (p.readdress (pushTo i x n)).concl y =
      if y = i::x then some D else if y = x then none else p.concl y := by
  have k : p.concl x ≠ none := by simp [m]
  rw [concl_readdress _ _ (pushTo_respects h k b)]
  by_cases e : y = i::x
  · rw [ite_eq_left e,e,← pushTo_main x n,Equiv.symm_apply_apply,m]
  rw [ite_eq_right e]
  by_cases f : x <:+ y
  · have d : (pushTo i x n).symm y ≠ x := fun a =>
      e (((pushTo i x n).symm_apply_eq.mp a).trans (pushTo_main x n))
    have sx : x <:+ (pushTo i x n).symm y := stemMap_cone _ f
    rw [h.2.eq_none_below k sx d]
    split
    · rfl
    next g => exact (h.2.eq_none_below k f g).symm
  rw [ite_eq_right (show y ≠ x from fun e => f (e ▸ List.suffix_refl _)),
      show (pushTo i x n).symm y = y from stemMap_of_not _ f]

lemma Clean.readdress {σ : Addr → Addr} (h : Clean p) : Clean (p.readdress σ) := by
  induction h with
  | ax => exact .ax
  | wk _ i => exact .wk i
  | un _ i => exact .un i
  | and _ _ i j => exact .and i j

/-- The listed proof can use a copy of a root. -/
lemma Listed.copy (o : Clean ρ) (hρ : MGood ρ) (d : Listed ρ l) (i : ℕ)
    (one : ∀ B, (x,B) ∈ l → B = A) (sub : ∀ e ∈ l, e.1 ≠ x → e ∈ k) (m : (i::x,A) ∈ k) :
    ∃ ρ', Clean ρ' ∧ MGood ρ' ∧ Listed ρ' k := by
  by_cases e : ρ.concl x = none
  · exact ⟨ρ,o,hρ,fun z B q => sub _ (d z B q) (by rintro rfl; rw [e] at q; cases q)⟩
  obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp e
  obtain rfl := one D (d x D hD)
  have a := pushTo_concl (i := i) hρ hD (Nat.lt_succ_self _)
  have w := (wf_readdress _ _ (pushTo_respects (i := i) hρ e (Nat.lt_succ_self _))).mpr hρ.1
  refine ⟨ρ.readdress (pushTo i x (bound ρ + 1)),o.readdress,⟨w,?_⟩,?_⟩
  · have live {y} (hy : (ρ.readdress (pushTo i x (bound ρ + 1))).concl y ≠ none) :
        y = i::x ∨ (y ≠ x ∧ ρ.concl y ≠ none) := by
      rw [a] at hy
      by_cases h₁ : y = i::x
      · exact .inl h₁
      by_cases h₂ : y = x
      · simp [h₂] at hy
      · exact .inr ⟨h₂,by simpa [h₁,h₂] using hy⟩
    intro y z hy hz s
    rcases live hy with rfl | ⟨n₁,m₁⟩ <;> rcases live hz with rfl | ⟨n₂,m₂⟩
    · rfl
    · exact (n₂ (hρ.2 _ _ e m₂ ((List.suffix_cons _ _).trans s)).symm).elim
    · rcases List.suffix_cons_iff.mp s with s | s
      · exact s
      · exact (n₁ (hρ.2 _ _ m₁ e s)).elim
    · exact hρ.2 _ _ m₁ m₂ s
  · intro z B q
    rw [a] at q
    split_ifs at q with h₁ h₂
    · cases q; subst h₁; exact m
    · exact sub _ (d z B q) h₂

/-! ## Two copies of a stack -/

/-- The stack can be used: it has the conclusion of a proof and a conjunction, and all its
formulas can be contracted. -/
def Full (l : List (Addr × Formula)) : Prop :=
  (∃ ρ, Clean ρ ∧ MGood ρ ∧ Listed ρ l) ∧ (∃ w E F, (w,Formula.conj E F) ∈ l) ∧
    ∀ e ∈ l, contractible e.2 = true

lemma Full.perm (h : Full l) (e : l.Perm k) : Full k := by
  obtain ⟨⟨ρ,o,g,d⟩,⟨w,E,F,m⟩,c⟩ := h
  exact ⟨⟨ρ,o,g,fun z B q => e.subset (d z B q)⟩,⟨w,E,F,e.subset m⟩,fun e' m => c e' (e.symm.subset m)⟩

/-- One listed root is replaced by a copy. -/
lemma Full.copy (h : Full ((x,A)::l)) (i : ℕ) (n : ∀ B, (x,B) ∉ l) : Full ((i::x,A)::l) := by
  obtain ⟨⟨ρ,o,g,d⟩,⟨w,E,F,m⟩,c⟩ := h
  refine ⟨?_,?_,?_⟩
  · refine Listed.copy (x := x) (A := A) o g d i ?_ ?_ (by simp)
    · intro B m
      rcases List.mem_cons.mp m with m | m
      · cases m; rfl
      · exact (n B m).elim
    · intro e m ne
      rcases List.mem_cons.mp m with rfl | m
      · exact (ne rfl).elim
      · exact List.mem_cons_of_mem _ m
  · rcases List.mem_cons.mp m with m | m
    · cases m; exact ⟨i::x,E,F,by simp⟩
    · exact ⟨w,E,F,List.mem_cons_of_mem _ m⟩
  · intro e m
    rcases List.mem_cons.mp m with rfl | m
    · exact c (x,A) (by simp)
    · exact c e (List.mem_cons_of_mem _ m)

def ctrs : List Addr → MPT → MPT
  | [], t => t
  | x::l, t => .un .ctr x (ctrs l t)

lemma ctrs_plug (l : List Addr) : ∃ C : Context, ∀ t, ctrs l t = C.plug t := by
  induction l with
  | nil => exact ⟨.hole,fun _ => rfl⟩
  | cons e l i => obtain ⟨C,h⟩ := i; exact ⟨.un .ctr e C,fun t => by simp [ctrs,h,Context.plug]⟩

lemma ctrs_walk (l) (e : Walk b p q) : Walk b (ctrs l p) (ctrs l q) := by
  obtain ⟨C,h⟩ := ctrs_plug l; rw [h,h]; exact e.ctx C

lemma ctrs_good {l} (h : MGood (ctrs l t)) : MGood t := by
  obtain ⟨C,e⟩ := ctrs_plug l; rw [e] at h; exact Context.good h

lemma ctrs_nrm {l} (k : Nrm t) : Nrm (ctrs l t) := by
  induction l with
  | nil => exact k
  | cons _ _ i => exact .un i

lemma gone_ctrs {l} : Gone y (ctrs l t) ↔ Gone y t := by
  induction l with
  | nil => rfl
  | cons _ _ i => exact i

/-- **A stack is contracted from two copies, and both copies can be used.** -/
lemma share (l k j : List (Addr × Formula)) (h : MGood (wks (l ++ k ++ j) t)) (F₁ : Full (l ++ k))
    (F₂ : Full (l ++ j)) : ∃ i k' j', Full k' ∧ Full j' ∧
      Walk b (wks (l ++ k ++ j) t) (ctrs i (wks k' (wks j' t))) := by
  induction l generalizing k j with
  | nil => exact ⟨[],k,j,F₁,F₂,.of_eq (by simp [ctrs,wks_append])⟩
  | cons e l ih =>
    obtain ⟨x,A⟩ := e
    have cA : contractible A = true := F₁.2.2 (x,A) (by simp)
    have fresh : ∀ B, (x,B) ∉ l ++ k ++ j := fun B m =>
      absurd h.1.2 (by rw [wks_mem h.wk m]; simp)
    have a₁ : Walk b (wks ((x,A)::l ++ k ++ j) t) _ := halve h cA
    have h₁ := a₁.good h
    have pe : ((2::x,A)::(3::x,A)::(l ++ k ++ j)).Perm (l ++ ((2::x,A)::k) ++ ((3::x,A)::j)) := by
      have e₁ : (l ++ ((2::x,A)::k) ++ ((3::x,A)::j)).Perm ((2::x,A)::(l ++ k ++ ((3::x,A)::j))) := by
        simp only [List.append_assoc,List.cons_append]
        exact List.perm_middle
      exact (e₁.trans (List.Perm.cons _ List.perm_middle)).symm
    have a₂ := (wks_perm (b := b) pe (t := t) h₁.un).un (r := .ctr) (x := x)
    have h₂ := a₂.good h₁
    have G₁ : Full (l ++ ((2::x,A)::k)) :=
      (Full.copy (l := l ++ k) F₁ 2 fun B m => fresh B (List.mem_append_left _ m)).perm
        List.perm_middle.symm
    have G₂ : Full (l ++ ((3::x,A)::j)) :=
      (Full.copy (l := l ++ j) F₂ 3 fun B m => fresh B (by
        simp only [List.mem_append] at m ⊢; tauto)).perm List.perm_middle.symm
    obtain ⟨i,k',j',f₁,f₂,e⟩ := ih _ _ h₂.un G₁ G₂
    exact ⟨x::i,k',j',f₁,f₂,a₁.trans (a₂.trans e.un)⟩

/-! ## Clearing dead axioms -/

lemma kill_wider (k : Nrm p) (e : kill f p = p) (i : ∀ z, p.Occurs z → g z → f z) :
    kill g p = p := by
  rw [← e,kill_kill k]
  exact kill_congr fun z o => ⟨fun h => h.elim (i z o) id,.inr⟩

lemma absent_gone (h : MGood (.wk y A t)) : Gone y t :=
  gone_of_absent fun _ o => Small.not_above h.wk (fun c hc => h.apart c hc) o

/-- A conjunction whose two inputs are weakenings passes its principal formula to a weakened
conjunction. -/
lemma clear_conj (E F : Formula) (h : MGood (.wk w (.conj E F) (.and x p q))) (kp : Nrm p)
    (kq : Nrm q) (gp : Gone (0::x) p) (gq : Gone (1::x) q) :
    ∃ v, Nrm v ∧ Walk b (.wk w (.conj E F) (.and x p q)) v ∧ Gone x v ∧
      ∀ y, ¬ y <:+ w → Gone y p → Gone y q → Gone y v := by
  obtain ⟨A,v₁,a₁,k₁,-,g₁⟩ := expose (b := b) kp h.wk.and.1 h.wk.and_facts.1 gp
  obtain ⟨B,v₂,a₂,k₂,-,g₂⟩ := expose (b := b) kq h.wk.and.2 h.wk.and_facts.2.1 gq
  have a := ((a₁.andL (x := x)).trans (a₂.andR (x := x))).wk (x := w) (A := .conj E F)
  have h₁ := a.good h
  have e := Walk.rule (b := b) .exchange h₁
  have h₂ := e.good h₁
  refine ⟨_,.wk (.and (.wk k₁) (.wk k₂)),a.trans e,by have t := absent_gone h₂; exact t,fun y n i j => ?_⟩
  exact ⟨n,g₁ y i,g₂ y j⟩

/-- **Beside a stack that can be used, dead axioms lose their legs.** -/
theorem clear (k : Nrm p) (F₀ : Full l) (h : MGood (wks l p)) :
    ∃ v, Nrm v ∧ Walk b (wks l p) v ∧
      ∀ y, p.concl y ≠ none → kill (y <:+ ·) p = p → Gone y v := by
  induction k generalizing l with
  | @ax a c n =>
    refine ⟨_,wks_nrm .ax,.refl _,fun y m e => ?_⟩
    exfalso
    have q := leg_ax m
    have : kill (y <:+ ·) (.ax a c n) = dax a c n := ite_eq_left (by
      rcases q with rfl | rfl
      · exact .inl (List.suffix_refl _)
      · exact .inr (List.suffix_refl _))
    rw [this] at e
    cases e
  | @dax a c n =>
    obtain ⟨⟨ρ,o,g,d⟩,-,-⟩ := F₀
    obtain ⟨v,kv,e⟩ := supply (b := b) o g d h
    have h' := e.good h
    refine ⟨_,.wk (.wk kv),e,fun y m _ => ?_⟩
    rcases leg_ax (show (MPT.ax a c n).concl y ≠ none from m) with rfl | rfl
    · have t := absent_gone h'; exact t
    · have t := absent_gone h'.wk; exact t
  | @wk x A p k i =>
    have a := wks_perm (b := b) (l := l ++ [(x,A)]) (k := (x,A)::l) (t := p)
      (List.perm_append_singleton _ _) (by rw [wks_append]; exact h)
    rw [wks_append] at a
    have h₁ := a.good h
    obtain ⟨v,kv,e,G⟩ := i F₀ h₁.wk
    have e' := e.wk (x := x) (A := A)
    refine ⟨_,.wk kv,Walk.trans a e',fun y m K => ?_⟩
    by_cases n : y = x
    · subst y; have t := absent_gone (e'.good h₁); exact t
    · refine G y (by rwa [concl_wk_ne n] at m) ?_
      simpa [kill] using K
  | @un r x p k i =>
    have a := wks_un (b := b) h
    have h₁ := a.good h
    obtain ⟨v,kv,e,G⟩ := i F₀ h₁.un
    have e' := e.un (r := r) (x := x)
    refine ⟨_,.un kv,a.trans e',fun y m K => ?_⟩
    have K' : kill (y <:+ ·) p = p := by simpa [kill] using K
    by_cases n : y = x
    · subst y
      have t := gone_inputs (e'.good h₁)
      refine t fun j hj => G j ?_ ?_
      · exact URule.input_ne_none (wks_good h).1.2.1 hj
      · refine kill_wider k K' fun z _ s => ?_
        obtain ⟨d,-,rfl⟩ := List.mem_map.mp hj
        exact (List.suffix_cons _ _).trans s
    · have o := (roots_indep (wks_good h).2 (wks_good h).un_seq m (Ne.symm n)).symm.not_mem_inputs r
      exact G y (by simpa only [MPT.concl,unOp_of_ne _ _ n o] using m) K'
  | @and x p q kp kq i j =>
    -- one copy of the stack stays outside, and one goes to each premise
    obtain ⟨c₁,l₁,l₂,f₁,f₂,a₁⟩ := share (b := b) l [] [] (t := .and x p q) (by simpa using h)
      (by simpa using F₀) (by simpa using F₀)
    simp only [List.append_nil] at a₁
    have h₁ := a₁.good h
    have g₁ := wks_good (ctrs_good h₁)
    obtain ⟨c₂,l₃,l₄,f₃,f₄,a₂⟩ := share (b := b) l₂ [] [] (t := .and x p q) (by simpa using g₁)
      (by simpa using f₂) (by simpa using f₂)
    simp only [List.append_nil] at a₂
    have g₂ := ctrs_good (a₂.good g₁)
    have a₃ := (wks_walk l₃ (wks_andR (b := b) (wks_good g₂)))
    have g₃ := a₃.good g₂
    have a₄ := a₃.trans (wks_andL (b := b) g₃)
    have g₄ := a₄.good g₂
    obtain ⟨v₁,k₁,e₁,G₁⟩ := i f₃ g₄.and.1
    obtain ⟨v₂,k₂,e₂,G₂⟩ := j f₄ g₄.and.2
    have a₅ := a₄.trans ((e₁.andL (x := x)).trans (e₂.andR (x := x)))
    have g₅ := a₅.good g₂
    have a₆ := a₂.trans (ctrs_walk c₂ a₅)
    have a₇ := a₁.trans (ctrs_walk c₁ (wks_walk l₁ a₆))
    have h₇ := ctrs_good (a₇.good h)
    have hS : MGood (.and x p q) := wks_good h
    -- the conclusion of the total proof
    have g₆ : MGood (ctrs c₂ (.and x v₁ v₂)) := a₆.good g₁
    have live₆ {y} (m : (MPT.and x p q).concl y ≠ none) :
        (ctrs c₂ (.and x v₁ v₂)).concl y ≠ none := by
      rw [← a₆.concl,wks_base g₁ m]; exact m
    have side {y} (n : y ≠ x) (m : (MPT.and x p q).concl y ≠ none)
        (K : kill (y <:+ ·) (.and x p q) = .and x p q) : Gone y v₁ ∧ Gone y v₂ := by
      have ind := roots_indep hS.2 hS.and_self m (Ne.symm n)
      have K₁ : kill (y <:+ ·) p = p ∧ kill (y <:+ ·) q = q := by simpa [kill] using K
      have m' := m
      rw [and_concl_of_ne n (ind.symm.ne_cons 0) (ind.symm.ne_cons 1)] at m'
      have my : (MPT.and x v₁ v₂).concl y ≠ none := by
        rw [← a₅.concl,wks_base g₂ (by
          rw [wks_base (wks_good g₂) m]; exact m),wks_base (wks_good g₂) m]; exact m
      by_cases c : p.concl y = none
      · have c' : q.concl y ≠ none := by simpa [c] using m'
        have l₂' := G₂ y c' K₁.2
        have cv : v₂.concl y ≠ none := by rw [← e₂.concl,wks_base g₄.and.2 c']; exact c'
        have cn := (g₅.1.2.2.2.2.2.2 y).resolve_right cv
        exact ⟨gone_of_absent fun z o => Small.other_side g₅ my n cn
          (fun z hz => (Small.rootsL g₅ hz).imp_right fun s => .inr s.2) g₅.and.1 o,l₂'⟩
      · have l₁' := G₁ y c K₁.1
        have cv : v₁.concl y ≠ none := by rw [← e₁.concl,wks_base g₄.and.1 c]; exact c
        have cn := (g₅.1.2.2.2.2.2.2 y).resolve_left cv
        exact ⟨l₁',gone_of_absent fun z o => Small.other_side g₅ my n cn
          (fun z hz => .inr ((Small.rootsR g₅ hz).imp_right fun s => s.2)) g₅.and.2 o⟩
    by_cases K : kill (x <:+ ·) (.and x p q) = .and x p q
    · have K₁ : kill (x <:+ ·) p = p ∧ kill (x <:+ ·) q = q := by simpa [kill] using K
      have go₁ : Gone (0::x) v₁ := G₁ _ hS.and_facts.1
        (kill_wider kp K₁.1 fun z _ s => (List.suffix_cons _ _).trans s)
      have go₂ : Gone (1::x) v₂ := G₂ _ hS.and_facts.2.1
        (kill_wider kq K₁.2 fun z _ s => (List.suffix_cons _ _).trans s)
      obtain ⟨-,⟨w,E,F,mw⟩,-⟩ := f₁
      obtain ⟨l₅,hl⟩ := perm_last mw
      have a₈ := wks_perm (b := b) hl h₇
      have h₈ := a₈.good h₇
      rw [wks_append] at a₈ h₈
      have h₉ : MGood (.wk w (.conj E F) (ctrs c₂ (.and x v₁ v₂))) := wks_good h₈
      have ix : ∀ {y}, (MPT.and x p q).concl y ≠ none → Indep w y := fun m =>
        h₉.apart _ (live₆ m)
      have a₉ : ∀ c₂ : List Addr, MGood (.wk w (.conj E F) (ctrs c₂ (.and x v₁ v₂))) →
          Walk b (.wk w (.conj E F) (ctrs c₂ (.and x v₁ v₂)))
            (ctrs c₂ (.wk w (.conj E F) (.and x v₁ v₂))) := by
        intro c₂ h
        induction c₂ with
        | nil => exact .refl _
        | cons z c₂ i =>
          have a := Route.intoUn (b := b) (h.apart z h.wk.un_seq) h
          exact a.trans (i (a.good h).un).un
      have h₁₀ := ctrs_good ((a₉ c₂ h₉).good h₉)
      obtain ⟨v,kv,e,G,G'⟩ := clear_conj (b := b) E F h₁₀ k₁ k₂ go₁ go₂
      refine ⟨ctrs c₁ (wks l₅ (ctrs c₂ v)),ctrs_nrm (wks_nrm (ctrs_nrm kv)),
        a₇.trans (ctrs_walk c₁ (a₈.trans (wks_walk l₅ ((a₉ c₂ h₉).trans (ctrs_walk c₂ e))))),
        fun y m Ky => ?_⟩
      rw [gone_ctrs,gone_wks,gone_ctrs]
      by_cases n : y = x
      · subst y; exact G
      · obtain ⟨s₁,s₂⟩ := side n m Ky
        exact G' y (ix m).2 s₁ s₂
    · refine ⟨ctrs c₁ (wks l₁ (ctrs c₂ (.and x v₁ v₂))),
        ctrs_nrm (wks_nrm (ctrs_nrm (.and k₁ k₂))),a₇,fun y m Ky => ?_⟩
      rw [gone_ctrs,gone_wks,gone_ctrs]
      have n : y ≠ x := by rintro rfl; exact K Ky
      obtain ⟨s₁,s₂⟩ := side n m Ky
      exact ⟨(roots_indep hS.2 hS.and_self m (Ne.symm n)).2,s₁,s₂⟩

end PWS.LKStar.Weak.Marked.Slim
