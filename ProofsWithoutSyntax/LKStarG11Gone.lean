import ProofsWithoutSyntax.LKStarG11Slim

/-! # G11-b: a root without axioms or conjunctions above it is a weakening

`Gone y t`: no leg of an axiom and no conjunction of `t` is above `y`. Then `expose` moves the
weakenings above `y` together, so that `t` becomes a weakening of `y`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Slim

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Plain Nrm kill hat)

variable {b : Bool} {p q t u v : MPT} {x y z w : Addr} {A B C D E F : Formula}
  {r : URule} {f g : Addr → Prop} {n m : ℕ}

def Gone (y : Addr) : MPT → Prop
  | .ax a c _ => ¬ y <:+ a ∧ ¬ y <:+ c
  | .star => True
  | .wk _ _ p | .mark _ p | .un _ _ p => Gone y p
  | .and x p q => ¬ y <:+ x ∧ Gone y p ∧ Gone y q
  | .mix p q => Gone y p ∧ Gone y q

lemma Gone.up (s : y <:+ z) (h : Gone y t) : Gone z t := by
  induction t with
  | ax => exact ⟨fun e => h.1 (s.trans e),fun e => h.2 (s.trans e)⟩
  | star => trivial
  | wk _ _ _ i | mark _ _ i | un _ _ _ i => exact i h
  | and _ _ _ i j => exact ⟨fun e => h.1 (s.trans e),i h.2.1,j h.2.2⟩
  | mix _ _ i j => exact ⟨i h.1,j h.2⟩

lemma gone_kill : Gone y (kill f p) ↔ Gone y p := by
  induction p with
  | ax a c n => simp only [kill]; split_ifs <;> simp [dax,Gone]
  | star | mark => rfl
  | wk _ _ _ i | un _ _ _ i => exact i
  | and _ _ _ i j => simp only [kill,Gone,i,j]
  | mix _ _ i j => simp only [kill,Gone,i,j]

lemma gone_of_absent (h : ∀ z, p.Occurs z → ¬ y <:+ z) : Gone y p := by
  induction p with
  | ax a c n => exact ⟨h a (by simp [MPT.Occurs]),h c (by simp [MPT.Occurs])⟩
  | star => trivial
  | wk x A p i => exact i fun z k => h z (by simp [MPT.Occurs,k])
  | mark x p i => exact i fun z k => h z (by simp [MPT.Occurs,k])
  | un r x p i => exact i fun z k => h z (by simp [MPT.Occurs,k])
  | and x p q i j =>
    exact ⟨h x (by simp [MPT.Occurs]),i fun z k => h z (by simp [MPT.Occurs,k]),
      j fun z k => h z (by simp [MPT.Occurs,k])⟩
  | mix p q i j =>
    exact ⟨i fun z k => h z (by simp [MPT.Occurs,k]),j fun z k => h z (by simp [MPT.Occurs,k])⟩

/-- No axiom has a leg above a root that is gone. -/
lemma kill_gone (k : Nrm p) (h : Gone y p) : kill (y <:+ ·) p = p := by
  induction k with
  | ax => simp [kill,h.1,h.2]
  | dax => rfl
  | wk _ i | un _ i => simp only [kill]; rw [i h]
  | and _ _ i j => simp only [kill]; rw [i h.2.1,j h.2.2]

lemma nrm_plain (k : Nrm p) : Plain p := by
  induction k with
  | ax | dax => exact ⟨trivial,rfl⟩
  | wk _ i | un _ i => exact i
  | and _ _ i j => exact ⟨⟨i.1,j.1⟩,by simp [mMixes,i.2,j.2]⟩

def size : MPT → ℕ
  | .ax .. | .star => 0
  | .wk _ _ p | .mark _ p | .un _ _ p => size p + 1
  | .and _ p q | .mix p q => size p + size q + 1

lemma concl_wk_self : (MPT.wk x A p).concl x = some A := by simp [MPT.concl,addRoot]
lemma concl_wk_ne (e : y ≠ x) : (MPT.wk x A p).concl y = p.concl y := by
  simp [MPT.concl,addRoot,e]

/-- The weakenings above a root that is gone are moved together. -/
theorem expose (k : Nrm t) (h : MGood t) (m : t.concl y ≠ none) (d : Gone y t) :
    ∃ C v, Walk b t (.wk y C v) ∧ Nrm v ∧ size v < size t ∧ ∀ z, Gone z t → Gone z v := by
  induction N : size t using Nat.strong_induction_on generalizing t y with
  | _ N ih =>
  subst N
  cases k with
  | @ax a c n =>
    simp only [MPT.concl,axOp] at m
    split_ifs at m with e e'
    · exact (d.1 (e ▸ List.suffix_refl _)).elim
    · exact (d.2 (e' ▸ List.suffix_refl _)).elim
    · exact (m rfl).elim
  | @dax a c n =>
    simp only [dax,MPT.concl,axOp] at m
    split_ifs at m with e e'
    · exact (d.1 (e ▸ List.suffix_refl _)).elim
    · exact (d.2 (e' ▸ List.suffix_refl _)).elim
    · exact (m rfl).elim
  | @wk x A p k =>
    by_cases e : y = x
    · subst y; exact ⟨A,p,.refl _,k,by simp [size],fun _ g => g⟩
    rw [concl_wk_ne e] at m
    obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.wk m d rfl
    have a' := a.wk (x := x) (A := A)
    exact ⟨C,_,a'.trans (.rule .ww (a'.good h)),kv.wk,by simp [size]; omega,g⟩
  | @and x p q k l =>
    have n : y ≠ x := by rintro rfl; exact d.1 (List.suffix_refl _)
    have ind := roots_indep h.2 h.and_self m (Ne.symm n)
    rw [and_concl_of_ne n (ind.symm.ne_cons 0) (ind.symm.ne_cons 1)] at m
    by_cases c : p.concl y = none
    · have c' : q.concl y ≠ none := by simpa [c] using m
      obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp only [size]; omega) l h.and.2 c' d.2.2 rfl
      have a' := a.andR (x := x) (t := p)
      exact ⟨C,_,a'.trans (.rule (.wandR (ind.symm.ne_cons 1)) (a'.good h)),k.and kv,
        by simp only [size]; omega,fun z e => ⟨e.1,e.2.1,g z e.2.2⟩⟩
    · obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp only [size]; omega) k h.and.1 c d.2.1 rfl
      have a' := a.andL (x := x) (t := q)
      exact ⟨C,_,a'.trans (.rule (.wandL (ind.symm.ne_cons 0)) (a'.good h)),kv.and l,
        by simp [size]; omega,fun z e => ⟨e.1,g z e.2.1,e.2.2⟩⟩
  | @un r x p k =>
    by_cases n : y = x
    · subst y
      have inp (i : ℕ) (hi : i ∈ r.digits) : p.concl (i::x) ≠ none :=
        URule.input_ne_none h.1.2.1 (List.mem_map.mpr ⟨i,hi,rfl⟩)
      have go (i : ℕ) : Gone (i::x) p := Gone.up (List.suffix_cons _ _) d
      cases r with
      | or₀ B =>
        obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un (inp 0 (by simp [URule.digits]))
          (go 0) rfl
        have a' := a.un (r := .or₀ B) (x := x)
        exact ⟨_,_,a'.trans (.rule .o3c (a'.good h)),kv,by simp [size]; omega,g⟩
      | or₁ B =>
        obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un (inp 1 (by simp [URule.digits]))
          (go 1) rfl
        have a' := a.un (r := .or₁ B) (x := x)
        exact ⟨_,_,a'.trans (.rule .o3d (a'.good h)),kv,by simp [size]; omega,g⟩
      | or₂ =>
        obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un (inp 0 (by simp [URule.digits]))
          (go 0) rfl
        have m₁ : v.concl (1::x) ≠ none := by
          have := inp 1 (by simp [URule.digits])
          rwa [a.concl,concl_wk_ne (by simp)] at this
        obtain ⟨C',v',a₁,kv',s',g'⟩ := ih _ (by simp [size]; omega) kv (a.good h.un).wk m₁
          (g _ (go 1)) rfl
        have a' := (a.trans a₁.wk).un (r := .or₂) (x := x)
        have h' := a'.good h
        have e := a'.trans (.rule .o3a h')
        exact ⟨_,_,e.trans (.rule .o3d (e.good h)),kv',by simp [size]; omega,
          fun z e => g' z (g z e)⟩
      | ctr =>
        obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un (inp 2 (by simp [URule.digits]))
          (go 2) rfl
        have m₁ : v.concl (3::x) ≠ none := by
          have := inp 3 (by simp [URule.digits])
          rwa [a.concl,concl_wk_ne (by simp)] at this
        obtain ⟨C',v',a₁,kv',s',g'⟩ := ih _ (by simp [size]; omega) kv (a.good h.un).wk m₁
          (g _ (go 3)) rfl
        have a' := (a.trans a₁.wk).un (r := .ctr) (x := x)
        have h' := a'.good h
        obtain ⟨D,i,j,-⟩ := ctr_seq_ne_none h'.1.2.1
        rw [concl_wk_self] at i
        rw [concl_wk_ne (by simp),concl_wk_self] at j
        cases i; cases j
        exact ⟨_,_,a'.trans (double_wk h'),kv',by simp [size]; omega,fun z e => g' z (g z e)⟩
    · have ind := roots_indep h.2 h.un_seq m (Ne.symm n)
      have o := ind.symm.not_mem_inputs r
      have m' : p.concl y ≠ none := by
        simpa only [MPT.concl,unOp_of_ne _ _ n o] using m
      obtain ⟨C,v,a,kv,s,g⟩ := ih _ (by simp [size]) k h.un m' d rfl
      have a' := a.un (r := r) (x := x)
      exact ⟨C,_,a'.trans (.rule (.wun o) (a'.good h)),kv.un,by simp [size]; omega,g⟩

/-- A leg of an axiom or a conjunction. -/
def Hot (z : Addr) : MPT → Prop
  | .ax a c _ => z = a ∨ z = c
  | .star => False
  | .wk _ _ p | .mark _ p | .un _ _ p => Hot z p
  | .and x p q => z = x ∨ Hot z p ∨ Hot z q
  | .mix p q => Hot z p ∨ Hot z q

lemma Hot.occurs (h : Hot z p) : p.Occurs z := by
  induction p with
  | star => exact h
  | ax => exact h
  | wk _ _ _ i | un _ _ _ i => exact .inr (i h)
  | mark _ _ i => exact i h
  | and _ _ _ i j =>
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (i h))
    · exact .inr (.inr (j h))
  | mix _ _ i j => exact h.imp i j

lemma gone_iff : Gone y p ↔ ∀ z, Hot z p → ¬ y <:+ z := by
  induction p with
  | star => simp [Gone,Hot]
  | ax => simp [Gone,Hot]
  | wk _ _ _ i | mark _ _ i | un _ _ _ i => exact i
  | and _ _ _ i j => simp [Gone,Hot,i,j,or_imp,forall_and]
  | mix _ _ i j => simp [Gone,Hot,i,j,or_imp,forall_and]

lemma gone_inputs (h : MGood (.un r x p)) (k : ∀ i ∈ Inputs r x, Gone i p) : Gone x p := by
  rw [gone_iff]
  intro z o s
  obtain ⟨i,m,e⟩ := (Small.above_inputs h o.occurs).mp s
  exact gone_iff.mp (k i m) z o e

end PWS.LKStar.Weak.Marked.Slim
