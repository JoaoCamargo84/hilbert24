import ProofsWithoutSyntax.LKStarG11NoM3

/-! # G11-b: a weakened copy of a provable sequent

`wks l t` weakens the roots listed in `l`. If the listed roots contain the conclusion of an
ordinary proof `ρ`, a dead axiom beside them can exchange its two legs for weakenings
(`supply`). No rule M3 or M6 is used here. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Slim

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Plain Nrm kill hat growD growD_good)

variable {b : Bool} {p q s t u v ρ : MPT} {x y z w a c : Addr} {A B C D E F : Formula}
  {r : URule} {f g : Addr → Prop} {n m : ℕ} {l k j : List (Addr × Formula)} {i : List Addr}

/-! ## Stacks -/

def wks : List (Addr × Formula) → MPT → MPT
  | [], t => t
  | e::l, t => .wk e.1 e.2 (wks l t)

lemma wks_append : wks (l ++ k) t = wks l (wks k t) := by
  induction l <;> simp_all [wks]

lemma wks_plug (l : List (Addr × Formula)) : ∃ C : Context, ∀ t, wks l t = C.plug t := by
  induction l with
  | nil => exact ⟨.hole,fun _ => rfl⟩
  | cons e l i => obtain ⟨C,h⟩ := i; exact ⟨.wk e.1 e.2 C,fun t => by simp [wks,h,Context.plug]⟩

lemma wks_walk (l) (e : Walk b p q) : Walk b (wks l p) (wks l q) := by
  obtain ⟨C,h⟩ := wks_plug l; rw [h,h]; exact e.ctx C

lemma wks_good (h : MGood (wks l t)) : MGood t := by
  obtain ⟨C,e⟩ := wks_plug l; rw [e] at h; exact Context.good h

lemma wks_perm (e : l.Perm k) (h : MGood (wks l t)) : Walk b (wks l t) (wks k t) := by
  induction e with
  | nil => exact .refl _
  | cons _ _ i => exact (i h.wk).wk
  | swap => exact .rule .ww h
  | trans _ _ i j => exact (i h).trans (j ((i h).good h))

lemma wks_nrm (k : Nrm t) : Nrm (wks l t) := by
  induction l with
  | nil => exact k
  | cons _ _ i => exact .wk i

lemma gone_wks : Gone y (wks l t) ↔ Gone y t := by
  induction l with
  | nil => rfl
  | cons _ _ i => exact i

/-- The conclusion of a good stack. -/
lemma wks_mem (h : MGood (wks l t)) (m : (x,A) ∈ l) : (wks l t).concl x = some A := by
  induction l with
  | nil => simp at m
  | cons e l i =>
    rcases List.mem_cons.mp m with rfl | m
    · exact concl_wk_self
    · have k := i h.wk m
      have n : x ≠ e.1 := by rintro rfl; exact absurd h.1.2 (by rw [k]; simp)
      exact (concl_wk_ne n).trans k

lemma wks_base (h : MGood (wks l t)) (m : t.concl x ≠ none) : (wks l t).concl x = t.concl x := by
  induction l with
  | nil => rfl
  | cons e l i =>
    have k := i h.wk
    have n : x ≠ e.1 := by rintro rfl; exact absurd h.1.2 (by rw [k]; exact m)
    exact (concl_wk_ne n).trans k

lemma wks_cases (m : (wks l t).concl x = some A) : (x,A) ∈ l ∨ t.concl x = some A := by
  induction l with
  | nil => exact .inr m
  | cons e l i =>
    by_cases n : x = e.1
    · subst n; rw [wks,concl_wk_self] at m; cases m; exact .inl (by simp)
    · rw [wks,concl_wk_ne n] at m
      exact (i m).imp_left (List.mem_cons_of_mem _)

lemma wks_fresh (h : MGood (wks l t)) (m : (x,A) ∈ l) : t.concl x = none := by
  induction l with
  | nil => simp at m
  | cons e l i =>
    rcases List.mem_cons.mp m with rfl | m
    · by_contra k
      exact k ((wks_base h.wk k).symm.trans h.1.2)
    · exact i h.wk m

/-- A listed root and a root of the proof are incomparable. -/
lemma wks_indep (h : MGood (wks l t)) (m : (x,A) ∈ l) (k : t.concl y ≠ none) : Indep x y := by
  refine roots_indep h.2 (by rw [wks_mem h m]; simp) (by rwa [wks_base h k]) ?_
  rintro rfl
  exact k (wks_fresh h m)

/-! ## Stacks pass rules -/

lemma wks_un (h : MGood (wks l (.un r x t))) :
    Walk b (wks l (.un r x t)) (.un r x (wks l t)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i h.wk).wk (x := e.1) (A := e.2)
    have k : (wks l (.un r x t)).concl x ≠ none := by
      rw [wks_base h.wk (wks_good h.wk).un_seq]; exact (wks_good h.wk).un_seq
    exact a.trans (Route.intoUn (h.apart x k) (a.good h))

lemma wks_mark (h : MGood (wks l (.mark x t))) :
    Walk b (wks l (.mark x t)) (.mark x (wks l t)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i h.wk).wk (x := e.1) (A := e.2)
    have k : (wks l (.mark x t)).concl x ≠ none := by
      have k : (MPT.mark x t).concl x ≠ none := (wks_good h.wk).1.2
      rw [wks_base h.wk k]; exact k
    exact a.trans (Route.intoMark (h.apart x k).ne (a.good h))

lemma wks_andL (h : MGood (wks l (.and x p q))) :
    Walk b (wks l (.and x p q)) (.and x (wks l p) q) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i h.wk).wk (x := e.1) (A := e.2)
    have k : (wks l (.and x p q)).concl x ≠ none := by
      rw [wks_base h.wk (wks_good h.wk).and_self]; exact (wks_good h.wk).and_self
    exact a.trans (Route.intoL (h.apart x k) (a.good h))

lemma wks_andR (h : MGood (wks l (.and x p q))) :
    Walk b (wks l (.and x p q)) (.and x p (wks l q)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := (i h.wk).wk (x := e.1) (A := e.2)
    have k : (wks l (.and x p q)).concl x ≠ none := by
      rw [wks_base h.wk (wks_good h.wk).and_self]; exact (wks_good h.wk).and_self
    exact a.trans (Route.intoR (h.apart x k) (a.good h))

/-- Each listed weakening goes to one premise. -/
lemma wks_split (P : Addr × Formula → Bool) (h : MGood (wks l (.and x p q))) :
    Walk b (wks l (.and x p q)) (.and x (wks (l.filter P) p) (wks (l.filter (!P ·)) q)) := by
  have a := wks_perm (b := b) (List.filter_append_perm P l).symm h
  have h₁ := a.good h
  rw [wks_append] at a h₁
  have a₂ := wks_walk (l.filter P) (wks_andR (b := b) (wks_good h₁))
  exact a.trans (a₂.trans (wks_andL (a₂.good h₁)))

/-- Weakenings leave a unary rule. -/
lemma wks_out {l : List (Addr × Formula)} (n : ∀ e ∈ l, e.1 ∉ Inputs r x)
    (h : MGood (.un r x (wks l t))) : Walk b (.un r x (wks l t)) (wks l (.un r x t)) := by
  induction l with
  | nil => exact .refl _
  | cons e l i =>
    have a := Walk.rule (b := b) (.wun (n e (by simp))) h
    exact a.trans (i (fun e m => n e (by simp [m])) (a.good h).wk).wk

/-! ## Ordinary proofs of a listed sequent -/

/-- A proof without marks, Mix and `∗`. -/
inductive Clean : MPT → Prop where
  | ax {a c : Addr} {n : ℕ} : Clean (.ax a c n)
  | wk {x : Addr} {A : Formula} {p : MPT} : Clean p → Clean (.wk x A p)
  | un {r : URule} {x : Addr} {p : MPT} : Clean p → Clean (.un r x p)
  | and {x : Addr} {p q : MPT} : Clean p → Clean q → Clean (.and x p q)

/-- The conclusion of `ρ` is listed. -/
def Listed (ρ : MPT) (l : List (Addr × Formula)) : Prop :=
  ∀ z B, ρ.concl z = some B → (z,B) ∈ l

lemma double_wk_good (h : MGood (.wk x A t)) (k : contractible A = true) :
    MGood (.un .ctr x (.wk (2::x) A (.wk (3::x) A t))) := by
  have n₂ := apart_none (h.apart.down 2)
  have n₃ := apart_none (h.apart.down 3)
  refine h.build ⟨⟨⟨h.wk.1,n₃⟩,by simp [MPT.concl,addRoot,n₂]⟩,
    by simp [URule.seq,MPT.concl,addRoot,k],by simp [MPT.concl,addRoot,h.1.2]⟩ ?_
  funext y
  by_cases e : y = x
  · simp [MPT.concl,addRoot,e,URule.seq,k]
  by_cases f : y = 2::x
  · simp [MPT.concl,unOp,URule.digits,f,addRoot,n₂]
  by_cases g : y = 3::x
  · simp [MPT.concl,unOp,URule.digits,g,addRoot,n₃]
  simp [MPT.concl,unOp,URule.digits,addRoot,e,f,g]

/-- A weakening is a contraction of two weakenings. -/
lemma halve (h : MGood (.wk x A t)) (k : contractible A = true) :
    Walk b (.wk x A t) (.un .ctr x (.wk (2::x) A (.wk (3::x) A t))) :=
  (double_wk (double_wk_good h k)).symm

lemma or_good (h : MGood (.wk x (.disj A B) t)) : MGood (.un (.or₀ B) x (.wk (0::x) A t)) := by
  have n := apart_none (h.apart.down 0)
  refine h.build ⟨⟨h.wk.1,n⟩,by simp [URule.seq,MPT.concl,addRoot],
    by simp [MPT.concl,addRoot,h.1.2]⟩ ?_
  funext y
  by_cases e : y = 0::x
  · simp [MPT.concl,e,addRoot,unOp,URule.digits,n]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e]

lemma or_good' (h : MGood (.wk x (.disj A B) t)) : MGood (.un (.or₁ A) x (.wk (1::x) B t)) := by
  have n := apart_none (h.apart.down 1)
  refine h.build ⟨⟨h.wk.1,n⟩,by simp [URule.seq,MPT.concl,addRoot],
    by simp [MPT.concl,addRoot,h.1.2]⟩ ?_
  funext y
  by_cases e : y = 1::x
  · simp [MPT.concl,e,addRoot,unOp,URule.digits,n]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e]

lemma nodup_wks (h : MGood (wks l t)) : (l.map Prod.fst).Nodup := by
  induction l with
  | nil => simp
  | cons e l i =>
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨fun m => ?_,i h.wk⟩
    obtain ⟨⟨x,A⟩,m,rfl⟩ := List.mem_map.mp m
    exact absurd h.1.2 (by rw [wks_mem h.wk m]; simp)

lemma perm_last (m : (x,A) ∈ l) : ∃ k, l.Perm (k ++ [(x,A)]) :=
  ⟨l.erase (x,A),(List.perm_cons_erase m).trans (List.perm_append_singleton _ _).symm⟩

/-- **A dead axiom beside a listed provable sequent gives its legs away.** -/
theorem supply (o : Clean ρ) (hρ : MGood ρ) (d : Listed ρ l) (h : MGood (wks l (dax a c n))) :
    ∃ v, Nrm v ∧ Walk b (wks l (dax a c n)) (.wk a (.lit n false) (.wk c (.lit n true) v)) := by
  induction o generalizing l a c n with
  | @ax u w m =>
    have uw : u ≠ w := hρ.1
    have mu := d u (.lit m false) (by simp [MPT.concl,axOp])
    have mw := d w (.lit m true) (by simp [MPT.concl,axOp,uw.symm])
    obtain ⟨k,hk⟩ := perm_last mw
    have mu' : (u,Formula.lit m false) ∈ k := by
      have := hk.subset mu
      simpa [uw] using this
    obtain ⟨j,hj⟩ := perm_last mu'
    have hp : l.Perm (j ++ [(u,.lit m false),(w,.lit m true)]) := by
      refine hk.trans ((hj.append_right _).trans ?_)
      simp
    have a₁ := wks_perm (b := b) hp h
    have h₁ := a₁.good h
    rw [wks_append] at a₁ h₁
    have a₂ := wks_walk j (Walk.rule (b := b) .exch (wks_good h₁))
    have h₂ := a₂.good h₁
    refine ⟨wks j (dax u w m),wks_nrm .dax,a₁.trans (a₂.trans ?_)⟩
    have e : (j ++ [(a,Formula.lit n false),(c,.lit n true)]).Perm
        ((a,.lit n false)::(c,.lit n true)::j) := by
      exact List.perm_append_comm
    have a₃ := wks_perm (b := b) e (t := dax u w m) (by rw [wks_append]; exact h₂)
    rw [wks_append] at a₃
    exact a₃
  | @wk x A p o i =>
    refine i hρ.wk (fun z B m => d z B ?_) h
    rwa [concl_wk_ne (by rintro rfl; rw [hρ.1.2] at m; cases m)]
  | @un r x p o i =>
    -- the formula at `x` is taken apart as in `ρ`
    obtain ⟨X,hX⟩ := Option.ne_none_iff_exists'.mp hρ.un_seq
    obtain ⟨k,hk⟩ := perm_last (d x X hX)
    have a₁ := wks_perm (b := b) hk h
    have h₁ := a₁.good h
    rw [wks_append] at a₁ h₁
    have other {z B} (m : p.concl z = some B) (q : z ∉ Inputs r x) : (z,B) ∈ k := by
      have nx : z ≠ x := by rintro rfl; rw [hρ.1.2.2] at m; cases m
      have e := hk.subset (d z B (by simpa only [MPT.concl,unOp_of_ne _ _ nx q] using m))
      simpa [nx] using e
    have ix : ∀ z, (dax a c n).concl z ≠ none → Indep x z := fun z hz =>
      wks_indep (l := [(x,X)]) (wks_good h₁) (List.mem_singleton.mpr rfl) hz
    have ia := ix a (by simp [dax,MPT.concl,axOp])
    have ic := ix c (by
      have : a ≠ c := (wks_good h).1.1
      simp [dax,MPT.concl,axOp,this.symm])
    have finish {j : List (Addr × Formula)}
        (e : Walk b (wks l (dax a c n)) (.un r x (wks j (dax a c n)))) (dj : Listed p j) :
        ∃ v, Nrm v ∧ Walk b (wks l (dax a c n))
          (.wk a (.lit n false) (.wk c (.lit n true) v)) := by
      have g := e.good h
      obtain ⟨v,kv,q⟩ := i hρ.un dj g.un
      have e₂ := e.trans q.un
      have e₃ := wks_out (b := b) (l := [(a,Formula.lit n false),(c,.lit n true)]) (r := r) (x := x)
        (t := v) (by
          intro e m
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m
          rcases m with rfl | rfl
          · exact ia.symm.not_mem_inputs r
          · exact ic.symm.not_mem_inputs r) (e₂.good h)
      exact ⟨_,kv.un,e₂.trans e₃⟩
    have pass {j : List (Addr × Formula)}
        (e : Walk b (.wk x X (dax a c n)) (.un r x (wks j (dax a c n)))) :
        Walk b (wks l (dax a c n)) (.un r x (wks (k ++ j) (dax a c n))) := by
      have a₂ := wks_walk k e
      have h₂ := a₂.good h₁
      rw [wks_append]
      exact a₁.trans (a₂.trans (wks_un h₂))
    have hw : MGood (.wk x X (dax a c n)) := wks_good h₁
    cases r with
    | or₀ B =>
      obtain ⟨A,hA⟩ := Option.ne_none_iff_exists'.mp
        (URule.input_ne_none hρ.1.2.1 (z := 0::x) (by simp [URule.digits]))
      have e : X = .disj A B := by
        simpa [MPT.concl,URule.seq,hA] using hX.symm
      subst e
      refine finish (pass (j := [(0::x,A)]) (Walk.rule .o3c (or_good hw)).symm) ?_
      intro z C m
      by_cases q : z = 0::x
      · subst q; rw [hA] at m; cases m; simp
      · exact List.mem_append_left _ (other m (by simpa [Inputs,URule.digits] using q))
    | or₁ A =>
      obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp
        (URule.input_ne_none hρ.1.2.1 (z := 1::x) (by simp [URule.digits]))
      have e : X = .disj A B := by
        simpa [MPT.concl,URule.seq,hB] using hX.symm
      subst e
      refine finish (pass (j := [(1::x,B)]) (Walk.rule .o3d (or_good' hw)).symm) ?_
      intro z C m
      by_cases q : z = 1::x
      · subst q; rw [hB] at m; cases m; simp
      · exact List.mem_append_left _ (other m (by simpa [Inputs,URule.digits] using q))
    | or₂ =>
      obtain ⟨A,hA⟩ := Option.ne_none_iff_exists'.mp
        (URule.input_ne_none hρ.1.2.1 (z := 0::x) (by simp [URule.digits]))
      obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp
        (URule.input_ne_none hρ.1.2.1 (z := 1::x) (by simp [URule.digits]))
      have e : X = .disj A B := by
        simpa [MPT.concl,URule.seq,hA,hB] using hX.symm
      subst e
      refine finish (pass (j := [(1::x,B),(0::x,A)]) (Route.fillBoth hw)) ?_
      intro z C m
      by_cases q : z = 0::x
      · subst q; rw [hA] at m; cases m; simp
      by_cases q' : z = 1::x
      · subst q'; rw [hB] at m; cases m; simp
      · exact List.mem_append_left _ (other m (by simp [Inputs,URule.digits,q,q']))
    | ctr =>
      obtain ⟨A,h₂',h₃',kA⟩ := ctr_seq_ne_none hρ.1.2.1
      have e : X = A := by
        have := ctr_seq_eq h₂' h₃' kA
        simpa [MPT.concl,this] using hX.symm
      subst e
      refine finish (pass (j := [(2::x,X),(3::x,X)]) (halve hw kA)) ?_
      intro z C m
      by_cases q : z = 2::x
      · subst q; rw [h₂'] at m; cases m; simp
      by_cases q' : z = 3::x
      · subst q'; rw [h₃'] at m; cases m; simp
      · exact List.mem_append_left _ (other m (by simp [Inputs,URule.digits,q,q']))
  | @and x p q o o' i i' =>
    obtain ⟨A,hA⟩ := Option.ne_none_iff_exists'.mp hρ.and_facts.1
    obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp hρ.and_facts.2.1
    have hX : (MPT.and x p q).concl x = some (.conj A B) := by
      simp [MPT.concl,andOp_self,andSeq,hA,hB,andV]
    obtain ⟨k,hk⟩ := perm_last (d x _ hX)
    have a₁ := wks_perm (b := b) hk h
    have h₁ := a₁.good h
    rw [wks_append] at a₁ h₁
    have hw : MGood (.wk x (.conj A B) (dax a c n)) := wks_good h₁
    have ac : a ≠ c := (wks_good h).1.1
    have ix : ∀ z, (dax a c n).concl z ≠ none → Indep x z := fun z hz => hw.apart z hz
    have ia := ix a (by simp [dax,MPT.concl,axOp])
    have ic := ix c (by simp [dax,MPT.concl,axOp,ac.symm])
    -- two copies of the dead axiom, one for each premise
    have e₁ := (walk_growD (b₀ := b) hw.wk).symm.wk (x := x) (A := .conj A B)
    have g₁ := e₁.good hw
    have e₂ := Route.intoUn (b := b) ia g₁
    have g₂ := e₂.good g₁
    have e₃ := (Route.intoUn (b := b) ic g₂.un).un (r := .ctr) (x := a)
    have g₃ := e₃.good g₂
    have e₄ := ((Route.undrop (b := b) g₃.un.un).un (r := .ctr) (x := c)).un (r := .ctr) (x := a)
    have e₅ := e₁.trans (e₂.trans (e₃.trans e₄))
    have a₂ := wks_walk k e₅
    have h₂ := a₂.good h₁
    have a₃ := wks_un (b := b) h₂
    have h₃ := a₃.good h₂
    have a₄ := (wks_un (b := b) h₃.un).un (r := .ctr) (x := a)
    have h₄ := a₄.good h₃
    have a₅ := ((wks_split (b := b) (fun e => (p.concl e.1).isSome) h₄.un.un).un (r := .ctr)
      (x := c)).un (r := .ctr) (x := a)
    have h₅ := a₅.good h₄
    have all := a₁.trans (a₂.trans (a₃.trans (a₄.trans a₅)))
    have side {z C} (m : (MPT.and x p q).concl z = some C) (nx : z ≠ x) : (z,C) ∈ k := by
      simpa [nx] using hk.subset (d z C m)
    have L : Listed p (k.filter (fun e => (p.concl e.1).isSome) ++ [(0::x,A)]) := by
      intro z C m
      rcases Small.rootsL hρ (by rw [m]; simp : p.concl z ≠ none) with rfl | ⟨n₁,-⟩
      · rw [hA] at m; cases m; simp
      · have nx : z ≠ x := by rintro rfl; rw [hρ.1.2.2.2.2.1] at m; cases m
        have n₀ : z ≠ 0::x ∨ z = 0::x := ne_or_eq _ _
        rcases n₀ with n₀ | rfl
        · refine List.mem_append_left _ (List.mem_filter.mpr ⟨side ?_ nx,by simp [m]⟩)
          rw [and_concl_of_ne nx n₀ n₁,m]; rfl
        · rw [hA] at m; cases m; simp
    have R : Listed q (k.filter (fun e => !(p.concl e.1).isSome) ++ [(1::x,B)]) := by
      intro z C m
      rcases Small.rootsR hρ (by rw [m]; simp : q.concl z ≠ none) with rfl | ⟨n₀,-⟩
      · rw [hB] at m; cases m; simp
      · have nx : z ≠ x := by rintro rfl; rw [hρ.1.2.2.2.2.2.1] at m; cases m
        rcases ne_or_eq z (1::x) with n₁ | rfl
        · have pn := (hρ.1.2.2.2.2.2.2 z).resolve_right (by simp [m])
          refine List.mem_append_left _ (List.mem_filter.mpr ⟨side ?_ nx,by simp [pn]⟩)
          rw [and_concl_of_ne nx n₀ n₁,pn,m]; rfl
        · rw [hB] at m; cases m; simp
    obtain ⟨v₁,kv₁,b₁⟩ := i hρ.and.1 L (a := 2::a) (c := 2::c) (n := n) (by
      rw [wks_append]; exact h₅.un.un.and.1)
    obtain ⟨v₂,kv₂,b₂⟩ := i' hρ.and.2 R (a := 3::a) (c := 3::c) (n := n) (by
      rw [wks_append]; exact h₅.un.un.and.2)
    rw [wks_append] at b₁ b₂
    have a₆ := (((b₁.andL (x := x)).trans (b₂.andR (x := x))).un (r := .ctr) (x := c)).un
      (r := .ctr) (x := a)
    have h₆ := a₆.good h₅
    have ne {z : Addr} {i j : ℕ} (e : Indep x z) : j::z ≠ i::x :=
      fun f => e.ne (List.cons.inj f).2.symm
    have c₁ := Walk.rule (b := b) (.wandL (ne ia)) h₆.un.un
    have g₁' := c₁.good h₆.un.un
    have c₂ := (Walk.rule (b := b) (.wandL (ne ic)) g₁'.wk).wk (x := 2::a) (A := .lit n false)
    have g₂' := c₂.good g₁'
    have c₃ := ((Walk.rule (b := b) (.wandR (ne ia)) g₂'.wk.wk).wk (x := 2::c)
      (A := .lit n true)).wk (x := 2::a) (A := .lit n false)
    have g₃' := c₃.good g₂'
    have c₄ := (((Walk.rule (b := b) (.wandR (ne ic)) g₃'.wk.wk.wk).wk (x := 3::a)
      (A := .lit n false)).wk (x := 2::c) (A := .lit n true)).wk (x := 2::a) (A := .lit n false)
    have g₄' := c₄.good g₃'
    have c₅ := wks_perm (b := b) (l := [(2::a,Formula.lit n false),(2::c,.lit n true),
      (3::a,.lit n false),(3::c,.lit n true)]) (k := [(2::c,.lit n true),(3::c,.lit n true),
      (2::a,.lit n false),(3::a,.lit n false)]) (t := .and x v₁ v₂) (by
        refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)
        exact (List.perm_append_comm (l₁ := [_,_]) (l₂ := [_]))) g₄'
    have a₇ := ((c₁.trans (c₂.trans (c₃.trans (c₄.trans c₅)))).un (r := .ctr) (x := c)).un
      (r := .ctr) (x := a)
    have h₇ := a₇.good h₆
    have a₈ := (double_wk (b := b) h₇.un).un (r := .ctr) (x := a)
    have h₈ := a₈.good h₇
    have c₆ := wks_perm (b := b) (l := [(c,Formula.lit n true),(2::a,.lit n false),
      (3::a,.lit n false)]) (k := [(2::a,.lit n false),(3::a,.lit n false),(c,.lit n true)])
      (t := .and x v₁ v₂) (List.perm_append_comm (l₁ := [_]) (l₂ := [_,_])) h₈.un
    have a₉ := c₆.un (r := .ctr) (x := a)
    have h₉ := a₉.good h₈
    exact ⟨_,kv₁.and kv₂,all.trans (a₆.trans (a₇.trans (a₈.trans (a₉.trans (double_wk h₉)))))⟩

end PWS.LKStar.Weak.Marked.Slim
