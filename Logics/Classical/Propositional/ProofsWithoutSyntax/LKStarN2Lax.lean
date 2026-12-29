import ProofsWithoutSyntax.LKStarN2Facts

/-! # G5n2: full cliques through single rules

How `HasClq` moves through one rule of a well-formed tree, for an arbitrary labelling.
These are the local steps of Lemma T used in cases R and C of Lemma N2.

* At a root that the rule does not touch, the drawing is unchanged
  (`hasClq_un_other`, `hasClq_wk_iff`, `hasClq_andL_iff`, `hasClq_andR_iff`,
  `hasClq_mixL_iff`, `hasClq_mixR_iff`).
* A rule of `∨` type or `∧` moves a clique of a premise one level up the path
  (`hasClq_or₀`, `hasClq_or₁`, `hasClq_or₂L`, `hasClq_or₂R`, `hasClq_andL_prin`,
  `hasClq_andR_prin`). Contraction keeps the path (`hasClq_ctrL`, `hasClq_ctrR`).
* Conversely, a clique over a contraction lies in one copy (`hasClq_ctr_split`), and a
  clique over a whole conjunction splits into its two conjuncts (`hasClq_and_split`).
* `Deep t F n`: a full clique over `F` at a position of depth at most `n` in a root
  formula. `deep_un`, `deep_andL`, `deep_andR`, `deep_mixL`, `deep_mixR`, `deep_wk` push it
  through one rule at the cost of at most one level.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι : Type} {t P Q : FPT} {x z : Addr} {A B F F₀ F₁ : Formula} {r : URule} {c : Path}

/-! ## Unary rules -/

section Unary

variable {f : t.Wire → ι}

lemma hasClq_un_other (n : z ≠ x) (i : z ∉ r.digits.map (· :: x)) :
    HasClq (.un r x t) f z F c ↔ HasClq t f z F c := by
  unfold HasClq; rw [lemmaT_un_other n i]

lemma lax_input (hw : (FPT.un r x t).WF) {d : ℕ} (hd : d ∈ r.digits) :
    ∃ g, lax t f (d :: x) = some g :=
  Option.ne_none_iff_exists'.mp fun e =>
    URule.finput_ne_none hw.2.1 (mem_inputs.mpr ⟨d, hd, rfl⟩) ((lax_none hw.1).mp e)

lemma hasClq_or₀ (h : HasClq t f (0 :: x) F c) :
    HasClq (.un (.or₀ B) x t) f x F (false :: c) := by
  obtain ⟨g, K, e, k⟩ := h
  exact ⟨_, _, by simp [lax, unOp, URule.graph, e], k.forkL false Graph.empty⟩

lemma hasClq_or₁ (h : HasClq t f (1 :: x) F c) :
    HasClq (.un (.or₁ A) x t) f x F (true :: c) := by
  obtain ⟨g, K, e, k⟩ := h
  exact ⟨_, _, by simp [lax, unOp, URule.graph, e], k.forkR false Graph.empty⟩

lemma hasClq_or₂L (hw : (FPT.un .or₂ x t).WF) (h : HasClq t f (0 :: x) F c) :
    HasClq (.un .or₂ x t) f x F (false :: c) := by
  obtain ⟨g, K, e, k⟩ := h
  obtain ⟨g₁, e₁⟩ := lax_input (f := f) hw (d := 1) (by simp [URule.digits])
  exact ⟨_, _, by simp [lax, unOp, URule.graph, e, e₁], k.forkL false g₁⟩

lemma hasClq_or₂R (hw : (FPT.un .or₂ x t).WF) (h : HasClq t f (1 :: x) F c) :
    HasClq (.un .or₂ x t) f x F (true :: c) := by
  obtain ⟨g, K, e, k⟩ := h
  obtain ⟨g₀, e₀⟩ := lax_input (f := f) hw (d := 0) (by simp [URule.digits])
  exact ⟨_, _, by simp [lax, unOp, URule.graph, e, e₀], k.forkR false g₀⟩

lemma hasClq_ctrL (hw : (FPT.un .ctr x t).WF) (h : HasClq t f (2 :: x) F c) :
    HasClq (.un .ctr x t) f x F c := by
  obtain ⟨g, K, e, k⟩ := h
  obtain ⟨g₃, e₃⟩ := lax_input (f := f) hw (d := 3) (by simp [URule.digits])
  exact ⟨_, _, by simp [lax, unOp, URule.graph, e, e₃], k.mergeL g₃⟩

lemma hasClq_ctrR (hw : (FPT.un .ctr x t).WF) (h : HasClq t f (3 :: x) F c) :
    HasClq (.un .ctr x t) f x F c := by
  obtain ⟨g, K, e, k⟩ := h
  obtain ⟨g₂, e₂⟩ := lax_input (f := f) hw (d := 2) (by simp [URule.digits])
  exact ⟨_, _, by simp [lax, unOp, URule.graph, e, e₂], k.mergeR g₂⟩

/-- A clique over a contraction lies in one of its two copies. -/
lemma hasClq_ctr_split (h : FGood (.un .ctr x t)) (hf : Function.Injective f)
    (hc : HasClq (.un .ctr x t) f x F c) : HasClq t f (2 :: x) F c ∨ HasClq t f (3 :: x) F c := by
  obtain ⟨g, K, e, k⟩ := hc
  obtain ⟨g₂, e₂⟩ := lax_input (f := f) h.1 (d := 2) (by simp [URule.digits])
  obtain ⟨g₃, e₃⟩ := lax_input (f := f) h.1 (d := 3) (by simp [URule.digits])
  have e' : lax (.un .ctr x t) f x = some (merge g₂ g₃) := by
    simp [lax, unOp, URule.graph, e₂, e₃]
  rw [e'] at e
  cases e
  have ht := h.un
  rcases clique_merge k (closedAt ht hf e₂) (closedAt ht hf e₃)
    (fun u m => sepAt ht hf (by simp) e₂ e₃ m) with k' | k'
  · exact .inl ⟨_, _, e₂, k'⟩
  · exact .inr ⟨_, _, e₃, k'⟩

end Unary

/-! ## Weakening and marks -/

lemma hasClq_wk_iff {f : t.Wire → ι} (n : z ≠ x) :
    HasClq (.wk x A t) f z F c ↔ HasClq t f z F c := by
  unfold HasClq; simp only [lax, addRoot, n, ite_false]

lemma not_hasClq_wk {f : t.Wire → ι} : ¬ HasClq (.wk x A t) f x F c := by
  rintro ⟨g, K, e, k⟩
  simp only [lax, addRoot, ite_true, Option.some.injEq] at e
  subst e
  obtain ⟨u, -, m⟩ := k.exists_token
  simp [Graph.empty, Graph.support] at m

/-! ## Conjunction and Mix -/

section Binary

lemma concl_andL (hw : (FPT.and x P Q).WF) (hz : P.concl z ≠ none) (h0 : z ≠ 0 :: x) :
    (FPT.and x P Q).concl z = P.concl z := by
  obtain ⟨-, -, -, h1, hxp, -, hd⟩ := hw
  have zx : z ≠ x := by rintro rfl; exact hz hxp
  have z1 : z ≠ 1 :: x := by rintro rfl; exact hz ((hd _).resolve_right h1)
  obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp hz
  simp only [FPT.concl]; rw [andOp_of_ne _ _ _ zx h0 z1, hA]; rfl

lemma concl_andR (hw : (FPT.and x P Q).WF) (hz : Q.concl z ≠ none) (h1 : z ≠ 1 :: x) :
    (FPT.and x P Q).concl z = Q.concl z := by
  obtain ⟨-, -, h0, -, -, hxq, hd⟩ := hw
  have zx : z ≠ x := by rintro rfl; exact hz hxq
  have z0 : z ≠ 0 :: x := by rintro rfl; exact hz ((hd _).resolve_left h0)
  have pz : P.concl z = none := (hd z).resolve_right hz
  simp only [FPT.concl]; rw [andOp_of_ne _ _ _ zx z0 h1, pz]; rfl

lemma concl_mixL (hz : P.concl z ≠ none) : (FPT.mix P Q).concl z = P.concl z := by
  obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp hz
  simp [FPT.concl, mixOp, hA]

lemma concl_mixR (hw : (FPT.mix P Q).WF) (hz : Q.concl z ≠ none) :
    (FPT.mix P Q).concl z = Q.concl z := by
  have pz : P.concl z = none := (hw.2.2 z).resolve_right hz
  simp [FPT.concl, mixOp, pz]

variable {f : (FPT.and x P Q).Wire → ι}

lemma hasClq_andL_iff (hw : (FPT.and x P Q).WF) (hz : P.concl z ≠ none) (h0 : z ≠ 0 :: x) :
    HasClq (.and x P Q) f z F c ↔ HasClq P (f ∘ Sum.inl) z F c := by
  unfold HasClq; rw [lax_and_left hw hz h0]

lemma hasClq_andR_iff (hw : (FPT.and x P Q).WF) (hz : Q.concl z ≠ none) (h1 : z ≠ 1 :: x) :
    HasClq (.and x P Q) f z F c ↔ HasClq Q (f ∘ Sum.inr) z F c := by
  unfold HasClq; rw [lax_and_right hw hz h1]

lemma hasClq_andL_prin (hw : (FPT.and x P Q).WF) (h : HasClq P (f ∘ Sum.inl) (0 :: x) F c) :
    HasClq (.and x P Q) f x F (false :: c) := by
  obtain ⟨g, K, e, k⟩ := h
  obtain ⟨g₁, e₁⟩ := Option.ne_none_iff_exists'.mp
    (show lax Q (f ∘ Sum.inr) (1 :: x) ≠ none from
      fun n => hw.2.2.2.1 ((lax_none hw.2.1).mp n))
  exact ⟨_, _, by simp only [lax, andOp_self, andV, e, e₁], k.forkL true g₁⟩

lemma hasClq_andR_prin (hw : (FPT.and x P Q).WF) (h : HasClq Q (f ∘ Sum.inr) (1 :: x) F c) :
    HasClq (.and x P Q) f x F (true :: c) := by
  obtain ⟨g, K, e, k⟩ := h
  obtain ⟨g₀, e₀⟩ := Option.ne_none_iff_exists'.mp
    (show lax P (f ∘ Sum.inl) (0 :: x) ≠ none from
      fun n => hw.2.2.1 ((lax_none hw.1).mp n))
  exact ⟨_, _, by simp only [lax, andOp_self, andV, e, e₀], k.forkR true g₀⟩

/-- A clique over a whole conjunction splits into cliques over its two conjuncts. -/
lemma hasClq_and_split (h : FGood (.and x P Q)) (hf : Function.Injective f)
    (hc : HasClq (.and x P Q) f x (.conj F₀ F₁) []) :
    HasClq P (f ∘ Sum.inl) (0 :: x) F₀ [] ∧ HasClq Q (f ∘ Sum.inr) (1 :: x) F₁ [] := by
  obtain ⟨g, K, e, k⟩ := hc
  obtain ⟨g₀, e₀⟩ := Option.ne_none_iff_exists'.mp
    (show lax P (f ∘ Sum.inl) (0 :: x) ≠ none from
      fun n => h.1.2.2.1 ((lax_none h.1.1).mp n))
  obtain ⟨g₁, e₁⟩ := Option.ne_none_iff_exists'.mp
    (show lax Q (f ∘ Sum.inr) (1 :: x) ≠ none from
      fun n => h.1.2.2.2.1 ((lax_none h.1.2.1).mp n))
  have e' : lax (.and x P Q) f x = some (fork true g₀ g₁) := by
    simp only [lax, andOp_self, andV, e₀, e₁]
  rw [e'] at e
  cases e
  have hl := hf.comp (Sum.inl_injective (α := P.Wire) (β := Q.Wire))
  have hr := hf.comp (Sum.inr_injective (α := P.Wire) (β := Q.Wire))
  have sep : ∀ u, u ∈ g₀.support → u ∉ g₁.support := by
    intro u m₀ m₁
    obtain ⟨w₀, h₀⟩ := rangeAt h.and.1 hl e₀ m₀
    obtain ⟨w₁, h₁⟩ := rangeAt h.and.2 hr e₁ m₁
    cases hf (h₀.trans h₁.symm)
  obtain ⟨⟨K₀, k₀⟩, ⟨K₁, k₁⟩⟩ :=
    k.split (closedAt h.and.1 hl e₀) (closedAt h.and.2 hr e₁) sep
  exact ⟨⟨_, _, e₀, k₀⟩, ⟨_, _, e₁, k₁⟩⟩

end Binary

lemma hasClq_mixL_iff {f : (FPT.mix P Q).Wire → ι} (hw : (FPT.mix P Q).WF)
    (hz : P.concl z ≠ none) : HasClq (.mix P Q) f z F c ↔ HasClq P (f ∘ Sum.inl) z F c := by
  unfold HasClq; rw [lax_mix_left hw hz]

lemma hasClq_mixR_iff {f : (FPT.mix P Q).Wire → ι} (hw : (FPT.mix P Q).WF)
    (hz : Q.concl z ≠ none) : HasClq (.mix P Q) f z F c ↔ HasClq Q (f ∘ Sum.inr) z F c := by
  unfold HasClq; rw [lax_mix_right hw hz]

/-! ## Deep cliques -/

/-- A full clique over `F` at a position of depth at most `n` in a root formula. -/
def Deep (t : FPT) (F : Formula) (n : ℕ) : Prop :=
  ∃ z A c, t.concl z = some A ∧ A.sub c = some F ∧ c.length ≤ n ∧ HasClq t _root_.id z F c

lemma Deep.mono {n m : ℕ} (h : Deep t F n) (k : n ≤ m) : Deep t F m := by
  obtain ⟨z, A, c, hz, hs, hl, hc⟩ := h
  exact ⟨z, A, c, hz, hs, hl.trans k, hc⟩

lemma deep_of_root (h : RootFull t F) (n : ℕ) : Deep t F n := by
  obtain ⟨z, hz, hc⟩ := h
  exact ⟨z, F, [], hz, Formula.sub_nil F, Nat.zero_le _, hc⟩

lemma deep_un (hw : (FPT.un r x t).WF) {n : ℕ} (d : Deep t F n) : Deep (.un r x t) F (n + 1) := by
  obtain ⟨z, A, c, hz, hs, hl, hc⟩ := d
  have hx : (FPT.un r x t).concl x = r.fseq x t.concl := by simp [FPT.concl, unOp]
  by_cases hi : z ∈ r.digits.map (· :: x)
  · obtain ⟨d, hd, rfl⟩ := mem_inputs.mp hi
    cases r with
    | or₀ B =>
      simp only [URule.digits, List.mem_singleton] at hd; subst hd
      exact ⟨x, .disj A B, false :: c, by simp [hx, URule.fseq, hz], hs,
        by simp; omega, hasClq_or₀ hc⟩
    | or₁ A₁ =>
      simp only [URule.digits, List.mem_singleton] at hd; subst hd
      exact ⟨x, .disj A₁ A, true :: c, by simp [hx, URule.fseq, hz], hs,
        by simp; omega, hasClq_or₁ hc⟩
    | or₂ =>
      obtain ⟨A₀, a₀⟩ := Option.ne_none_iff_exists'.mp
        (URule.finput_ne_none hw.2.1 (mem_inputs.mpr ⟨0, by simp [URule.digits], rfl⟩))
      obtain ⟨B₀, b₁⟩ := Option.ne_none_iff_exists'.mp
        (URule.finput_ne_none hw.2.1 (mem_inputs.mpr ⟨1, by simp [URule.digits], rfl⟩))
      have e : (FPT.un .or₂ x t).concl x = some (.disj A₀ B₀) := by
        simp [hx, URule.fseq, a₀, b₁]
      simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rw [a₀] at hz; cases hz
        exact ⟨x, _, false :: c, e, hs, by simp; omega, hasClq_or₂L hw hc⟩
      · rw [b₁] at hz; cases hz
        exact ⟨x, _, true :: c, e, hs, by simp; omega, hasClq_or₂R hw hc⟩
    | ctr =>
      obtain ⟨A₀, a₂, a₃⟩ := fctr_seq_ne_none hw.2.1
      have e : (FPT.un .ctr x t).concl x = some A₀ := by rw [hx]; exact fctr_seq_eq a₂ a₃
      simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rw [a₂] at hz; cases hz
        exact ⟨x, _, c, e, hs, by omega, hasClq_ctrL hw hc⟩
      · rw [a₃] at hz; cases hz
        exact ⟨x, _, c, e, hs, by omega, hasClq_ctrR hw hc⟩
  · have zx : z ≠ x := by rintro rfl; rw [hw.2.2] at hz; cases hz
    exact ⟨z, A, c, by simp only [FPT.concl]; rw [unOp_of_ne _ _ zx hi, hz], hs, by omega,
      (hasClq_un_other zx hi).mpr hc⟩

lemma deep_wk (hw : (FPT.wk x B t).WF) {n : ℕ} (d : Deep t F n) : Deep (.wk x B t) F n := by
  obtain ⟨z, A, c, hz, hs, hl, hc⟩ := d
  have zx : z ≠ x := by rintro rfl; rw [hw.2] at hz; cases hz
  exact ⟨z, A, c, by simp [FPT.concl, addRoot, zx, hz], hs, hl, (hasClq_wk_iff zx).mpr hc⟩

lemma deep_andL (hw : (FPT.and x P Q).WF) {n : ℕ} (d : Deep P F n) :
    Deep (.and x P Q) F (n + 1) := by
  obtain ⟨z, A, c, hz, hs, hl, hc⟩ := d
  have hc' : HasClq P ((_root_.id : (FPT.and x P Q).Wire → (FPT.and x P Q).Wire) ∘ Sum.inl) z F c :=
    hc.rename Sum.inl
  by_cases e : z = 0 :: x
  · subst e
    obtain ⟨B₀, hB⟩ := Option.ne_none_iff_exists'.mp hw.2.2.2.1
    exact ⟨x, .conj A B₀, false :: c, by simp [FPT.concl, andSeq, andV, hz, hB], hs,
      by simp; omega, hasClq_andL_prin hw hc'⟩
  have pz : P.concl z ≠ none := by rw [hz]; simp
  exact ⟨z, A, c, by rw [concl_andL hw pz e, hz], hs, by omega,
    (hasClq_andL_iff hw pz e).mpr hc'⟩

lemma deep_andR (hw : (FPT.and x P Q).WF) {n : ℕ} (d : Deep Q F n) :
    Deep (.and x P Q) F (n + 1) := by
  obtain ⟨z, A, c, hz, hs, hl, hc⟩ := d
  have hc' : HasClq Q ((_root_.id : (FPT.and x P Q).Wire → (FPT.and x P Q).Wire) ∘ Sum.inr) z F c :=
    hc.rename Sum.inr
  by_cases e : z = 1 :: x
  · subst e
    obtain ⟨A₀, hA⟩ := Option.ne_none_iff_exists'.mp hw.2.2.1
    exact ⟨x, .conj A₀ A, true :: c, by simp [FPT.concl, andSeq, andV, hz, hA], hs,
      by simp; omega, hasClq_andR_prin hw hc'⟩
  have qz : Q.concl z ≠ none := by rw [hz]; simp
  exact ⟨z, A, c, by rw [concl_andR hw qz e, hz], hs, by omega,
    (hasClq_andR_iff hw qz e).mpr hc'⟩

lemma deep_mixL (hw : (FPT.mix P Q).WF) {n : ℕ} (d : Deep P F n) : Deep (.mix P Q) F n := by
  obtain ⟨z, A, c, hz, hs, hl, hc⟩ := d
  have pz : P.concl z ≠ none := by rw [hz]; simp
  exact ⟨z, A, c, by rw [concl_mixL pz, hz], hs, hl,
    (hasClq_mixL_iff hw pz).mpr (hc.rename Sum.inl)⟩

lemma deep_mixR (hw : (FPT.mix P Q).WF) {n : ℕ} (d : Deep Q F n) : Deep (.mix P Q) F n := by
  obtain ⟨z, A, c, hz, hs, hl, hc⟩ := d
  have qz : Q.concl z ≠ none := by rw [hz]; simp
  exact ⟨z, A, c, by rw [concl_mixR hw qz, hz], hs, hl,
    (hasClq_mixR_iff hw qz).mpr (hc.rename Sum.inr)⟩

end PWS.LKStar.Weak.Full
