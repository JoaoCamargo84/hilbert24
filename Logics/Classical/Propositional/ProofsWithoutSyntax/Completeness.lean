import ProofsWithoutSyntax.Soundness

/-!
# Completeness (Theorem 5.2)

Following §5 of the paper: Lemma 5.8, fusions of coloured graphs and Lemma 5.6 (a fusion of
nice cographs is a nice cograph), and the proof of Theorem 5.2 by induction (on the number of
vertices of the induced subgraph `P[S]`; the paper inducts on edges).  As in the paper, the
completeness proof uses soundness (Theorem 5.1).
-/

namespace PWS

variable {ι : Type*} {V : Type*} {W : Type*} {V₁ : Type*} {V₂ : Type*}

/-! ## Lemma 5.8 -/

lemma IsClauseIn.mono {P : SimpleGraph V} {S S' K : Set V} (hK : IsClauseIn P S K)
    (hKS' : K ⊆ S') (hS' : S' ⊆ S) : IsClauseIn P S' K :=
  ⟨hKS', hK.2.1, fun _ ht hst hKt => hK.2.2 (ht.trans hS') hst hKt⟩

/-- A clause of `P[X ∪ R]` is a clause of `P[S]` when `S ⊆ X ∪ Y ∪ R`, all `X`–`Y` edges are
present and no `X`–`R` edge is. -/
lemma isClauseIn_of_join {P : SimpleGraph V} {S X Y R K : Set V} (hS : S ⊆ X ∪ Y ∪ R)
    (hX : X.Nonempty) (hXY : ∀ x ∈ X, ∀ y ∈ Y, P.Adj x y) (hXR : ∀ x ∈ X, ∀ r ∈ R, ¬P.Adj x r)
    (hXRS : X ∪ R ⊆ S) (hK : IsClauseIn P (X ∪ R) K) : IsClauseIn P S K := by
  obtain ⟨hKXR, hKst, hKdom⟩ := isClauseIn_iff.mp hK
  obtain ⟨k, hkK, hkX⟩ : ∃ k ∈ K, k ∈ X := by
    obtain ⟨x0, hx0⟩ := hX
    by_cases hx0K : x0 ∈ K
    · exact ⟨x0, hx0K, hx0⟩
    · obtain ⟨k, hkK, hk⟩ := hKdom x0 (Or.inl hx0) hx0K
      rcases hKXR hkK with hkX | hkR
      · exact ⟨k, hkK, hkX⟩
      · exact absurd hk (hXR x0 hx0 k hkR)
  refine isClauseIn_iff.mpr ⟨hKXR.trans hXRS, hKst, fun z hzS hzK => ?_⟩
  rcases hS hzS with (hzX | hzY) | hzR
  · exact hKdom z (Or.inl hzX) hzK
  · exact ⟨k, hkK, (hXY k hkX z hzY).symm⟩
  · exact hKdom z (Or.inr hzR) hzK

/-- **Lemma 5.8** (for induced subgraphs).  If `P[S] = (P[A₁] ∧ P[A₂]) ∨ P[R]`, i.e.
`S = A₁ ∪ A₂ ∪ R` with all edges between `A₁` and `A₂` and none between `A₁ ∪ A₂` and `R`
(`R` possibly empty), then `P[S]` is true iff `P[A₁ ∪ R]` and `P[A₂ ∪ R]` are true. -/
theorem trueOn_join_iff {P : SimpleGraph V} {ℓ : V → Atom ι} {A₁ A₂ R : Set V}
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hjoin : ∀ a ∈ A₁, ∀ b ∈ A₂, P.Adj a b)
    (hsep : ∀ a ∈ A₁ ∪ A₂, ∀ r ∈ R, ¬P.Adj a r) :
    TrueOn P ℓ (A₁ ∪ A₂ ∪ R) ↔ TrueOn P ℓ (A₁ ∪ R) ∧ TrueOn P ℓ (A₂ ∪ R) := by
  have h₁S : A₁ ∪ R ⊆ A₁ ∪ A₂ ∪ R := by
    rintro z (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have h₂S : A₂ ∪ R ⊆ A₁ ∪ A₂ ∪ R := by
    rintro z (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  constructor
  · intro hT
    refine ⟨fun K hK => hT K ?_, fun K hK => hT K ?_⟩
    · exact isClauseIn_of_join subset_rfl hA₁ hjoin (fun x hx r hr => hsep x (Or.inl hx) r hr)
        h₁S hK
    · refine isClauseIn_of_join (Y := A₁) ?_ hA₂ (fun x hx y hy => (hjoin y hy x hx).symm)
        (fun x hx r hr => hsep x (Or.inr hx) r hr) h₂S hK
      rintro z ((h | h) | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  · rintro ⟨hT₁, hT₂⟩ K hK
    by_cases h₁ : ∃ a ∈ K, a ∈ A₁
    · obtain ⟨a, haK, haA⟩ := h₁
      have hsub : K ⊆ A₁ ∪ R := by
        intro z hz
        rcases hK.1 hz with (h | h) | h
        · exact Or.inl h
        · exact absurd (hjoin a haA z h) (hK.2.1 haK hz)
        · exact Or.inr h
      exact hT₁ K (hK.mono hsub h₁S)
    · have hsub : K ⊆ A₂ ∪ R := by
        intro z hz
        rcases hK.1 hz with (h | h) | h
        · exact absurd ⟨z, hz, h⟩ h₁
        · exact Or.inl h
        · exact Or.inr h
      exact hT₂ K (hK.mono hsub h₂S)

/-! ## Fusion and Lemma 5.6 -/

/-- The *fusion* of `G` and `H` obtained from `G ∨ H` by adding an edge between every vertex
of `A ⊆ V(G)` and every vertex of `B ⊆ V(H)`. -/
def fusion (G : SimpleGraph V) (H : SimpleGraph W) (A : Set V) (B : Set W) :
    SimpleGraph (V ⊕ W) where
  Adj x y :=
    match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | .inl a, .inr b => a ∈ A ∧ b ∈ B
    | .inr b, .inl a => a ∈ A ∧ b ∈ B
  symm := ⟨by
    rintro (a | a) (b | b) h
    exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by
    rintro (a | a) h
    exacts [G.irrefl h, H.irrefl h]⟩

section fusionSimp

variable {G : SimpleGraph V} {H : SimpleGraph W} {A : Set V} {B : Set W} {a b : V} {c d : W}

@[simp] lemma fusion_inl_inl : (fusion G H A B).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl
@[simp] lemma fusion_inr_inr : (fusion G H A B).Adj (.inr c) (.inr d) ↔ H.Adj c d := Iff.rfl
@[simp] lemma fusion_inl_inr : (fusion G H A B).Adj (.inl a) (.inr c) ↔ a ∈ A ∧ c ∈ B := Iff.rfl
@[simp] lemma fusion_inr_inl : (fusion G H A B).Adj (.inr c) (.inl a) ↔ a ∈ A ∧ c ∈ B := Iff.rfl

end fusionSimp

/-- `A` is a *portion* of `G`, i.e. `G = G[A] ∨ G[V \ A]`: no edge of `G` leaves `A`. -/
def IsPortion (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ ⦃a b⦄, a ∈ A → G.Adj a b → b ∈ A

/-- The colouring of `V ⊕ W` inherited from colourings of `V` and `W`. -/
def sumSetoid (c : Setoid V) (d : Setoid W) : Setoid (V ⊕ W) where
  r x y :=
    match x, y with
    | .inl a, .inl b => c.r a b
    | .inr a, .inr b => d.r a b
    | _, _ => False
  iseqv := {
    refl := by
      rintro (a | a)
      exacts [c.iseqv.refl a, d.iseqv.refl a]
    symm := by
      rintro (a | a) (b | b) h
      exacts [c.iseqv.symm h, h, h, d.iseqv.symm h]
    trans := by
      rintro (a | a) (b | b) (e | e) h₁ h₂
      exacts [c.iseqv.trans h₁ h₂, h₂.elim, h₁.elim, h₁.elim, h₁.elim, h₁.elim, h₂.elim,
        d.iseqv.trans h₁ h₂] }

lemma colourClass_sumSetoid_inl (c : Setoid V) (d : Setoid W) (a : V) :
    colourClass (sumSetoid c d) (.inl a) = Sum.inl '' colourClass c a := by
  ext (x | x)
  · simp only [Set.mem_image, Sum.inl.injEq, exists_eq_right]
    rfl
  · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
    exact id

lemma colourClass_sumSetoid_inr (c : Setoid V) (d : Setoid W) (a : W) :
    colourClass (sumSetoid c d) (.inr a) = Sum.inr '' colourClass d a := by
  ext (x | x)
  · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
    exact id
  · simp only [Set.mem_image, Sum.inr.injEq, exists_eq_right]
    rfl

/-- A fusion of `P₄`-free graphs along portions is `P₄`-free: an induced `P₄` is connected, so it
lies inside `G[V \ A]`, inside `H[W \ B]`, or inside the join `G[A] ∧ H[B]`, and in the last case
its non-edges force all four vertices onto one side. -/
lemma fusion_p4Free {G : SimpleGraph V} {H : SimpleGraph W} {A : Set V} {B : Set W}
    (hG : P4Free G) (hH : P4Free H) (hA : IsPortion G A) (hB : IsPortion H B) :
    P4Free (fusion G H A B) := by
  let core : V ⊕ W → Prop := fun z => Sum.elim (· ∈ A) (· ∈ B) z
  have hcore : ∀ {z z'}, (fusion G H A B).Adj z z' → (core z ↔ core z') := by
    rintro (a | a) (b | b) h
    · exact ⟨fun ha => hA ha h, fun hb => hA hb h.symm⟩
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · exact ⟨fun _ => h.1, fun _ => h.2⟩
    · exact ⟨fun ha => hB ha h, fun hb => hB hb h.symm⟩
  have hside_adj : ∀ {z z'}, ¬core z → (fusion G H A B).Adj z z' → z.isLeft = z'.isLeft := by
    rintro (a | a) (b | b) hz h
    · rfl
    · exact absurd h.1 hz
    · exact absurd h.2 hz
    · rfl
  have hside_nadj : ∀ {z z'}, core z → core z' → ¬(fusion G H A B).Adj z z' →
      z.isLeft = z'.isLeft := by
    rintro (a | a) (b | b) hz hz' h
    · rfl
    · exact absurd ⟨hz, hz'⟩ h
    · exact absurd ⟨hz', hz⟩ h
    · rfl
  intro v w x y hp
  have hsame : v.isLeft = w.isLeft ∧ w.isLeft = x.isLeft ∧ x.isLeft = y.isLeft := by
    obtain ⟨hvw, hwx, hxy, hvx, hvy, hwy⟩ := hp
    by_cases hv : core v
    · have hw := (hcore hvw).mp hv
      have hx := (hcore hwx).mp hw
      have hy := (hcore hxy).mp hx
      have e1 := hside_nadj hv hx hvx
      have e2 := hside_nadj hv hy hvy
      have e3 := hside_nadj hw hy hwy
      exact ⟨e2.trans e3.symm, e3.trans (e2.symm.trans e1), e1.symm.trans e2⟩
    · have hw : ¬core w := fun h => hv ((hcore hvw).mpr h)
      have hx : ¬core x := fun h => hw ((hcore hwx).mpr h)
      exact ⟨hside_adj hv hvw, hside_adj hw hwx, hside_adj hx hxy⟩
  obtain ⟨e1, e2, e3⟩ := hsame
  rcases v with v | v <;> rcases w with w | w <;> rcases x with x | x <;> rcases y with y | y <;>
    simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, Bool.false_eq_true] at e1 e2 e3
  · exact hG v w x y hp
  · exact hH v w x y hp

lemma fusion_isCograph {G : SimpleGraph V} {H : SimpleGraph W} {A : Set V} {B : Set W}
    (hG : IsCograph G) (hH : IsCograph H) (hA : IsPortion G A) (hB : IsPortion H B) :
    IsCograph (fusion G H A B) := by
  obtain ⟨⟨v⟩, hG'⟩ := isCograph_iff.mp hG
  exact isCograph_iff.mpr ⟨⟨.inl v⟩, fusion_p4Free hG' (isCograph_iff.mp hH).2 hA hB⟩

lemma fusion_isColouring {G : SimpleGraph V} {H : SimpleGraph W} {A : Set V} {B : Set W}
    {c : Setoid V} {d : Setoid W} (hc : IsColouring G c) (hd : IsColouring H d) :
    IsColouring (fusion G H A B) (sumSetoid c d) := by
  rintro (a | a) (b | b) h
  · exact hc h
  · exact h.elim
  · exact h.elim
  · exact hd h

/-- A fixed-point-free involution of a finite set forces even cardinality. -/
lemma even_ncard_of_involution {α : Type*} [Finite α] (s : Set α) (f : α → α)
    (hmap : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.ncard := by
  induction h : s.ncard using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Set.ncard_empty] at h
    rw [← h]
    exact ⟨0, rfl⟩
  · have hsub : ({x, f x} : Set α) ⊆ s :=
      Set.insert_subset hx (Set.singleton_subset_iff.mpr (hmap x hx))
    have hpair : ({x, f x} : Set α).ncard = 2 := Set.ncard_pair (hne x hx).symm
    have hcard : (s \ {x, f x}).ncard + 2 = s.ncard := by
      have h1 := Set.ncard_sdiff hsub
      have h2 := Set.ncard_le_ncard hsub
      omega
    have hmap' : ∀ y ∈ s \ {x, f x}, f y ∈ s \ {x, f x} := by
      rintro y ⟨hy, hyx⟩
      refine ⟨hmap y hy, ?_⟩
      rintro (h' | h')
      · exact hyx (Or.inr (Set.mem_singleton_iff.mpr (by rw [← h', hinv y hy])))
      · apply hyx
        left
        rw [← hinv y hy, h', hinv x hx]
    have := ih _ (by omega) (s \ {x, f x}) hmap' (fun y hy => hinv y hy.1)
      (fun y hy => hne y hy.1) rfl
    rw [← h, ← hcard]
    exact this.add even_two

/-- **Lemma 5.6** (niceness).  A fusion of nicely coloured graphs is nicely coloured.

If a union `U` of two-vertex colour classes induced a matching, then (⋆) there would be at most
one edge of the matching between the two sides, and (†) an even number of them, since each side
of `U` has even size.  Hence `U ∩ V(G)` or `U ∩ V(H)` would induce a matching. -/
theorem fusion_isNice [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {A : Set V} {B : Set W} {c : Setoid V} {d : Setoid W} (hc : IsNice G c) (hd : IsNice H d) :
    IsNice (fusion G H A B) (sumSetoid c d) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro (a | a)
    · rw [colourClass_sumSetoid_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hc.1 a
    · rw [colourClass_sumSetoid_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
      exact hd.1 a
  intro U hU hM
  set F := fusion G H A B with hF
  have hU₁ : IsUnionOfTwoVertexClasses c (Sum.inl ⁻¹' U) := by
    intro a ha
    obtain ⟨h2, hsub⟩ := hU _ ha
    rw [colourClass_sumSetoid_inl, Set.ncard_image_of_injective _ Sum.inl_injective] at h2
    refine ⟨h2, fun b hb => ?_⟩
    apply hsub
    rw [colourClass_sumSetoid_inl]
    exact ⟨b, hb, rfl⟩
  have hU₂ : IsUnionOfTwoVertexClasses d (Sum.inr ⁻¹' U) := by
    intro a ha
    obtain ⟨h2, hsub⟩ := hU _ ha
    rw [colourClass_sumSetoid_inr, Set.ncard_image_of_injective _ Sum.inr_injective] at h2
    refine ⟨h2, fun b hb => ?_⟩
    apply hsub
    rw [colourClass_sumSetoid_inr]
    exact ⟨b, hb, rfl⟩
  obtain ⟨hUne, hUm⟩ := hM
  have hUm' : ∀ w ∈ U, ∃ w', (w' ∈ U ∧ F.Adj w w') ∧ ∀ y, y ∈ U ∧ F.Adj w y → y = w' :=
    fun w hw => hUm w hw
  choose! M hM hMuniq using hUm'
  have hMinv : ∀ u ∈ U, M (M u) = u := fun u hu =>
    (hMuniq _ (hM u hu).1 u ⟨hu, (hM u hu).2.symm⟩).symm
  -- (⋆) two matching edges between the sides share their `G`-endpoint
  have hstar : ∀ a b a' b', Sum.inl a ∈ U → Sum.inr b ∈ U → a ∈ A → b ∈ B →
      Sum.inl a' ∈ U → Sum.inr b' ∈ U → a' ∈ A → b' ∈ B → a = a' := by
    intro a b a' b' ha hb haA hbB ha' hb' ha'A _
    have e1 := hMuniq _ hb _ ⟨ha, ⟨haA, hbB⟩⟩
    have e2 := hMuniq _ hb _ ⟨ha', ⟨ha'A, hbB⟩⟩
    exact Sum.inl.inj (e1.trans e2.symm)
  by_cases hcross : ∃ a b, Sum.inl a ∈ U ∧ Sum.inr b ∈ U ∧ a ∈ A ∧ b ∈ B
  · -- exactly one matching edge between the sides: a parity contradiction
    obtain ⟨a₀, b₀, ha₀, hb₀, ha₀A, hb₀B⟩ := hcross
    let m : V → V := fun a => Sum.elim id (fun _ => a) (M (.inl a))
    have hm : ∀ a, Sum.inl a ∈ U → a ≠ a₀ → M (.inl a) = .inl (m a) := by
      intro a ha hne
      obtain ⟨hMa, hMaadj⟩ := hM _ ha
      rcases hMeq : M (.inl a) with a' | b'
      · simp [m, hMeq]
      · rw [hMeq] at hMa hMaadj
        exact absurd (hstar a b' a₀ b₀ ha hMa hMaadj.1 hMaadj.2 ha₀ hb₀ ha₀A hb₀B) hne
    have hm_map : ∀ a ∈ Sum.inl ⁻¹' U \ {a₀}, m a ∈ Sum.inl ⁻¹' U \ {a₀} := by
      rintro a ⟨ha, hne⟩
      have h1 := hm a ha hne
      refine ⟨?_, ?_⟩
      · show Sum.inl (m a) ∈ U
        rw [← h1]
        exact (hM _ ha).1
      · intro hma
        have h2 : M (.inl a₀) = .inr b₀ := (hMuniq _ ha₀ _ ⟨hb₀, ⟨ha₀A, hb₀B⟩⟩).symm
        have h3 : M (M (.inl a)) = .inl a := hMinv _ ha
        rw [h1, show m a = a₀ from hma, h2] at h3
        exact Sum.inr_ne_inl h3
    have hm_inv : ∀ a ∈ Sum.inl ⁻¹' U \ {a₀}, m (m a) = a := by
      rintro a ⟨ha, hne⟩
      have h1 := hm a ha hne
      obtain ⟨hma, hmane⟩ := hm_map a ⟨ha, hne⟩
      have h2 := hm (m a) hma hmane
      have h3 := hMinv _ ha
      rw [h1, h2] at h3
      exact Sum.inl.inj h3
    have hm_ne : ∀ a ∈ Sum.inl ⁻¹' U \ {a₀}, m a ≠ a := by
      rintro a ⟨ha, hne⟩ heq
      have h1 := hm a ha hne
      have hadj := (hM _ ha).2
      rw [h1, heq] at hadj
      exact G.irrefl hadj
    -- the colour-class partner involution on `U ∩ V(G)`
    have hpartner : ∀ a ∈ Sum.inl ⁻¹' U, ∃ a', a' ≠ a ∧ colourClass c a = {a, a'} := by
      intro a ha
      obtain ⟨x, y, hxy, hcl⟩ := Set.ncard_eq_two.mp (hU₁ a ha).1
      have haC : a ∈ colourClass c a := c.iseqv.refl a
      rw [hcl] at haC
      rcases haC with rfl | rfl
      · exact ⟨y, hxy.symm, hcl⟩
      · exact ⟨x, hxy, by rw [hcl, Set.pair_comm]⟩
    choose! pc hpc_ne hpc_cl using hpartner
    have hpc_mem : ∀ a ∈ Sum.inl ⁻¹' U, pc a ∈ colourClass c a := fun a ha => by
      rw [hpc_cl a ha]
      exact Or.inr rfl
    have hpc_map : ∀ a ∈ Sum.inl ⁻¹' U, pc a ∈ Sum.inl ⁻¹' U := fun a ha =>
      (hU₁ a ha).2 (hpc_mem a ha)
    have hpc_inv : ∀ a ∈ Sum.inl ⁻¹' U, pc (pc a) = a := by
      intro a ha
      have hpa := hpc_map a ha
      have h1 : pc (pc a) ∈ colourClass c a := c.iseqv.trans (hpc_mem a ha) (hpc_mem _ hpa)
      rw [hpc_cl a ha] at h1
      rcases h1 with h | h
      · exact h
      · exact absurd h (hpc_ne _ hpa)
    have hev₁ : Even (Sum.inl ⁻¹' U).ncard :=
      even_ncard_of_involution _ pc hpc_map hpc_inv hpc_ne
    have hev₂ : Even (Sum.inl ⁻¹' U \ {a₀}).ncard :=
      even_ncard_of_involution _ m hm_map hm_inv hm_ne
    have hcard := Set.ncard_sdiff_singleton_add_one (show a₀ ∈ Sum.inl ⁻¹' U from ha₀)
    rw [← hcard] at hev₁
    exact (Nat.even_add_one.mp hev₁) hev₂
  · -- no matching edge between the sides: one side induces a matching
    push Not at hcross
    obtain ⟨u, hu⟩ := hUne
    rcases u with a | a
    · apply hc.2 _ hU₁
      refine ⟨⟨a, hu⟩, fun x hx => ?_⟩
      obtain ⟨hMx, hMxadj⟩ := hM _ hx
      rcases hMeq : M (.inl x) with x' | y'
      · rw [hMeq] at hMx hMxadj
        refine ⟨x', ⟨hMx, hMxadj⟩, fun y hy => ?_⟩
        have := hMuniq _ hx (.inl y) hy
        rw [hMeq] at this
        exact Sum.inl.inj this
      · rw [hMeq] at hMx hMxadj
        exact absurd hMxadj.2 (hcross x y' hx hMx hMxadj.1)
    · apply hd.2 _ hU₂
      refine ⟨⟨a, hu⟩, fun x hx => ?_⟩
      obtain ⟨hMx, hMxadj⟩ := hM _ hx
      rcases hMeq : M (.inr x) with x' | y'
      · rw [hMeq] at hMx hMxadj
        exact absurd hMxadj.2 (hcross x' x hMx hx hMxadj.1)
      · rw [hMeq] at hMx hMxadj
        refine ⟨y', ⟨hMx, hMxadj⟩, fun y hy => ?_⟩
        have := hMuniq _ hx (.inr y) hy
        rw [hMeq] at this
        exact Sum.inr.inj this

/-- **Lemma 5.6.** A fusion of nice cographs (along portions) is a nice cograph. -/
theorem fusion_nice_cograph [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {A : Set V} {B : Set W} {c : Setoid V} {d : Setoid W}
    (hG : IsCograph G) (hH : IsCograph H) (hcG : IsColouring G c) (hdH : IsColouring H d)
    (hc : IsNice G c) (hd : IsNice H d) (hA : IsPortion G A) (hB : IsPortion H B) :
    IsCograph (fusion G H A B) ∧ IsColouring (fusion G H A B) (sumSetoid c d) ∧
      IsNice (fusion G H A B) (sumSetoid c d) :=
  ⟨fusion_isCograph hG hH hA hB, fusion_isColouring hcG hdH, fusion_isNice hc hd⟩

/-! ## The completeness proof -/

lemma IsAxiomatic.image_inl {ℓ : V → Atom ι} {h₁ : V₁ → V} {h₂ : V₂ → V} {X : Set V₁}
    (hX : IsAxiomatic ℓ h₁ X) : IsAxiomatic ℓ (Sum.elim h₁ h₂) (Sum.inl '' X) := by
  rcases hX with ⟨v, rfl, h1⟩ | ⟨v, w, hvw, rfl, hd⟩
  · exact Or.inl ⟨.inl v, by rw [Set.image_singleton], h1⟩
  · exact Or.inr ⟨.inl v, .inl w, fun h => hvw (Sum.inl.inj h), by rw [Set.image_pair], hd⟩

lemma IsAxiomatic.image_inr {ℓ : V → Atom ι} {h₁ : V₁ → V} {h₂ : V₂ → V} {X : Set V₂}
    (hX : IsAxiomatic ℓ h₂ X) : IsAxiomatic ℓ (Sum.elim h₁ h₂) (Sum.inr '' X) := by
  rcases hX with ⟨v, rfl, h1⟩ | ⟨v, w, hvw, rfl, hd⟩
  · exact Or.inl ⟨.inr v, by rw [Set.image_singleton], h1⟩
  · exact Or.inr ⟨.inr v, .inr w, fun h => hvw (Sum.inr.inj h), by rw [Set.image_pair], hd⟩

/-- The colouring with a single colour class. -/
def trivialSetoid (α : Type*) : Setoid α where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

lemma colourClass_trivialSetoid {α : Type*} (v : α) :
    colourClass (trivialSetoid α) v = Set.univ :=
  Set.eq_univ_of_forall fun _ => trivial

lemma p4Free_bot {α : Type*} : P4Free (⊥ : SimpleGraph α) :=
  fun _ _ _ _ hp => (SimpleGraph.bot_adj _ _).mp hp.1

lemma isNice_bot {α : Type*} {c : Setoid α} (h : ∀ v, (colourClass c v).ncard ≤ 2) :
    IsNice (⊥ : SimpleGraph α) c := by
  refine ⟨h, fun U _ hM => ?_⟩
  obtain ⟨⟨u, hu⟩, hm⟩ := hM
  obtain ⟨w, ⟨_, hw⟩, _⟩ := hm u hu
  exact (SimpleGraph.bot_adj _ _).mp hw

/-- Base case of Theorem 5.2: if `P[S]` has no edge and is true, then the inclusion of a
`1`-labelled vertex or of a pair of dual literals is a combinatorial proof. -/
theorem exists_combProofOn_of_stable {P : SimpleGraph V} {ℓ : V → Atom ι} {S : Set V}
    (hS : IsStable P S) (hT : TrueOn P ℓ S) : Nonempty (CombProofOn P ℓ S) := by
  rcases hT S (isClauseIn_self_of_stable hS) with ⟨v, hv, h1⟩ | ⟨v, hv, w, hw, hd⟩
  · exact ⟨{
      W := Unit
      C := ⊥
      colouring := trivialSetoid Unit
      h := fun _ => v
      isCograph := isCograph_iff.mpr ⟨inferInstance, p4Free_bot⟩
      isColouring := fun _ _ _ h => (SimpleGraph.bot_adj _ _).mp h
      isNice := isNice_bot fun _ => by rw [colourClass_trivialSetoid, Set.ncard_univ]; simp
      isSkewOn := ⟨fun _ => hv, fun _ _ h => ((SimpleGraph.bot_adj _ _).mp h).elim,
        fun _ x hx hadj => absurd hadj (hS hv hx)⟩
      axiomatic := fun _ => Or.inl ⟨(), by rw [colourClass_trivialSetoid]; ext; simp, h1⟩ }⟩
  · have hmem : ∀ b : Bool, cond b v w ∈ S := fun b => by cases b <;> assumption
    exact ⟨{
      W := Bool
      C := ⊥
      colouring := trivialSetoid Bool
      h := fun b => cond b v w
      isCograph := isCograph_iff.mpr ⟨inferInstance, p4Free_bot⟩
      isColouring := fun _ _ _ h => (SimpleGraph.bot_adj _ _).mp h
      isNice := isNice_bot fun _ => by rw [colourClass_trivialSetoid, Set.ncard_univ]; simp
      isSkewOn := ⟨hmem, fun _ _ h => ((SimpleGraph.bot_adj _ _).mp h).elim,
        fun b x hx hadj => absurd hadj (hS (hmem b) hx)⟩
      axiomatic := fun b => Or.inr ⟨b, !b, by cases b <;> decide,
        by rw [colourClass_trivialSetoid]; ext x; cases b <;> cases x <;> simp,
        by cases b; exacts [hd.symm, hd]⟩ }⟩

/-- The inductive step of Theorem 5.2: fusing combinatorial proofs of `P[A₁ ∪ R]` and
`P[A₂ ∪ R]` (each reaching its `Aᵢ`) along the portions mapped into `A₁` and `A₂`. -/
theorem exists_combProofOn_fusion {P : SimpleGraph V} {ℓ : V → Atom ι} {S A₁ A₂ R : Set V}
    (hA₁S : A₁ ⊆ S) (hA₂S : A₂ ⊆ S) (hRS : R ⊆ S) (hS : S ⊆ A₁ ∪ A₂ ∪ R)
    (hjoin : ∀ a ∈ A₁, ∀ b ∈ A₂, P.Adj a b) (hsepR : ∀ a ∈ A₁ ∪ A₂, ∀ r ∈ R, ¬P.Adj a r)
    (π₁ : CombProofOn P ℓ (A₁ ∪ R)) (π₂ : CombProofOn P ℓ (A₂ ∪ R))
    (hx₁ : ∃ x, π₁.h x ∈ A₁) (hx₂ : ∃ x, π₂.h x ∈ A₂) :
    Nonempty (CombProofOn P ℓ S) := by
  have hport₁ : IsPortion π₁.C (π₁.h ⁻¹' A₁) := by
    intro a b ha hab
    rcases π₁.isSkewOn.1 b with hb | hb
    · exact hb
    · exact absurd (π₁.isSkewOn.2.1 hab) (hsepR _ (Or.inl ha) _ hb)
  have hport₂ : IsPortion π₂.C (π₂.h ⁻¹' A₂) := by
    intro a b ha hab
    rcases π₂.isSkewOn.1 b with hb | hb
    · exact hb
    · exact absurd (π₂.isSkewOn.2.1 hab) (hsepR _ (Or.inr ha) _ hb)
  obtain ⟨x₁, hx₁⟩ := hx₁
  obtain ⟨x₂, hx₂⟩ := hx₂
  refine ⟨{
    W := π₁.W ⊕ π₂.W
    C := fusion π₁.C π₂.C (π₁.h ⁻¹' A₁) (π₂.h ⁻¹' A₂)
    colouring := sumSetoid π₁.colouring π₂.colouring
    h := Sum.elim π₁.h π₂.h
    isCograph := fusion_isCograph π₁.isCograph π₂.isCograph hport₁ hport₂
    isColouring := fusion_isColouring π₁.isColouring π₂.isColouring
    isNice := fusion_isNice π₁.isNice π₂.isNice
    isSkewOn := ⟨?_, ?_, ?_⟩
    axiomatic := ?_ }⟩
  · rintro (a | a)
    · rcases π₁.isSkewOn.1 a with h | h
      · exact hA₁S h
      · exact hRS h
    · rcases π₂.isSkewOn.1 a with h | h
      · exact hA₂S h
      · exact hRS h
  · rintro (a | a) (b | b) hab
    · exact π₁.isSkewOn.2.1 hab
    · exact hjoin _ hab.1 _ hab.2
    · exact (hjoin _ hab.1 _ hab.2).symm
    · exact π₂.isSkewOn.2.1 hab
  · rintro (a | a) w hwS hadj
    · change P.Adj (π₁.h a) w at hadj
      by_cases hw : w ∈ A₁ ∪ R
      · obtain ⟨a', ha', hna'⟩ := π₁.isSkewOn.2.2 a w hw hadj
        exact ⟨.inl a', ha', hna'⟩
      · have hwA₂ : w ∈ A₂ := by
          rcases hS hwS with (h | h) | h
          · exact absurd (Or.inl h) hw
          · exact h
          · exact absurd (Or.inr h) hw
        have haA₁ : π₁.h a ∈ A₁ := by
          rcases π₁.isSkewOn.1 a with h | h
          · exact h
          · exact absurd hadj.symm (hsepR w (Or.inr hwA₂) _ h)
        by_cases hx : P.Adj (π₂.h x₂) w
        · obtain ⟨y, hy, hny⟩ := π₂.isSkewOn.2.2 x₂ w (Or.inl hwA₂) hx
          exact ⟨.inr y, ⟨haA₁, hport₂ hx₂ hy⟩, hny⟩
        · exact ⟨.inr x₂, ⟨haA₁, hx₂⟩, hx⟩
    · change P.Adj (π₂.h a) w at hadj
      by_cases hw : w ∈ A₂ ∪ R
      · obtain ⟨a', ha', hna'⟩ := π₂.isSkewOn.2.2 a w hw hadj
        exact ⟨.inr a', ha', hna'⟩
      · have hwA₁ : w ∈ A₁ := by
          rcases hS hwS with (h | h) | h
          · exact h
          · exact absurd (Or.inl h) hw
          · exact absurd (Or.inr h) hw
        have haA₂ : π₂.h a ∈ A₂ := by
          rcases π₂.isSkewOn.1 a with h | h
          · exact h
          · exact absurd hadj.symm (hsepR w (Or.inl hwA₁) _ h)
        by_cases hx : P.Adj (π₁.h x₁) w
        · obtain ⟨y, hy, hny⟩ := π₁.isSkewOn.2.2 x₁ w (Or.inl hwA₁) hx
          exact ⟨.inl y, ⟨hport₁ hx₁ hy, haA₂⟩, hny⟩
        · exact ⟨.inl x₁, ⟨hx₁, haA₂⟩, hx⟩
  · rintro (a | a)
    · rw [colourClass_sumSetoid_inl]
      exact (π₁.axiomatic a).image_inl
    · rw [colourClass_sumSetoid_inr]
      exact (π₂.axiomatic a).image_inr

/-- **Completeness**, relative form, by strong induction on the number of vertices of `P[S]`. -/
theorem combProofOn_of_trueOn [Finite V] {P : SimpleGraph V} {ℓ : V → Atom ι} (hP : P4Free P) :
    ∀ (n : ℕ) (S : Set V), S.ncard = n → TrueOn P ℓ S → Nonempty (CombProofOn P ℓ S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn hT
  by_cases hedge : ∃ x ∈ S, ∃ y ∈ S, P.Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hedge
    -- `P[S] = (P[A₁] ∧ P[A₂]) ∨ P[R]`
    obtain ⟨A₁, A₂, hA₁S, hA₂S, hdisj, hA₁, hA₂, hjoin, hsep⟩ :=
      exists_join_decomp hP _ S rfl x hx y hy hxy
    set R := S \ (A₁ ∪ A₂) with hRdef
    have hRS : R ⊆ S := Set.sdiff_subset
    have hSeq : A₁ ∪ A₂ ∪ R = S := Set.union_sdiff_cancel (Set.union_subset hA₁S hA₂S)
    have hsepR : ∀ a ∈ A₁ ∪ A₂, ∀ r ∈ R, ¬P.Adj a r := fun a ha r hr => hsep a ha r hr.1 hr.2
    obtain ⟨a₁, ha₁⟩ := hA₁
    obtain ⟨a₂, ha₂⟩ := hA₂
    by_cases hTR : TrueOn P ℓ R
    · -- `P[R]` is true: a combinatorial proof of `P[R]` is one of `P[S]`
      have hlt : R.ncard < n :=
        hSn ▸ ncard_lt_ncard_of_mem_diff hRS (hA₁S ha₁) (fun h => h.2 (Or.inl ha₁))
      obtain ⟨π⟩ := ih _ hlt R rfl hTR
      refine ⟨{ π with isSkewOn := π.isSkewOn.of_subset hRS ?_ }⟩
      intro r hr s hs hsR hadj
      have hsA : s ∈ A₁ ∪ A₂ := by
        by_contra h
        exact hsR ⟨hs, h⟩
      exact hsepR s hsA r hr hadj.symm
    · -- otherwise use Lemma 5.8, induction, and fuse
      have hT' : TrueOn P ℓ (A₁ ∪ A₂ ∪ R) := by rw [hSeq]; exact hT
      obtain ⟨hT₁, hT₂⟩ :=
        (trueOn_join_iff ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hjoin hsepR).mp hT'
      have hlt₁ : (A₁ ∪ R).ncard < n := by
        refine hSn ▸ ncard_lt_ncard_of_mem_diff (Set.union_subset hA₁S hRS) (hA₂S ha₂) ?_
        rintro (h | h)
        · exact Set.disjoint_left.mp hdisj h ha₂
        · exact h.2 (Or.inr ha₂)
      have hlt₂ : (A₂ ∪ R).ncard < n := by
        refine hSn ▸ ncard_lt_ncard_of_mem_diff (Set.union_subset hA₂S hRS) (hA₁S ha₁) ?_
        rintro (h | h)
        · exact Set.disjoint_left.mp hdisj ha₁ h
        · exact h.2 (Or.inl ha₁)
      obtain ⟨π₁⟩ := ih _ hlt₁ (A₁ ∪ R) rfl hT₁
      obtain ⟨π₂⟩ := ih _ hlt₂ (A₂ ∪ R) rfl hT₂
      -- each `πᵢ` reaches `Aᵢ`: otherwise it would prove `P[R]`, contradicting soundness
      have hx₁ : ∃ u, π₁.h u ∈ A₁ := by
        by_contra hno
        push Not at hno
        have himg : ∀ u, π₁.h u ∈ R := fun u => (π₁.isSkewOn.1 u).resolve_left (hno u)
        exact hTR (trueOn_of_combProofOn hP
          { π₁ with isSkewOn := π₁.isSkewOn.mono Set.subset_union_right himg })
      have hx₂ : ∃ u, π₂.h u ∈ A₂ := by
        by_contra hno
        push Not at hno
        have himg : ∀ u, π₂.h u ∈ R := fun u => (π₂.isSkewOn.1 u).resolve_left (hno u)
        exact hTR (trueOn_of_combProofOn hP
          { π₂ with isSkewOn := π₂.isSkewOn.mono Set.subset_union_right himg })
      exact exists_combProofOn_fusion hA₁S hA₂S hRS hSeq.symm.subset hjoin hsepR π₁ π₂ hx₁ hx₂
  · push Not at hedge
    exact exists_combProofOn_of_stable (fun a ha b hb => hedge a ha b hb) hT

end PWS
