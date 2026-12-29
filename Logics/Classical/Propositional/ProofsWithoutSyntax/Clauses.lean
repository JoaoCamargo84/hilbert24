import ProofsWithoutSyntax.Basic

/-!
# Elementary facts about stable sets and clauses
-/

namespace PWS

variable {V : Type*} {W : Type*} {G : SimpleGraph V}

/-- Strict growth of `ncard` along a proper inclusion witnessed by an element. -/
lemma ncard_lt_ncard_of_mem_diff [Finite V] {s t : Set V} (h : s ⊆ t) {x : V} (hx : x ∈ t)
    (hxs : x ∉ s) : s.ncard < t.ncard :=
  Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset h).mpr ⟨x, hx, hxs⟩)

lemma IsStable.mono {s t : Set V} (ht : IsStable G t) (hst : s ⊆ t) : IsStable G s :=
  fun _ hv _ hw => ht (hst hv) (hst hw)

/-- A stable `K ⊆ S` is a clause of `G[S]` iff it dominates `S`. -/
lemma isClauseIn_iff {S K : Set V} :
    IsClauseIn G S K ↔ K ⊆ S ∧ IsStable G K ∧ ∀ x ∈ S, x ∉ K → ∃ y ∈ K, G.Adj x y := by
  constructor
  · rintro ⟨hKS, hst, hmax⟩
    refine ⟨hKS, hst, fun x hxS hxK => ?_⟩
    by_contra hcon
    push Not at hcon
    have hst' : IsStable G (insert x K) := by
      rintro a (rfl | ha) b (rfl | hb)
      · exact G.irrefl
      · exact hcon b hb
      · exact fun h => hcon a ha h.symm
      · exact hst ha hb
    exact hxK (hmax (Set.insert_subset hxS hKS) hst' (Set.subset_insert x K)
      (Set.mem_insert x K))
  · rintro ⟨hKS, hst, hdom⟩
    refine ⟨hKS, hst, fun t htS hst' hKt z hz => ?_⟩
    by_contra hzK
    obtain ⟨y, hyK, hzy⟩ := hdom z (htS hz) hzK
    exact hst' hz (hKt hyK) hzy

lemma isClause_iff_isClauseIn_univ {K : Set V} : IsClause G K ↔ IsClauseIn G Set.univ K := by
  constructor
  · rintro ⟨hst, hmax⟩
    exact ⟨Set.subset_univ K, hst, fun t _ ht hKt => hmax ht hKt⟩
  · rintro ⟨_, hst, hmax⟩
    exact ⟨hst, fun t ht hKt => hmax (Set.subset_univ t) ht hKt⟩

/-- A stable set is a clause iff it dominates the graph. -/
lemma isClause_iff {K : Set V} :
    IsClause G K ↔ IsStable G K ∧ ∀ x, x ∉ K → ∃ y ∈ K, G.Adj x y := by
  rw [isClause_iff_isClauseIn_univ, isClauseIn_iff]
  simp

lemma graphTrue_iff_trueOn_univ {ι : Type*} {ℓ : V → Atom ι} :
    GraphTrue G ℓ ↔ TrueOn G ℓ Set.univ := by
  simp only [GraphTrue, TrueOn, isClause_iff_isClauseIn_univ]

/-- Clauses of non-empty graphs are non-empty. -/
lemma IsClause.nonempty [Nonempty V] {K : Set V} (hK : IsClause G K) : K.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  by_contra h
  obtain ⟨y, hy, -⟩ := (isClause_iff.mp hK).2 v (fun hv => h ⟨v, hv⟩)
  exact h ⟨y, hy⟩

/-- The empty set is the only clause of the induced subgraph on `∅`, and it is not true. -/
lemma not_trueOn_empty {ι : Type*} {ℓ : V → Atom ι} : ¬TrueOn G ℓ ∅ := by
  intro h
  have hcl : IsClauseIn G ∅ ∅ :=
    ⟨subset_rfl, fun _ hv => hv.elim, fun t ht _ _ => ht⟩
  rcases h ∅ hcl with ⟨_, hv, _⟩ | ⟨_, hv, _⟩ <;> exact hv.elim

/-- If `S` has no internal edge, then `S` is the unique clause of `G[S]`. -/
lemma isClauseIn_self_of_stable {S : Set V} (hS : IsStable G S) : IsClauseIn G S S :=
  ⟨subset_rfl, hS, fun _ ht _ _ => ht⟩

/-- A skew fibration into `P[S]` is also one into `P[S']` for `S' ⊆ S` containing the image. -/
lemma IsSkewOn.mono {C : SimpleGraph W} {P : SimpleGraph V} {S S' : Set V} {h : W → V}
    (hh : IsSkewOn C P S h) (hS' : S' ⊆ S) (himg : ∀ u, h u ∈ S') : IsSkewOn C P S' h :=
  ⟨himg, hh.2.1, fun u w hw hadj => hh.2.2 u w (hS' hw) hadj⟩

/-- A skew fibration into `P[R]` is also one into `P[S]` if `R ⊆ S` and there are no edges
between `R` and `S \ R`. -/
lemma IsSkewOn.of_subset {C : SimpleGraph W} {P : SimpleGraph V} {S R : Set V} {h : W → V}
    (hh : IsSkewOn C P R h) (hRS : R ⊆ S)
    (hno : ∀ r ∈ R, ∀ s ∈ S, s ∉ R → ¬P.Adj r s) : IsSkewOn C P S h := by
  refine ⟨fun u => hRS (hh.1 u), hh.2.1, fun u w hw hadj => ?_⟩
  by_cases hwR : w ∈ R
  · exact hh.2.2 u w hwR hadj
  · exact absurd hadj (hno (h u) (hh.1 u) w hw hwR)

lemma isSkewOn_univ_iff {C : SimpleGraph W} {P : SimpleGraph V} {h : W → V} :
    IsSkewOn C P Set.univ h ↔ IsSkewFibration C P h := by
  constructor
  · rintro ⟨-, hhom, hsk⟩
    exact ⟨hhom, fun u w hadj => hsk u w (Set.mem_univ w) hadj⟩
  · rintro ⟨hhom, hsk⟩
    exact ⟨fun _ => Set.mem_univ _, hhom, fun u w _ hadj => hsk u w hadj⟩

end PWS
