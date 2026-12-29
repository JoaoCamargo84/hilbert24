import ProofsWithoutSyntax.Cograph

/-!
# Soundness (Theorem 5.1)

The paper proves soundness by induction on the number of colour classes, splitting a nice
cograph as a fusion (Lemma 5.7, whose proof relies on Kotzig's theorem on graphs with a unique
perfect matching).  We give a different, direct proof from two lemmas:

* `exists_colourClass_subset_of_isClause` (**(A)**): every clause (maximal stable set) of a
  nicely coloured cograph contains a whole colour class;
* `isClause_preimage` (**(B)**): if `h : C → P` is a skew fibration between cographs and `K` is a
  clause of `P`, then `h⁻¹(K)` is a clause of `C`.

Given a combinatorial proof `h : C → P` and a clause `K` of `P`, the clause `h⁻¹(K)` of `C`
contains a colour class, which is axiomatic, so `K` is true.  Both lemmas are proved by
minimal-counterexample arguments that produce an induced `P₄`.
-/

namespace PWS

variable {ι : Type*} {V : Type*} {W : Type*}

/-- A set minimizing `ncard` among sets satisfying a predicate. -/
lemma exists_min_ncard {α : Type*} (Q : Set α → Prop) (h : ∃ s, Q s) :
    ∃ s, Q s ∧ ∀ t, Q t → s.ncard ≤ t.ncard := by
  classical
  have hex : ∃ n, ∃ s, Q s ∧ s.ncard = n := let ⟨s, hs⟩ := h; ⟨_, s, hs, rfl⟩
  obtain ⟨s, hs, hn⟩ := Nat.find_spec hex
  exact ⟨s, hs, fun t ht => hn ▸ Nat.find_min' hex ⟨t, ht, rfl⟩⟩

/-- **(A)** Every non-empty clause of a nicely coloured `P₄`-free graph contains a colour class.

Otherwise each `x ∈ S` has a partner `p x ∉ S` in its (two-vertex) colour class, and `p x`
has a neighbour in `S`.  A minimal non-empty `Y ⊆ S` closed under "`y` is a neighbour of `p x`"
carries a bijection `g : Y → Y` such that `y ∈ Y` is adjacent to `p x` iff `y = g x`; then
`Y ∪ p(Y)` is a union of two-vertex colour classes inducing a matching (an edge `p x — p z`
would create the induced `P₄` `g x — p x — p z — g z`). -/
theorem exists_colourClass_subset_of_isClause [Finite W] {C : SimpleGraph W} {c : Setoid W}
    (hP4 : P4Free C) (hcol : IsColouring C c) (hnice : IsNice C c)
    {S : Set W} (hS : IsClause C S) (hne : S.Nonempty) :
    ∃ v ∈ S, colourClass c v ⊆ S := by
  classical
  by_contra hcon
  push Not at hcon
  -- partners
  have hp : ∀ v ∈ S, ∃ v', c.r v v' ∧ v' ∉ S := by
    intro v hv
    obtain ⟨v', hv', hv'S⟩ := Set.not_subset.mp (hcon v hv)
    exact ⟨v', hv', hv'S⟩
  choose! p hpc hpS using hp
  have hpne : ∀ v ∈ S, p v ≠ v := fun v hv h => hpS v hv (by rw [h]; exact hv)
  have hclass : ∀ v ∈ S, colourClass c v = {v, p v} := by
    intro v hv
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro x (rfl | rfl)
      · exact c.iseqv.refl _
      · exact hpc _ hv
    · rw [Set.ncard_pair (hpne v hv).symm]
      exact hnice.1 v
  have hclass2 : ∀ v ∈ S, (colourClass c v).ncard = 2 := fun v hv => by
    rw [hclass v hv, Set.ncard_pair (hpne v hv).symm]
  have hclass_p : ∀ v ∈ S, colourClass c (p v) = colourClass c v := by
    intro v hv
    ext x
    constructor
    · intro h
      exact c.iseqv.trans (hpc v hv) h
    · intro h
      exact c.iseqv.trans (c.iseqv.symm (hpc v hv)) h
  have hnl : ∀ v ∈ S, ¬C.Adj (p v) v := fun v hv h => hcol (hpc v hv) h.symm
  have hout : ∀ v ∈ S, ∃ y ∈ S, C.Adj (p v) y := fun v hv =>
    (isClause_iff.mp hS).2 (p v) (hpS v hv)
  -- a minimal closed subset
  obtain ⟨Y, ⟨hYS, hYne, hYcl⟩, hYmin⟩ := exists_min_ncard
    (fun Y : Set W => Y ⊆ S ∧ Y.Nonempty ∧ ∀ x ∈ Y, ∃ y ∈ Y, C.Adj (p x) y)
    ⟨S, subset_rfl, hne, hout⟩
  -- every `x ∈ Y` is the unique `Y`-neighbour of `p z` for some `z ∈ Y`
  have hK1 : ∀ x ∈ Y, ∃ z ∈ Y, C.Adj (p z) x ∧ ∀ y ∈ Y, C.Adj (p z) y → y = x := by
    intro x hx
    by_contra hno
    push Not at hno
    have hlt : (Y \ {x}).ncard + 1 = Y.ncard := Set.ncard_sdiff_singleton_add_one hx
    have := hYmin (Y \ {x}) ⟨Set.sdiff_subset.trans hYS, ?_, ?_⟩
    · omega
    · obtain ⟨y, hy, hxy⟩ := hYcl x hx
      exact ⟨y, hy, fun h => hnl x (hYS hx) (h ▸ hxy)⟩
    · rintro z ⟨hz, -⟩
      obtain ⟨y, hy, hzy⟩ := hYcl z hz
      by_cases hyx : y = x
      · subst hyx
        obtain ⟨y', hy', hzy', hy'x⟩ := hno z hz hzy
        exact ⟨y', ⟨hy', hy'x⟩, hzy'⟩
      · exact ⟨y, ⟨hy, hyx⟩, hzy⟩
  choose! q hqY hqx hquniq using hK1
  have hqinj : ∀ x ∈ Y, ∀ x' ∈ Y, q x = q x' → x = x' := by
    intro x hx x' hx' h
    exact hquniq x' hx' x hx (by rw [← h]; exact hqx x hx)
  have hqsurj : ∀ z ∈ Y, ∃ x ∈ Y, q x = z := by
    have hbij := (Set.Finite.injOn_iff_bijOn_of_mapsTo (Set.toFinite Y)
      (fun _ hx => hqY _ hx)).mp (fun x hx x' hx' h => hqinj x hx x' hx' h)
    intro z hz
    obtain ⟨x, hx, hxz⟩ := hbij.surjOn hz
    exact ⟨x, hx, hxz⟩
  choose! g hgY hqg using hqsurj
  -- `g z` is the unique `Y`-neighbour of `p z`
  have hgout : ∀ z ∈ Y, ∀ y ∈ Y, C.Adj (p z) y ↔ y = g z := by
    intro z hz y hy
    constructor
    · intro h
      exact hquniq (g z) (hgY z hz) y hy (by rw [hqg z hz]; exact h)
    · rintro rfl
      have := hqx (g z) (hgY z hz)
      rwa [hqg z hz] at this
  have hginj : ∀ z ∈ Y, ∀ z' ∈ Y, g z = g z' → z = z' := by
    intro z hz z' hz' h
    rw [← hqg z hz, ← hqg z' hz', h]
  -- the offending union of colour classes
  apply hnice.2 (Y ∪ p '' Y)
  · rintro u (hu | ⟨x, hx, rfl⟩)
    · refine ⟨hclass2 u (hYS hu), ?_⟩
      rw [hclass u (hYS hu)]
      rintro w (rfl | rfl)
      · exact Or.inl hu
      · exact Or.inr ⟨u, hu, rfl⟩
    · rw [hclass_p x (hYS hx)]
      refine ⟨hclass2 x (hYS hx), ?_⟩
      rw [hclass x (hYS hx)]
      rintro w (rfl | rfl)
      · exact Or.inl hx
      · exact Or.inr ⟨x, hx, rfl⟩
  · refine ⟨hYne.mono Set.subset_union_left, ?_⟩
    rintro u (hu | ⟨x, hx, rfl⟩)
    · refine ⟨p (q u), ⟨Or.inr ⟨q u, hqY u hu, rfl⟩, (hqx u hu).symm⟩, ?_⟩
      rintro w' ⟨hw' | ⟨z, hz, rfl⟩, hadj⟩
      · exact absurd hadj (hS.1 (hYS hu) (hYS hw'))
      · have h1 : u = g z := (hgout z hz u hu).mp hadj.symm
        rw [h1, hqg z hz]
    · refine ⟨g x, ⟨Or.inl (hgY x hx), (hgout x hx (g x) (hgY x hx)).mpr rfl⟩, ?_⟩
      rintro w' ⟨hw' | ⟨z, hz, rfl⟩, hadj⟩
      · exact (hgout x hx w' hw').mp hadj
      · exfalso
        by_cases hzx : z = x
        · subst hzx
          exact C.irrefl hadj
        · apply hP4 (g x) (p x) (p z) (g z)
          refine ⟨((hgout x hx _ (hgY x hx)).mpr rfl).symm, hadj,
            (hgout z hz _ (hgY z hz)).mpr rfl, ?_, hS.1 (hYS (hgY x hx)) (hYS (hgY z hz)), ?_⟩
          · intro h
            exact hzx (hginj z hz x hx ((hgout z hz (g x) (hgY x hx)).mp h.symm).symm)
          · intro h
            exact hzx (hginj z hz x hx ((hgout x hx (g z) (hgY z hz)).mp h))

/-- **(B)** Preimages of clauses under skew fibrations between `P₄`-free graphs are clauses.

Otherwise pick a vertex `u ∉ h⁻¹(K)` without neighbour in `h⁻¹(K)` minimizing the number of
`K`-neighbours of `h(u)`, and then a neighbour `n*` of `u` minimizing the same quantity;
skewness and `P₄`-freeness of `C` and `P` give a contradiction. -/
theorem isClause_preimage [Finite W] [Finite V] {C : SimpleGraph W} {P : SimpleGraph V}
    (hC : P4Free C) (hP : P4Free P) {S : Set V} {h : W → V} (hh : IsSkewOn C P S h)
    {K : Set V} (hK : IsClauseIn P S K) : IsClause C (h ⁻¹' K) := by
  obtain ⟨hKS, hKst, hKdom⟩ := isClauseIn_iff.mp hK
  obtain ⟨hS, hhom, hskew⟩ := hh
  rw [isClause_iff]
  refine ⟨fun u hu u' hu' hadj => hKst hu hu' (hhom hadj), ?_⟩
  by_contra hcon
  push Not at hcon
  -- `A x` = the `K`-neighbours of `h x`
  let A : W → Set V := fun x => {k | k ∈ K ∧ P.Adj (h x) k}
  let Bad : Set W := {u | h u ∉ K ∧ ∀ m, h m ∈ K → ¬C.Adj u m}
  have hBad : Bad.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := hcon
    exact ⟨x, hx, fun m hm => hx' m hm⟩
  obtain ⟨u, ⟨huK, hubad⟩, humin⟩ :=
    Set.exists_min_image Bad (fun x => (A x).ncard) (Set.toFinite _) hBad
  have hNK : ∀ n, C.Adj u n → h n ∉ K := fun n hn hnK => hubad n hnK hn
  -- neighbours of `u` skew-lifting a `K`-neighbour of `h u` have strictly fewer `K`-neighbours
  have claim1 : ∀ n, C.Adj u n → ∀ k ∈ A u, ¬P.Adj (h n) k → (A n).ncard < (A u).ncard := by
    intro n hn k hk hnk
    refine ncard_lt_ncard_of_mem_diff (fun k' hk' => ⟨hk'.1, ?_⟩) hk (fun h' => hnk h'.2)
    by_contra hk'u
    exact hP k (h u) (h n) k'
      ⟨hk.2.symm, hhom hn, hk'.2, fun e => hnk e.symm, hKst hk.1 hk'.1, hk'u⟩
  obtain ⟨k0, hk0K, hk0⟩ := hKdom (h u) (hS u) huK
  obtain ⟨n0, hn0, hn0k⟩ := hskew u k0 (hKS hk0K) hk0
  obtain ⟨nstar, hnstar, hmin⟩ := Set.exists_min_image {n | C.Adj u n} (fun x => (A x).ncard)
    (Set.toFinite _) ⟨n0, hn0⟩
  have hlt : (A nstar).ncard < (A u).ncard :=
    lt_of_le_of_lt (hmin n0 hn0) (claim1 n0 hn0 k0 ⟨hk0K, hk0⟩ hn0k)
  have hnstarK : h nstar ∉ K := hNK nstar hnstar
  obtain ⟨m, hmK, hnm⟩ : ∃ m, h m ∈ K ∧ C.Adj nstar m := by
    by_contra hno
    push Not at hno
    exact absurd (humin nstar ⟨hnstarK, fun m hm hadj => hno m hm hadj⟩) (not_le.mpr hlt)
  have hkstar_u : P.Adj (h u) (h m) := by
    by_contra hnot
    have hsub : A u ⊆ A nstar := by
      intro k hk
      refine ⟨hk.1, ?_⟩
      by_contra hk'
      exact hP k (h u) (h nstar) (h m)
        ⟨hk.2.symm, hhom hnstar, hhom hnm, fun e => hk' e.symm, hKst hk.1 hmK, hnot⟩
    exact absurd (Set.ncard_le_ncard hsub) (not_le.mpr hlt)
  obtain ⟨n', hn', hn'k⟩ := hskew u (h m) (hKS hmK) hkstar_u
  have hstar' : C.Adj nstar n' := by
    by_contra hnot
    exact hC m nstar u n' ⟨hnm.symm, hnstar.symm, hn', fun e => hubad m hmK e.symm,
      fun e => hn'k (hhom e).symm, hnot⟩
  have hlt' : (A n').ncard < (A nstar).ncard := by
    refine ncard_lt_ncard_of_mem_diff (fun k' hk' => ⟨hk'.1, ?_⟩) (⟨hmK, hhom hnm⟩ : h m ∈ A nstar)
      (fun h' => hn'k h'.2)
    by_contra hk'n
    exact hP (h m) (h nstar) (h n') k'
      ⟨(hhom hnm).symm, hhom hstar', hk'.2, fun e => hn'k e.symm, hKst hmK hk'.1, hk'n⟩
  exact absurd (hmin n' hn') (not_le.mpr hlt')

/-- **Soundness**, relative form: if `P[S]` has a combinatorial proof then `P[S]` is true. -/
theorem trueOn_of_combProofOn [Finite V] {P : SimpleGraph V} {ℓ : V → Atom ι} {S : Set V}
    (hP : P4Free P) (π : CombProofOn P ℓ S) : TrueOn P ℓ S := by
  intro K hK
  obtain ⟨hne, hC⟩ := isCograph_iff.mp π.isCograph
  have hcl := isClause_preimage hC hP π.isSkewOn hK
  obtain ⟨v, hv, hsub⟩ :=
    exists_colourClass_subset_of_isClause hC π.isColouring π.isNice hcl hcl.nonempty
  rcases π.axiomatic v with ⟨x, hx, h1⟩ | ⟨x, y, -, hxy, hd⟩
  · left
    have : x ∈ colourClass π.colouring v := by rw [hx]; rfl
    exact ⟨π.h x, hsub this, h1⟩
  · right
    have hx' : x ∈ colourClass π.colouring v := by rw [hxy]; exact Or.inl rfl
    have hy' : y ∈ colourClass π.colouring v := by rw [hxy]; exact Or.inr rfl
    exact ⟨π.h x, hsub hx', π.h y, hsub hy', hd⟩

end PWS
