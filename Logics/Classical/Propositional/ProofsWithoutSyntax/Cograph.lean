import ProofsWithoutSyntax.Propositions

/-!
# Decomposition of cographs

The proofs in §5 of the paper use the standard fact ([BLS99, §11.3]) that a cograph with at
least two vertices is a union or a join of two smaller cographs.  We prove it here
(Seinsche's theorem: if `G` is `P₄`-free then `G` or its complement is disconnected), in a
form relative to a vertex set `S`, and derive the decomposition used in the completeness
proof: if `G[S]` has an edge then `G[S] = (G[A₁] ∧ G[A₂]) ∨ G[R]`.
-/

namespace PWS

variable {V : Type*} {G : SimpleGraph V}

/-- Reachability inside the vertex set `T`. -/
def ReachIn (G : SimpleGraph V) (T : Set V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ G.Adj a b)

lemma ReachIn.refl {T : Set V} (a : V) : ReachIn G T a a := Relation.ReflTransGen.refl

lemma ReachIn.trans {T : Set V} {a b c : V} (h₁ : ReachIn G T a b) (h₂ : ReachIn G T b c) :
    ReachIn G T a c :=
  Relation.ReflTransGen.trans h₁ h₂

lemma ReachIn.tail {T : Set V} {a b c : V} (h : ReachIn G T a b) (hb : b ∈ T) (hc : c ∈ T)
    (hbc : G.Adj b c) : ReachIn G T a c :=
  Relation.ReflTransGen.tail h ⟨hb, hc, hbc⟩

lemma ReachIn.symm {T : Set V} {a b : V} (h : ReachIn G T a b) : ReachIn G T b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

lemma ReachIn.mem {T : Set V} {a b : V} (h : ReachIn G T a b) (ha : a ∈ T) : b ∈ T := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.1

/-- `S` splits as a union `G[A] ∨ G[B]` of two non-empty parts (i.e. `G[S]` is disconnected). -/
def Split (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ A B : Set V, A ∪ B = S ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
    ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b

lemma reachIn_stays {T A B : Set V} (hAB : A ∪ B = T) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    {a z : V} (ha : a ∈ A) (h : ReachIn G T a z) : z ∈ A := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih =>
    obtain ⟨-, hcT, hadj⟩ := hbc
    rw [← hAB] at hcT
    rcases hcT with hc | hc
    · exact hc
    · exact absurd hadj (hno _ ih _ hc)

lemma exists_boundary {r : V → V → Prop} {Q : V → Prop} {a b : V}
    (h : Relation.ReflTransGen r a b) (ha : ¬Q a) (hb : Q b) :
    ∃ c d, Relation.ReflTransGen r a c ∧ r c d ∧ ¬Q c ∧ Q d := by
  induction h with
  | refl => exact absurd hb ha
  | @tail c d hac hcd ih =>
    by_cases hc : Q c
    · exact ih hc
    · exact ⟨c, d, hac, hcd, hc, hb⟩

/-- The inductive step of Seinsche's theorem. -/
lemma split_insert (hP : P4Free G) {T : Set V} {v : V} (hv : v ∉ T) (hT : Split G T) :
    Split G (insert v T) ∨ Split Gᶜ (insert v T) := by
  obtain ⟨A, B, hAB, hdisj, ⟨x, hx⟩, ⟨y, hy⟩, hno⟩ := hT
  have hxT : x ∈ T := by rw [← hAB]; exact Or.inl hx
  have hyT : y ∈ T := by rw [← hAB]; exact Or.inr hy
  by_cases hcase : ∃ z ∈ T, ∀ u, ReachIn G T z u → ¬G.Adj v u
  · -- `v` has no neighbour in the component of `z`: that component splits off
    left
    obtain ⟨z, hzT, hz⟩ := hcase
    refine ⟨{u | ReachIn G T z u}, insert v T \ {u | ReachIn G T z u}, ?_,
      Set.disjoint_sdiff_right, ⟨z, ReachIn.refl z⟩,
      ⟨v, Set.mem_insert v T, fun h => hv (ReachIn.mem h hzT)⟩, ?_⟩
    · apply Set.union_sdiff_cancel
      intro u hu
      exact Set.mem_insert_of_mem v (ReachIn.mem hu hzT)
    · rintro a ha b ⟨hb, hbn⟩ hab
      rcases hb with rfl | hbT
      · exact hz a ha hab.symm
      · exact hbn (ha.tail (ReachIn.mem ha hzT) hbT hab)
  · -- `v` has a neighbour in every component; then `v` is adjacent to all of `T`
    right
    push Not at hcase
    have hall : ∀ t ∈ T, G.Adj v t := by
      intro t ht
      by_contra hvt
      obtain ⟨u, hu, hvu⟩ := hcase t ht
      obtain ⟨a, b, hta, ⟨haT, hbT, hab⟩, hva, hvb⟩ :=
        exists_boundary (Q := G.Adj v) hu hvt hvu
      have hta' : ReachIn G T t a := hta
      have : ∃ z ∈ T, ¬ReachIn G T t z := by
        by_contra hcon
        push Not at hcon
        have hxy : ReachIn G T x y := (hcon x hxT).symm.trans (hcon y hyT)
        exact Set.disjoint_left.mp hdisj (reachIn_stays hAB hno hx hxy) hy
      obtain ⟨z, hzT, hz⟩ := this
      obtain ⟨w, hw, hvw⟩ := hcase z hzT
      have hwT : w ∈ T := hw.mem hzT
      have hw_not : ¬ReachIn G T t w := fun h => hz (h.trans hw.symm)
      exact hP a b v w ⟨hab, hvb.symm, hvw, fun h => hva h.symm,
        fun h => hw_not (hta'.tail haT hwT h),
        fun h => hw_not ((hta'.tail haT hbT hab).tail hbT hwT h)⟩
    refine ⟨{v}, T, Set.singleton_union, Set.disjoint_singleton_left.mpr hv, ⟨v, rfl⟩,
      ⟨x, hxT⟩, ?_⟩
    rintro a rfl b hb
    rw [SimpleGraph.compl_adj, not_and, not_not]
    exact fun _ => hall b hb

/-- **Seinsche's theorem** (relative form): for a `P₄`-free graph `G` and a vertex set `S`
with at least two elements, `G[S]` or its complement is disconnected. -/
theorem split_or_split_compl [Finite V] (hP : P4Free G) :
    ∀ (n : ℕ) (S : Set V), S.ncard = n → 2 ≤ n → Split G S ∨ Split Gᶜ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn h2
  obtain ⟨v, hv⟩ : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hT : (S \ {v}).ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one hv
  have hvT : v ∉ S \ {v} := fun h => h.2 rfl
  have hST : insert v (S \ {v}) = S := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hv]
  rcases (show (S \ {v}).ncard = 1 ∨ 2 ≤ (S \ {v}).ncard by omega) with h1 | h2'
  · obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
    have huv : u ≠ v := by
      intro h
      have : u ∈ S \ {v} := by rw [hu]; rfl
      exact this.2 h
    have hSuv : {u} ∪ {v} = S := by
      rw [← hST, hu, Set.singleton_union]
      exact Set.pair_comm u v
    by_cases hadj : G.Adj u v
    · right
      refine ⟨{u}, {v}, hSuv, Set.disjoint_singleton.mpr huv, ⟨u, rfl⟩, ⟨v, rfl⟩, ?_⟩
      rintro a rfl b rfl
      rw [SimpleGraph.compl_adj, not_and, not_not]
      exact fun _ => hadj
    · left
      exact ⟨{u}, {v}, hSuv, Set.disjoint_singleton.mpr huv, ⟨u, rfl⟩, ⟨v, rfl⟩,
        by rintro a rfl b rfl; exact hadj⟩
  · rw [← hST]
    rcases ih _ (by omega) (S \ {v}) rfl h2' with hT' | hT'
    · exact split_insert hP hvT hT'
    · have := split_insert hP.compl hvT hT'
      rw [compl_compl] at this
      exact this.symm

/-- If `G` is `P₄`-free and `G[S]` has an edge, then `G[S] = (G[A₁] ∧ G[A₂]) ∨ G[R]` with
`A₁, A₂` non-empty and `R = S \ (A₁ ∪ A₂)` (possibly empty). -/
theorem exists_join_decomp [Finite V] (hP : P4Free G) :
    ∀ (n : ℕ) (S : Set V), S.ncard = n → ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
    ∃ A₁ A₂ : Set V, A₁ ⊆ S ∧ A₂ ⊆ S ∧ Disjoint A₁ A₂ ∧ A₁.Nonempty ∧ A₂.Nonempty ∧
      (∀ a ∈ A₁, ∀ b ∈ A₂, G.Adj a b) ∧
      (∀ a ∈ A₁ ∪ A₂, ∀ r ∈ S, r ∉ A₁ ∪ A₂ → ¬G.Adj a r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn x hx y hy hxy
  have h2 : 2 ≤ S.ncard := by
    have hsub : ({x, y} : Set V) ⊆ S := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
    have := Set.ncard_le_ncard hsub
    rwa [Set.ncard_pair hxy.ne] at this
  rcases split_or_split_compl hP S.ncard S rfl h2 with
    ⟨A, B, hAB, hdisj, hA, hB, hno⟩ | ⟨A, B, hAB, hdisj, hA, hB, hno⟩
  · -- `G[S]` is disconnected: recurse into the part containing the edge `xy`
    have key : ∀ X Y : Set V, X ∪ Y = S → Disjoint X Y → Y.Nonempty →
        (∀ a ∈ X, ∀ b ∈ Y, ¬G.Adj a b) → x ∈ X → y ∈ X →
        ∃ A₁ A₂ : Set V, A₁ ⊆ S ∧ A₂ ⊆ S ∧ Disjoint A₁ A₂ ∧ A₁.Nonempty ∧ A₂.Nonempty ∧
          (∀ a ∈ A₁, ∀ b ∈ A₂, G.Adj a b) ∧
          (∀ a ∈ A₁ ∪ A₂, ∀ r ∈ S, r ∉ A₁ ∪ A₂ → ¬G.Adj a r) := by
      intro X Y hXY hdXY hY hnoXY hxX hyX
      have hXS : X ⊆ S := by rw [← hXY]; exact Set.subset_union_left
      have hXcard : X.ncard < S.ncard := by
        obtain ⟨b, hb⟩ := hY
        exact ncard_lt_ncard_of_mem_diff hXS (by rw [← hXY]; exact Or.inr hb)
          (Set.disjoint_right.mp hdXY hb)
      obtain ⟨A₁, A₂, h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih X.ncard (hSn ▸ hXcard) X rfl x hxX y hyX hxy
      refine ⟨A₁, A₂, h1.trans hXS, h2.trans hXS, h3, h4, h5, h6, fun a ha r hr hrA => ?_⟩
      rw [← hXY] at hr
      rcases hr with hrX | hrY
      · exact h7 a ha r hrX hrA
      · have haX : a ∈ X := by
          rcases ha with ha | ha
          · exact h1 ha
          · exact h2 ha
        exact hnoXY a haX r hrY
    have hxS : x ∈ A ∪ B := by rw [hAB]; exact hx
    have hyS : y ∈ A ∪ B := by rw [hAB]; exact hy
    rcases hxS with hxA | hxB
    · have hyA : y ∈ A := by
        rcases hyS with h | h
        · exact h
        · exact absurd hxy (hno x hxA y h)
      exact key A B hAB hdisj hB hno hxA hyA
    · have hyB : y ∈ B := by
        rcases hyS with h | h
        · exact absurd hxy.symm (hno y h x hxB)
        · exact h
      exact key B A (by rw [Set.union_comm]; exact hAB) hdisj.symm hA
        (fun a ha b hb h => hno b hb a ha h.symm) hxB hyB
  · -- the complement of `G[S]` is disconnected: `G[S]` is a join
    refine ⟨A, B, by rw [← hAB]; exact Set.subset_union_left,
      by rw [← hAB]; exact Set.subset_union_right, hdisj, hA, hB, ?_, ?_⟩
    · intro a ha b hb
      have hne : a ≠ b := fun h => Set.disjoint_left.mp hdisj ha (h ▸ hb)
      have := hno a ha b hb
      rw [SimpleGraph.compl_adj, not_and, not_not] at this
      exact this hne
    · intro a _ r hr hrAB
      rw [hAB] at hrAB
      exact absurd hr hrAB

end PWS
