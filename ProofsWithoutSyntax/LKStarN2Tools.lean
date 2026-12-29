import ProofsWithoutSyntax.LKStarNFour

/-! # G5n2: tools for full cliques

Elementary facts about `FullClique`, `CarriesClique` and subformula paths used in
the proof of Lemma N2 (`G5_OBSTRUCTION.md` §4).

* Full cliques move along renamings, forks, merges and the restriction to a set of
  wires (`FullClique.rename`, `FullClique.forkL`, `FullClique.forkR`,
  `FullClique.mergeL`, `FullClique.mergeR`, `FullClique.keep`, `FullClique.of_keep`).
  A full clique over a conjunction splits into full cliques over its two conjuncts
  (`FullClique.split`).
* `HasClq t f z F c`: the drawing of `t` under the labelling `f` has a full clique
  over the position `c` of the root `z`, with subformula `F`. For injective labels it
  does not depend on the labelling (`hasClq_iff`).
* `CarriesClique` decomposes along the last rule (`cc_un`, `cc_and`, …) and is
  inherited by every larger derivation (`cc_plug`).
* `record_sub`: a token record lies over a literal of the root formula, whose atom is
  the atom of the wire and whose sign is the sign of the token.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {t p q : FPT} {x y z : Addr} {A B F : Formula} {r : URule} {c : Path}

/-! ## Full cliques under graph operations -/

section Graphs

variable {g g₀ g₁ : Graph ι} {c : Path} {K : Set (Token ι)}

lemma FullClique.rename (k : FullClique g F c K) (j : ι → κ) :
    FullClique (g.rename j) F c (Prod.map j _root_.id '' K) := by
  refine ⟨fun l hl => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, m⟩ := k.1 l hl
    exact ⟨Prod.map j _root_.id u, ⟨u, hu, rfl⟩,
      Multiset.mem_map_of_mem (Prod.map (Prod.map j _root_.id) _root_.id) m⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨l, hl, m⟩ := k.2.1 u hu
    exact ⟨l, hl, Multiset.mem_map_of_mem (Prod.map (Prod.map j _root_.id) _root_.id) m⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ n
    have ne : u ≠ v := fun e => n (e ▸ rfl)
    rcases k.2.2 u hu v hv ne with e | e
    · exact .inl (Multiset.mem_map_of_mem
        (Prod.map (Prod.map j _root_.id) (Prod.map j _root_.id)) e)
    · exact .inr (Multiset.mem_map_of_mem
        (Prod.map (Prod.map j _root_.id) (Prod.map j _root_.id)) e)

lemma FullClique.forkL (k : FullClique g₀ F c K) (b : Bool) (g₁ : Graph ι) :
    FullClique (fork b g₀ g₁) F (false :: c) K := by
  refine ⟨fun l hl => ?_, fun u hu => ?_, fun u hu v hv n => ?_⟩
  · obtain ⟨u, hu, m⟩ := k.1 l hl
    exact ⟨u, hu, left_record.mpr m⟩
  · obtain ⟨l, hl, m⟩ := k.2.1 u hu
    exact ⟨l, hl, left_record.mpr m⟩
  · exact linked_fork.mpr (.inl (k.2.2 u hu v hv n))

lemma FullClique.forkR (k : FullClique g₁ F c K) (b : Bool) (g₀ : Graph ι) :
    FullClique (fork b g₀ g₁) F (true :: c) K := by
  refine ⟨fun l hl => ?_, fun u hu => ?_, fun u hu v hv n => ?_⟩
  · obtain ⟨u, hu, m⟩ := k.1 l hl
    exact ⟨u, hu, right_record.mpr m⟩
  · obtain ⟨l, hl, m⟩ := k.2.1 u hu
    exact ⟨l, hl, right_record.mpr m⟩
  · exact linked_fork.mpr (.inr (.inl (k.2.2 u hu v hv n)))

lemma FullClique.mergeL (k : FullClique g₀ F c K) (g₁ : Graph ι) :
    FullClique (merge g₀ g₁) F c K := by
  refine ⟨fun l hl => ?_, fun u hu => ?_, fun u hu v hv n => ?_⟩
  · obtain ⟨u, hu, m⟩ := k.1 l hl
    exact ⟨u, hu, Multiset.mem_add.mpr (.inl m)⟩
  · obtain ⟨l, hl, m⟩ := k.2.1 u hu
    exact ⟨l, hl, Multiset.mem_add.mpr (.inl m)⟩
  · exact linked_merge.mpr (.inl (k.2.2 u hu v hv n))

lemma FullClique.mergeR (k : FullClique g₁ F c K) (g₀ : Graph ι) :
    FullClique (merge g₀ g₁) F c K := by
  refine ⟨fun l hl => ?_, fun u hu => ?_, fun u hu v hv n => ?_⟩
  · obtain ⟨u, hu, m⟩ := k.1 l hl
    exact ⟨u, hu, Multiset.mem_add.mpr (.inr m)⟩
  · obtain ⟨l, hl, m⟩ := k.2.1 u hu
    exact ⟨l, hl, Multiset.mem_add.mpr (.inr m)⟩
  · exact linked_merge.mpr (.inr (k.2.2 u hu v hv n))

lemma FullClique.keep {W : Set ι} (k : FullClique g F c K) (hW : ∀ u ∈ K, u.1 ∈ W) :
    FullClique (Graph.keep W g) F c K := by
  refine ⟨fun l hl => ?_, fun u hu => ?_, fun u hu v hv n => ?_⟩
  · obtain ⟨u, hu, m⟩ := k.1 l hl
    exact ⟨u, hu, keep_record.mpr ⟨m, hW u hu⟩⟩
  · obtain ⟨l, hl, m⟩ := k.2.1 u hu
    exact ⟨l, hl, keep_record.mpr ⟨m, hW u hu⟩⟩
  · exact keep_link.mpr ⟨k.2.2 u hu v hv n, hW u hu, hW v hv⟩

lemma FullClique.of_keep {W : Set ι} (k : FullClique (Graph.keep W g) F c K) :
    FullClique g F c K := by
  refine ⟨fun l hl => ?_, fun u hu => ?_, fun u hu v hv n => ?_⟩
  · obtain ⟨u, hu, m⟩ := k.1 l hl
    exact ⟨u, hu, (keep_record.mp m).1⟩
  · obtain ⟨l, hl, m⟩ := k.2.1 u hu
    exact ⟨l, hl, (keep_record.mp m).1⟩
  · exact (keep_link.mp (k.2.2 u hu v hv n)).1

/-- A full clique over a conjunction at the root splits into full cliques over the two
conjuncts. -/
lemma FullClique.split {F₀ F₁ : Formula} (k : FullClique (fork true g₀ g₁) (.conj F₀ F₁) [] K)
    (c₀ : g₀.Closed) (c₁ : g₁.Closed) (sep : ∀ u, u ∈ g₀.support → u ∉ g₁.support) :
    (∃ K₀, FullClique g₀ F₀ [] K₀) ∧ ∃ K₁, FullClique g₁ F₁ [] K₁ := by
  constructor
  · refine ⟨{u | u ∈ K ∧ u ∈ g₀.support}, fun l hl => ?_, fun u hu => ?_,
      fun u hu v hv n => ?_⟩
    · obtain ⟨u, hu, m⟩ := k.1 (false :: l) hl
      have m' := left_record.mp m
      exact ⟨u, ⟨hu, mem_support.mpr ⟨_, m'⟩⟩, m'⟩
    · obtain ⟨l, hl, m⟩ := k.2.1 u hu.1
      cases l with
      | nil => exact absurd hl (by simp [LeafPath])
      | cons b l =>
        cases b
        · exact ⟨l, hl, left_record.mp m⟩
        · exact absurd (mem_support.mpr ⟨_, right_record.mp m⟩) (sep u hu.2)
    · rcases linked_fork.mp (k.2.2 u hu.1 v hv.1 n) with e | e | ⟨-, ⟨-, b⟩ | ⟨-, b⟩⟩
      · exact e
      · exact absurd (linked_closed c₁ e).1 (sep u hu.2)
      · exact absurd b (sep v hv.2)
      · exact absurd b (sep u hu.2)
  · refine ⟨{u | u ∈ K ∧ u ∈ g₁.support}, fun l hl => ?_, fun u hu => ?_,
      fun u hu v hv n => ?_⟩
    · obtain ⟨u, hu, m⟩ := k.1 (true :: l) hl
      have m' := right_record.mp m
      exact ⟨u, ⟨hu, mem_support.mpr ⟨_, m'⟩⟩, m'⟩
    · obtain ⟨l, hl, m⟩ := k.2.1 u hu.1
      cases l with
      | nil => exact absurd hl (by simp [LeafPath])
      | cons b l =>
        cases b
        · exact absurd hu.2 (sep u (mem_support.mpr ⟨_, left_record.mp m⟩))
        · exact ⟨l, hl, right_record.mp m⟩
    · rcases linked_fork.mp (k.2.2 u hu.1 v hv.1 n) with e | e | ⟨-, ⟨a, -⟩ | ⟨a, -⟩⟩
      · exact absurd hu.2 (sep u (linked_closed c₀ e).1)
      · exact e
      · exact absurd hu.2 (sep u a)
      · exact absurd hv.2 (sep v a)

/-- A full clique has a token. -/
lemma FullClique.exists_token (k : FullClique g F c K) : ∃ u ∈ K, u ∈ g.support := by
  obtain ⟨u, hu, l, -, m⟩ := k.nonempty
  exact ⟨u, hu, mem_support.mpr ⟨_, m⟩⟩

end Graphs

/-! ## Cliques in drawings -/

/-- The drawing of `t` under `f` has a full clique over the position `c` of the root
`z`, whose subformula is `F`. -/
def HasClq (t : FPT) (f : t.Wire → ι) (z : Addr) (F : Formula) (c : Path) : Prop :=
  ∃ g K, lax t f z = some g ∧ FullClique g F c K

lemma HasClq.rename {f : t.Wire → ι} (h : HasClq t f z F c) (j : ι → κ) :
    HasClq t (j ∘ f) z F c := by
  obtain ⟨g, K, e, k⟩ := h
  exact ⟨_, _, by rw [lax_comp, e]; rfl, k.rename j⟩

lemma HasClq.pull {f : t.Wire → ι} {j : ι → κ} (hj : Function.Injective j)
    (h : HasClq t (j ∘ f) z F c) : HasClq t f z F c := by
  obtain ⟨g, K, e, k⟩ := h
  rw [lax_comp] at e
  obtain ⟨g₀, e₀, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨K₀, k₀, -⟩ := k.pullback hj
  exact ⟨g₀, K₀, e₀, k₀⟩

lemma hasClq_ax {a b : Addr} {n : ℕ} (f : (FPT.ax a b n).Wire → ι) :
    HasClq (.ax a b n) f a (.lit n false) [] :=
  ⟨_, _, by simp only [lax, axOp, ite_true], FullClique.singleton (f ()) n false⟩

/-- Two full cliques over the premises of a conjunction give one over its conclusion. -/
lemma hasClq_and_root {P Q : FPT} {f : (FPT.and x P Q).Wire → ι} {F₀ F₁ : Formula}
    (h₀ : HasClq P (f ∘ Sum.inl) (0 :: x) F₀ []) (h₁ : HasClq Q (f ∘ Sum.inr) (1 :: x) F₁ []) :
    HasClq (.and x P Q) f x (.conj F₀ F₁) [] := by
  obtain ⟨g₀, K₀, e₀, k₀⟩ := h₀
  obtain ⟨g₁, K₁, e₁, k₁⟩ := h₁
  exact ⟨_, _, by simp only [lax, andOp_self, andV, e₀, e₁], k₀.pair k₁⟩

/-- For injective labels, cliques do not depend on the labelling. -/
lemma hasClq_iff {f : t.Wire → ι} (hf : Function.Injective f) :
    HasClq t f z F c ↔ HasClq t _root_.id z F c :=
  ⟨fun h => HasClq.pull (f := _root_.id) hf h, fun h => h.rename f⟩

/-- A full clique on the whole formula of a root, in the actual drawing. -/
def RootClq (t : FPT) (z : Addr) (F : Formula) : Prop :=
  t.concl z = some F ∧ HasClq t _root_.id z F []

lemma carriesClique_iff_root :
    CarriesClique t F ↔ ∃ (C : Context) (p : FPT) (z : Addr), t = C.plug p ∧ RootClq p z F := by
  constructor
  · rintro ⟨C, p, z, g, K, e, hz, hg, k⟩
    exact ⟨C, p, z, e, hz, g, K, hg, k⟩
  · rintro ⟨C, p, z, e, hz, g, K, hg, k⟩
    exact ⟨C, p, z, g, K, e, hz, hg, k⟩

lemma cc_of_full (h : RootClq t z F) : CarriesClique t F :=
  carriesClique_iff_root.mpr ⟨.hole, t, z, rfl, h⟩

lemma cc_plug (C : Context) (h : CarriesClique t F) : CarriesClique (C.plug t) F := by
  obtain ⟨D, p, z, rfl, k⟩ := carriesClique_iff_root.mp h
  exact carriesClique_iff_root.mpr ⟨C.comp D, p, z, (Context.plug_comp C D p).symm, k⟩

/-- A witness at the root, or in a premise. -/
def RootFull (t : FPT) (F : Formula) : Prop := ∃ z, RootClq t z F

lemma cc_un (h : CarriesClique (.un r x t) F) : RootFull (.un r x t) F ∨ CarriesClique t F := by
  obtain ⟨C, p, z, e, k⟩ := carriesClique_iff_root.mp h
  cases C with
  | hole => exact .inl ⟨z, e ▸ k⟩
  | un r' x' C =>
    obtain ⟨-, -, rfl⟩ := FPT.un.inj e
    exact .inr (carriesClique_iff_root.mpr ⟨C, p, z, rfl, k⟩)
  | _ => cases e

lemma cc_wk (h : CarriesClique (.wk x A t) F) : RootFull (.wk x A t) F ∨ CarriesClique t F := by
  obtain ⟨C, p, z, e, k⟩ := carriesClique_iff_root.mp h
  cases C with
  | hole => exact .inl ⟨z, e ▸ k⟩
  | wk x' A' C =>
    obtain ⟨-, -, rfl⟩ := FPT.wk.inj e
    exact .inr (carriesClique_iff_root.mpr ⟨C, p, z, rfl, k⟩)
  | _ => cases e

lemma cc_mark (h : CarriesClique (.mark x t) F) : RootFull (.mark x t) F ∨ CarriesClique t F := by
  obtain ⟨C, p, z, e, k⟩ := carriesClique_iff_root.mp h
  cases C with
  | hole => exact .inl ⟨z, e ▸ k⟩
  | mark x' C =>
    obtain ⟨-, rfl⟩ := FPT.mark.inj e
    exact .inr (carriesClique_iff_root.mpr ⟨C, p, z, rfl, k⟩)
  | _ => cases e

lemma cc_and (h : CarriesClique (.and x p q) F) :
    RootFull (.and x p q) F ∨ CarriesClique p F ∨ CarriesClique q F := by
  obtain ⟨C, u, z, e, k⟩ := carriesClique_iff_root.mp h
  cases C with
  | hole => exact .inl ⟨z, e ▸ k⟩
  | andL x' C q' =>
    obtain ⟨-, rfl, -⟩ := FPT.and.inj e
    exact .inr (.inl (carriesClique_iff_root.mpr ⟨C, u, z, rfl, k⟩))
  | andR x' p' C =>
    obtain ⟨-, -, rfl⟩ := FPT.and.inj e
    exact .inr (.inr (carriesClique_iff_root.mpr ⟨C, u, z, rfl, k⟩))
  | _ => cases e

lemma cc_mix (h : CarriesClique (.mix p q) F) :
    RootFull (.mix p q) F ∨ CarriesClique p F ∨ CarriesClique q F := by
  obtain ⟨C, u, z, e, k⟩ := carriesClique_iff_root.mp h
  cases C with
  | hole => exact .inl ⟨z, e ▸ k⟩
  | mixL C q' =>
    obtain ⟨rfl, -⟩ := FPT.mix.inj e
    exact .inr (.inl (carriesClique_iff_root.mpr ⟨C, u, z, rfl, k⟩))
  | mixR p' C =>
    obtain ⟨-, rfl⟩ := FPT.mix.inj e
    exact .inr (.inr (carriesClique_iff_root.mpr ⟨C, u, z, rfl, k⟩))
  | _ => cases e

lemma cc_leaf (h : CarriesClique t F) (ht : ∀ (C : Context) (p : FPT), t = C.plug p → C = .hole) :
    RootFull t F := by
  obtain ⟨C, p, z, e, k⟩ := carriesClique_iff_root.mp h
  obtain rfl := ht C p e
  exact ⟨z, e ▸ k⟩

lemma cc_ax {a b : Addr} {n : ℕ} (h : CarriesClique (.ax a b n) F) : RootFull (.ax a b n) F :=
  cc_leaf h fun C _ e => by cases C <;> first | rfl | cases e

lemma cc_ident {a b : Addr} (h : CarriesClique (.ident a b A) F) : RootFull (.ident a b A) F :=
  cc_leaf h fun C _ e => by cases C <;> first | rfl | cases e

lemma cc_star (h : CarriesClique .star F) : RootFull .star F :=
  cc_leaf h fun C _ e => by cases C <;> first | rfl | cases e

lemma not_full_star : ¬ RootClq .star z F := by
  rintro ⟨h, -⟩
  cases h

/-! ## Formulas and paths -/

@[simp] lemma _root_.PWS.LKStar.Formula.sub_nil (A : Formula) : A.sub [] = some A := by
  cases A <;> rfl

lemma _root_.PWS.LKStar.Formula.sub_append {H G : Formula} {c : Path} (h : H.sub c = some G)
    (c' : Path) : H.sub (c ++ c') = G.sub c' := by
  induction H generalizing c with
  | lit n b =>
    cases c with
    | nil => cases h; rfl
    | cons d c => cases h
  | conj D E iD iE | disj D E iD iE =>
    cases c with
    | nil => cases h; rfl
    | cons d c =>
      cases d
      · exact iD h
      · exact iE h

lemma _root_.PWS.LKStar.Formula.leafPath_iff {F : Formula} {l : Path} :
    F.LeafPath l ↔ ∃ n b, F.sub l = some (.lit n b) := by
  induction F generalizing l with
  | lit n b =>
    cases l with
    | nil => exact ⟨fun _ => ⟨n, b, rfl⟩, fun _ => trivial⟩
    | cons d l => exact ⟨fun h => h.elim, fun ⟨_, _, h⟩ => by cases h⟩
  | conj D E iD iE | disj D E iD iE =>
    cases l with
    | nil => exact ⟨fun h => h.elim, fun ⟨_, _, h⟩ => by cases h⟩
    | cons d l =>
      cases d
      · exact iD
      · exact iE

lemma _root_.PWS.LKStar.Formula.sub_sizeOf {H G : Formula} {c : Path} (h : H.sub c = some G) :
    sizeOf G ≤ sizeOf H := by
  induction H generalizing c with
  | lit n b =>
    cases c with
    | nil => cases h; exact le_refl _
    | cons d c => cases h
  | conj D E iD iE | disj D E iD iE =>
    cases c with
    | nil => cases h; exact le_refl _
    | cons d c =>
      cases d
      · have := iD h; simp only [Formula.conj.sizeOf_spec, Formula.disj.sizeOf_spec]; omega
      · have := iE h; simp only [Formula.conj.sizeOf_spec, Formula.disj.sizeOf_spec]; omega

lemma _root_.PWS.LKStar.Formula.sub_self {H : Formula} {c : Path} (h : H.sub c = some H) :
    c = [] := by
  cases c with
  | nil => rfl
  | cons d c =>
    exfalso
    cases H with
    | lit => cases h
    | conj D E | disj D E =>
      cases d
      · have := Formula.sub_sizeOf (H := D) h
        simp only [Formula.conj.sizeOf_spec, Formula.disj.sizeOf_spec] at this; omega
      · have := Formula.sub_sizeOf (H := E) h
        simp only [Formula.conj.sizeOf_spec, Formula.disj.sizeOf_spec] at this; omega

lemma _root_.PWS.LKStar.Formula.sub_lit {n : ℕ} {b : Bool} {c : Path} {G : Formula}
    (h : (Formula.lit n b).sub c = some G) : c = [] ∧ G = .lit n b := by
  cases c with
  | nil => exact ⟨rfl, (Option.some.inj h).symm⟩
  | cons => cases h

/-- All leaves are positive. -/
def _root_.PWS.LKStar.Formula.Pos (F : Formula) : Prop :=
  ∀ l n b, F.sub l = some (.lit n b) → b = false

lemma _root_.PWS.LKStar.Formula.Pos.sub {H G : Formula} {c : Path} (h : H.Pos)
    (e : H.sub c = some G) : G.Pos := fun l n b k => h (c ++ l) n b (by rw [Formula.sub_append e]; exact k)

lemma _root_.PWS.LKStar.Formula.dual_sub (H : Formula) (c : Path) :
    H.dual.sub c = (H.sub c).map Formula.dual := by
  induction H generalizing c with
  | lit n b => cases c <;> rfl
  | conj D E iD iE | disj D E iD iE =>
    cases c with
    | nil => rfl
    | cons d c => cases d <;> simp only [Formula.dual, Formula.sub, iD, iE]

lemma _root_.PWS.LKStar.Formula.not_pos_dual (H : Formula) : ¬ (H.Pos ∧ H.dual.Pos) := by
  rintro ⟨a, b⟩
  obtain ⟨l, hl⟩ := H.exists_leaf
  obtain ⟨n, s, e⟩ := Formula.leafPath_iff.mp hl
  have e' : H.dual.sub l = some (.lit n (!s)) := by rw [Formula.dual_sub, e]; rfl
  have := a l n s e
  have := b l n (!s) e'
  simp_all

/-! ## Typing of records -/

lemma _root_.PWS.LKStar.Formula.sub_fmPath (A : Formula) (a : (FG A).V) {name : ℕ} {s : Bool}
    (h : (FG A).label a = if s then .neg name else .pos name) :
    A.sub (fmPath A a) = some (.lit name s) := by
  induction A with
  | lit n b =>
    have hl : (FG (.lit n b)).label a = if b then .neg n else .pos n := by
      cases b <;> rfl
    rw [hl] at h
    show some (Formula.lit n b) = some (.lit name s)
    cases b <;> cases s <;> simp_all
  | conj D E iD iE =>
    rcases a with a | a
    · exact iD a h
    · exact iE a h
  | disj D E iD iE =>
    rcases a with a | a
    · exact iD a h
    · exact iE a h

/-- **Records are typed.** A token of the wire `w` with sign `b` lies over a leaf of the root
formula whose literal is the atom of `w` with sign `b`. -/
lemma record_sub (h : FGood t) {f : t.Wire → ι} (hf : Function.Injective f) {z : Addr}
    {A : Formula} {g : Graph ι} (hz : t.concl z = some A) (hg : lax t f z = some g)
    {w : t.Wire} {b : Bool} {l : Path} (m : ((f w, b), l) ∈ g.vertices) :
    A.sub l = some (.lit (t.atom w) b) := by
  obtain ⟨a, ha, lab⟩ := (typedAt h hf hz hg).typed m
  rw [← ha]
  apply Formula.sub_fmPath
  rw [lab, litLabel, atomName_spec hf]

end PWS.LKStar.Weak.Full
