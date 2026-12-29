import ProofsWithoutSyntax.LKStarUnitIso

/-! G7a. Annals correctness by singleton and two-vertex bases, unary invariance and fusion. -/

namespace PWS.LKStar.Units

open Graph
variable {Γ Δ : Seq} {A B : Formula} {ι κ : Type}

theorem proofGraph_skew (p : Deriv Γ) :
    IsSkewFibration (proofGraph p) (seqGraph Γ).G (leaf p) := by
  constructor
  · rintro u v (e | e)
    · exact (edge_leaves p e).2
    · exact (edge_leaves p e).2.symm
  · intro u b e
    obtain ⟨v, c, hc, hv, h⟩ := (I_realises p).lift (leaf_record p u) b e
    let w : Vertex p := ⟨v,(I_support_iff p v).mp (mem_support.mpr ⟨_,hc⟩)⟩
    have eq := seqPath_injective Γ ((record_iff p w _).mp hc)
    exact ⟨w, hv, eq ▸ h⟩

def second {name : ι → Option ℕ} (x : ι) {a : ℕ} (h : name x = some a) : Ends name :=
  ⟨(x,true), by simp [hasEnd, h]⟩

theorem singleton_class {n : ι → Option ℕ} (u : Ends n) (h : n u.val.1 = none) :
    colourClass (wireColour n) u = {first n u.val.1} := by
  ext ⟨⟨x,s⟩,hs⟩
  change u.val.1 = x ↔ _
  constructor
  · rintro rfl
    cases s
    · rfl
    · simp [hasEnd,h] at hs
  · exact fun eq => (congrArg (fun t : Ends n => t.val.1)
      (Set.mem_singleton_iff.mp eq)).symm

theorem pair_class {n : ι → Option ℕ} (u : Ends n) {a : ℕ} (h : n u.val.1 = some a) :
    colourClass (wireColour n) u = {first n u.val.1, second u.val.1 h} := by
  ext ⟨⟨x,s⟩,hs⟩
  change u.val.1 = x ↔ _
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro rfl
    cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (eq | eq) <;> exact (congrArg (fun t : Ends n => t.val.1) eq).symm

theorem proofGraph_axiomatic (p : Deriv Γ) (u : Vertex p) :
    IsAxiomatic (seqGraph Γ).label (leaf p) (colourClass (wireColour p.varOf) u) := by
  cases h : p.varOf u.val.1 with
  | none =>
    refine Or.inl ⟨_, singleton_class u h, ?_⟩
    rw [leaf_label]
    simp [unitLabel, first, h]
  | some a =>
    refine Or.inr ⟨_, _, ?_, pair_class u h, ?_⟩
    · exact fun e => Bool.false_ne_true (congrArg (fun t : Vertex p => t.val.2) e)
    · rw [leaf_label,leaf_label]
      exact ⟨a,Or.inl (by simp [unitLabel,first,second,h])⟩

/-! A binary inference fuses the two premise graphs. For Mix the two portions are
empty. For conjunction they are the supports of the two principal roots. In particular,
the colouring of the fusion is the sum colouring, up to distributing products over sums. -/

private abbrev NiceGraph {V : Type} (C : SimpleGraph V) (c : Setoid V) :=
  IsCograph C ∧ IsColouring C c ∧ IsNice C c

/-- Transport the hypotheses of Hughes's fusion lemma along a relabelling. -/
private lemma nice_reindex {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {c : Setoid V} {d : Setoid W} (e : V ≃ W)
    (adj : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y))
    (col : ∀ x y, c.r x y ↔ d.r (e x) (e y))
    (h : NiceGraph G c) : NiceGraph H d := by
  have cls (x : V) : colourClass d (e x) = e '' colourClass c x := by
    ext w
    obtain ⟨y, rfl⟩ := e.surjective w
    simp only [Set.mem_image, e.injective.eq_iff, exists_eq_right]
    exact (col x y).symm
  have card (x : V) : (colourClass d (e x)).ncard = (colourClass c x).ncard := by
    rw [cls, Set.ncard_image_of_injective _ e.injective]
  obtain ⟨hG, hc, hsize, hn⟩ := h
  obtain ⟨⟨v⟩, free⟩ := isCograph_iff.mp hG
  refine ⟨isCograph_iff.mpr ⟨⟨e v⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro a b x y
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simpa only [IsP4, ← adj] using free a b x y
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact fun hxy a => hc ((col x y).mpr hxy) ((adj x y).mpr a)
  · intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    exact (card x).le.trans (hsize x)
  · rintro U hU ⟨⟨u, hu⟩, hm⟩
    obtain ⟨u, rfl⟩ := e.surjective u
    apply hn (e ⁻¹' U)
    · intro x hx
      obtain ⟨sz, sub⟩ := hU (e x) hx
      exact ⟨(card x).symm.trans sz, fun y hy => sub ((col x y).mp hy)⟩
    · refine ⟨⟨u, hu⟩, fun x hx => ?_⟩
      obtain ⟨y, ⟨hy, he⟩, uniq⟩ := hm (e x) hx
      obtain ⟨y, rfl⟩ := e.surjective y
      exact ⟨y, ⟨hy, (adj x y).mpr he⟩, fun z hz =>
        e.injective (uniq (e z) ⟨hz.1, (adj x z).mp hz.2⟩)⟩

/-- Edges in all root slots together, still in their stored orientation. -/
private def arcs (s : CP ι Γ) := (flatten s).edges

private lemma arcs_cons (s : CP ι (A :: Γ)) :
    arcs s = s.1.edges + arcs s.2 := by
  simp [arcs, flatten, fork]

private lemma arcs_append (s : CP ι Γ) (t : CP ι Δ) :
    arcs (Forest.append s t) = arcs s + arcs t := by
  induction Γ with
  | nil => exact (zero_add _).symm
  | cons a as ih =>
    rw [arcs_cons (A := a) (Γ := as ++ Δ), arcs_cons s, add_assoc]
    exact congrArg (s.1.edges + ·) (ih s.2)

private lemma arcs_exchange (w : Swap Γ Δ) (s : CP ι Γ) :
    arcs (Forest.exchange w s) = arcs s := by
  induction w with
  | here => simp only [arcs, Forest.exchange, flatten, fork, ite_false, Bool.false_eq_true,
      add_zero, add_left_comm]
  | keep _ ih =>
    rw [arcs_cons, arcs_cons s]
    exact congrArg (s.1.edges + ·) (ih s.2)

lemma direct_rename (e : ι → κ) (p : Deriv Γ) (f : p.Wire → ι) :
    Forest.map (fun _ => Graph.rename e) (direct p f) = direct p (e ∘ f) := by
  induction p with
  | ax | one => rfl
  | ex s p ih =>
    change p.Wire → ι at f
    exact (Forest.map_exchange _ s (direct p f)).trans (congrArg (Forest.exchange s) (ih f))
  | or₀ _ p ih | or₁ _ p ih | or₂ p ih | ctr _ p ih =>
    change p.Wire → ι at f
    simp only [direct]
    erw [← ih f]
    simp only [Forest.map, rename_fork]
    first | rfl | simp [Graph.merge, Graph.rename]; rfl
  | and p q ih ik =>
    change p.Wire ⊕ q.Wire → ι at f
    simp only [direct]
    erw [← ih (f ∘ Sum.inl), ← ik (f ∘ Sum.inr)]
    simp only [Forest.map, rename_fork, Forest.map_append]
    rfl
  | mix p q ih ik => rw [direct, direct, Forest.map_append, ih, ik]; rfl

private lemma arcs_map (p : Deriv Γ) (e : p.Wire → ι) :
    arcs (direct p e) = (arcs (I p)).map (Prod.map (Prod.map e id) (Prod.map e id)) := by
  have h : Forest.map (fun _ => Graph.rename e) (I p) = direct p e := direct_rename e p id
  rw [← h, arcs, flatten_rename]
  rfl

private lemma head_map (p : Deriv (A :: Γ)) (e : p.Wire → ι) :
    (direct p e).1.support = (I p).1.support.map (Prod.map e id) := by
  have h : Forest.map (fun _ => Graph.rename e) (I p) = direct p e := direct_rename e p id
  rw [← h, Forest.map]
  simp [Graph.rename, support, Multiset.map_map, Prod.map]

private lemma head_portion (p : Deriv (A :: Γ)) :
    IsPortion (proofGraph p) {x | x.val ∈ (I p).1.support} := by
  have d := flatten_I_nodup p
  rw [flatten, support_fork, Multiset.nodup_add] at d
  have h : (I p).1.Closed := by
    rw [I_eq_E_EN]
    exact extract_closed A (EN p).1
  have k : (flatten (I p).2).Closed := by
    rw [I_eq_E_EN]
    exact flatten_closed (EN p).2
  intro x y hx e
  change x.val ∈ (I p).1.support at hx
  change (x.val, y.val) ∈ arcs (I p) ∨ (y.val, x.val) ∈ arcs (I p) at e
  rw [arcs_cons, Multiset.mem_add, Multiset.mem_add] at e
  rcases e with (e | e) | (e | e)
  · exact (h e).2
  · exact (Multiset.disjoint_left.mp d.2.2 hx (k e).1).elim
  · exact (h e).1
  · exact (Multiset.disjoint_left.mp d.2.2 hx (k e).2).elim

private abbrev tagL : Token ι → Token (ι ⊕ κ) := Prod.map Sum.inl id
private abbrev tagR : Token κ → Token (ι ⊕ κ) := Prod.map Sum.inr id

private def fusedEdges (p : Deriv Γ) (q : Deriv Δ)
    (s : Multiset (Token p.Wire)) (t : Multiset (Token q.Wire)) :
    Multiset (Token (p.Wire ⊕ q.Wire) × Token (p.Wire ⊕ q.Wire)) :=
  (arcs (I p)).map (Prod.map tagL tagL) + (arcs (I q)).map (Prod.map tagR tagR) +
    (s.map tagL ×ˢ t.map tagR)

private lemma arcs_mix (p : Deriv Γ) (q : Deriv Δ) :
    arcs (I (.mix p q)) = fusedEdges p q 0 0 := by
  change arcs (Forest.append (direct p (Sum.inl (β := q.Wire)))
    (direct q (Sum.inr (α := p.Wire)))) = _
  rw [arcs_append, arcs_map, arcs_map]
  simp [fusedEdges, tagL, tagR]

private lemma arcs_and (p : Deriv (A :: Γ)) (q : Deriv (B :: Δ)) :
    arcs (I (.and p q)) = fusedEdges p q (I p).1.support (I q).1.support := by
  let l := @Sum.inl p.Wire q.Wire
  let r := @Sum.inr p.Wire q.Wire
  rw [arcs_cons]
  change (direct p l).1.edges + (direct q r).1.edges +
    ((direct p l).1.support ×ˢ (direct q r).1.support) +
    arcs (Forest.append (direct p l).2 (direct q r).2) = _
  rw [arcs_append, head_map, head_map, fusedEdges]
  have hl := arcs_map p l
  have hr := arcs_map q r
  rw [arcs_cons] at hl hr
  change _ = (arcs (I p)).map (Prod.map (Prod.map l id) (Prod.map l id)) +
    (arcs (I q)).map (Prod.map (Prod.map r id) (Prod.map r id)) + _
  rw [← hl, ← hr]
  ac_rfl

/-- Live endpoints distribute over the binary axiom supply, including
a premise consisting entirely of singleton classes. -/
def sumEnds (n : ι → Option ℕ) (m : κ → Option ℕ) :
    Ends n ⊕ Ends m ≃ Ends (Sum.elim n m) where
  toFun
    | .inl u => ⟨tagL u.val, u.property⟩
    | .inr v => ⟨tagR v.val, v.property⟩
  invFun
    | ⟨(.inl x,s),h⟩ => .inl ⟨(x,s),h⟩
    | ⟨(.inr y,s),h⟩ => .inr ⟨(y,s),h⟩
  left_inv := by rintro (⟨⟨x,s⟩,h⟩ | ⟨⟨x,s⟩,h⟩) <;> rfl
  right_inv := by rintro ⟨⟨x | x,s⟩,h⟩ <;> rfl

private lemma nice_binary (p : Deriv Γ) (q : Deriv Δ)
    {s : Multiset (Token p.Wire)} {t : Multiset (Token q.Wire)}
    (hs : IsPortion (proofGraph p) {x | x.val ∈ s}) (ht : IsPortion (proofGraph q) {x | x.val ∈ t})
    (hp : NiceGraph (proofGraph p) (wireColour p.varOf))
    (hq : NiceGraph (proofGraph q) (wireColour q.varOf))
    (C : SimpleGraph (Ends (Sum.elim p.varOf q.varOf)))
    (hc : ∀ u v, C.Adj u v ↔ (u.val, v.val) ∈ fusedEdges p q s t ∨ (v.val, u.val) ∈ fusedEdges p q s t) :
    NiceGraph C (wireColour (Sum.elim p.varOf q.varOf)) := by
  have h := fusion_nice_cograph hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2 hs ht
  refine nice_reindex (sumEnds p.varOf q.varOf) ?_ ?_ h
  · have el (u) : ((sumEnds p.varOf q.varOf) (.inl u)).val = tagL u.val := rfl
    have er (v) : ((sumEnds p.varOf q.varOf) (.inr v)).val = tagR v.val := rfl
    have ll (x y : Token p.Wire) :
        (tagL x, tagL y) ∈ (arcs (I p)).map
          (Prod.map (tagL (κ := q.Wire)) (tagL (κ := q.Wire))) ↔
          (x, y) ∈ arcs (I p) :=
      map_mem ((Sum.inl_injective.prodMap Function.injective_id).prodMap
        (Sum.inl_injective.prodMap Function.injective_id)) (arcs (I p)) (x, y)
    have rr (x y : Token q.Wire) :
        (tagR x, tagR y) ∈ (arcs (I q)).map
          (Prod.map (tagR (ι := p.Wire)) (tagR (ι := p.Wire))) ↔
          (x, y) ∈ arcs (I q) :=
      map_mem ((Sum.inr_injective.prodMap Function.injective_id).prodMap
        (Sum.inr_injective.prodMap Function.injective_id)) (arcs (I q)) (x, y)
    rintro (⟨⟨x, i⟩,_⟩ | ⟨⟨x, i⟩,_⟩) (⟨⟨y, j⟩,_⟩ | ⟨⟨y, j⟩,_⟩) <;>
      simp only [hc, el, er, fusedEdges, Multiset.mem_add, ll, rr] <;>
      simp [Multiset.mem_map, tagL, tagR, Prod.map, proofGraph, Linked, arcs]
  · rintro (⟨⟨x, i⟩,_⟩ | ⟨⟨x, i⟩,_⟩) (⟨⟨y, j⟩,_⟩ | ⟨⟨y, j⟩,_⟩)
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact iff_of_false id (by intro h; cases h)
    · exact iff_of_false id (by intro h; cases h)
    · exact ⟨congrArg Sum.inr, Sum.inr.inj⟩

private lemma nice_unary (p : Deriv Γ) (hp : NiceGraph (proofGraph p) (wireColour p.varOf))
    (C : SimpleGraph (Vertex p)) (s : CP p.Wire Δ) (he : arcs s = arcs (I p))
    (hc : ∀ u v, C.Adj u v ↔ (flatten s).Linked u.val v.val) :
    NiceGraph C (wireColour p.varOf) := by
  have eq : C = proofGraph p := by
    ext x y
    rw [hc]
    change ((x.val, y.val) ∈ arcs s ∨ (y.val, x.val) ∈ arcs s) ↔ ((x.val, y.val) ∈ arcs (I p) ∨ (y.val, x.val) ∈ arcs (I p))
    rw [he]
  exact eq.symm ▸ hp

/-- Niceness uses the fusion lemma of the Annals formalisation. The unary rules
change the target of the map but do not change the coloured source graph. -/
theorem proofGraph_nice (p : Deriv Γ) :
    IsCograph (proofGraph p) ∧ IsColouring (proofGraph p) (wireColour p.varOf) ∧
      IsNice (proofGraph p) (wireColour p.varOf) := by
  induction p with
  | ax a =>
    have h : proofGraph (.ax a) = ⊥ := by
      ext x y
      simp [proofGraph, Linked, I, direct, flatten, fork, empty, point]
    rw [h]
    refine ⟨isCograph_iff.mpr ⟨⟨first _ ()⟩, p4Free_bot⟩, fun _ _ _ e =>
      (SimpleGraph.bot_adj _ _).mp e, isNice_bot ?_⟩
    intro x
    rw [pair_class x (a := a) rfl, Set.ncard_pair]
    exact fun e => Bool.false_ne_true (congrArg (fun t : Vertex (.ax a) => t.val.2) e)
  | one =>
    have h : proofGraph .one = ⊥ := by
      ext x y
      simp [proofGraph, Linked, I, direct, flatten, fork, empty, point]
    rw [h]
    refine ⟨isCograph_iff.mpr ⟨⟨first _ ()⟩, p4Free_bot⟩, fun _ _ _ e =>
      (SimpleGraph.bot_adj _ _).mp e, isNice_bot ?_⟩
    intro x
    rw [singleton_class x rfl, Set.ncard_singleton]
    exact Nat.le_succ _
  | ex s p ih =>
    exact nice_unary p ih _ (I (.ex s p)) (arcs_exchange s (I p)) (fun _ _ => Iff.rfl)
  | or₀ B p ih =>
    refine nice_unary p ih _ (I (.or₀ B p)) ?_ (fun _ _ => Iff.rfl)
    simp [arcs, I, direct, flatten, fork, empty]
    rfl
  | or₁ A p ih =>
    refine nice_unary p ih _ (I (.or₁ A p)) ?_ (fun _ _ => Iff.rfl)
    simp [arcs, I, direct, flatten, fork, empty]
    rfl
  | or₂ p ih =>
    refine nice_unary p ih _ (I (.or₂ p)) ?_ (fun _ _ => Iff.rfl)
    simp [arcs, I, direct, flatten, fork]
    exact add_assoc _ _ _
  | ctr c p ih =>
    refine nice_unary p ih _ (I (.ctr c p)) ?_ (fun _ _ => Iff.rfl)
    simp [arcs, I, direct, flatten, fork, Graph.merge]
    exact add_assoc _ _ _
  | and p q ih ik =>
    refine nice_binary p q (head_portion p) (head_portion q) ih ik _ ?_
    intro u v
    rw [← arcs_and]
    exact Iff.rfl
  | mix p q ih ik =>
    refine nice_binary p q (s := 0) (t := 0) ?_ ?_ ih ik _ ?_
    · exact fun _ _ h => (Multiset.notMem_zero _ h).elim
    · exact fun _ _ h => (Multiset.notMem_zero _ h).elim
    · intro u v
      rw [← arcs_mix]
      exact Iff.rfl

/-- The very same graph, colouring and leaf map satisfy Hughes's Definition 4.1. -/
noncomputable def toCombinatorialProof (p : Deriv Γ) :
    PWS.CombinatorialProof (seqGraph Γ).G (seqGraph Γ).label where
  W := Vertex p
  C := proofGraph p
  colouring := wireColour p.varOf
  h := leaf p
  isCograph := (proofGraph_nice p).1
  isColouring := (proofGraph_nice p).2.1
  isNice := (proofGraph_nice p).2.2
  isSkewFibration := proofGraph_skew p
  axiomatic := proofGraph_axiomatic p

@[simp] theorem toCombinatorialProof_data (p : Deriv Γ) :
    (toCombinatorialProof p).toData = toData p := rfl

theorem annalsIso_iff_netIso (p q : Deriv Γ) :
    (toCombinatorialProof p).toData.Iso (toCombinatorialProof q).toData ↔ NetIso (EN p) (EN q) :=
  cpDataIso_iff_netIso p q

lemma seqGraph_p4Free (Γ : Seq) : P4Free (seqGraph Γ).G := by
  induction Γ with
  | nil => exact p4Free_bot
  | cons a _ ih => exact (toFm a).p4Free_toGraph.gUnion ih

lemma seqGraph_isCograph (p : Deriv Γ) : IsCograph (seqGraph Γ).G := by
  obtain ⟨u⟩ := (isCograph_iff.mp (proofGraph_nice p).1).1
  exact isCograph_iff.mpr ⟨⟨leaf p u⟩, seqGraph_p4Free Γ⟩

/-- Annals Theorem 5.1 applied to the translation of the given derivation. -/
theorem seqGraph_true (p : Deriv Γ) : GraphTrue (seqGraph Γ).G (seqGraph Γ).label :=
  combinatorial_soundness (seqGraph_isCograph p) (toCombinatorialProof p)

private lemma seqGraph_falsified (Γ : Seq) (f : ℕ → Bool) :
    Falsified f (seqGraph Γ).G (seqGraph Γ).label ↔
      ∀ a ∈ Γ, (toFm a).eval f = false := by
  induction Γ with
  | nil =>
    refine ⟨fun _ => by simp, fun _ => ⟨Set.univ, ⟨?_, ?_⟩, ?_⟩⟩
    · intro v
      exact Empty.elim v
    · exact fun _ _ _ => Set.subset_univ _
    · intro v
      exact Empty.elim v
  | cons a as ih =>
    change Falsified f (gUnion (toFm a).toGraph.G (seqGraph as).G)
      (Sum.elim (toFm a).toGraph.label (seqGraph as).label) ↔ _
    rw [falsified_gUnion, ← ((toFm a).eval_iff_falsified f).1, ih]
    simp

/-- Every valuation satisfies some formula of a derivable LK* sequent. -/
theorem sequent_valid (p : Deriv Γ) (f : ℕ → Bool) : ∃ a ∈ Γ, (toFm a).eval f = true := by
  by_contra h
  apply (graphTrue_iff_forall_not_falsified.mp (seqGraph_true p)) f
  apply (seqGraph_falsified Γ f).mpr
  intro a ha
  exact Bool.eq_false_iff.mpr (fun e => h ⟨a, ha, e⟩)

end PWS.LKStar.Units
