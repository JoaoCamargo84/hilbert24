import ProofsWithoutSyntax.LKStarUnitRecovery
import ProofsWithoutSyntax.LKStarAnnals

/-! G7a. Fixed leaf addresses, typing and skew lifting, including unhit constant leaves. -/

namespace PWS.LKStar.Units

variable {Γ Δ : Seq} {A B : Formula} {ι κ : Type}

/-! ## The proposition and its leaf addresses -/

def toFm : Formula → PWS.Formula ℕ
  | .top => .tt
  | .bot => .ff
  | .lit a false => .var a
  | .lit a true => .not (.var a)
  | .conj a b => .and (toFm a) (toFm b)
  | .disj a b => .or (toFm a) (toFm b)

def seqGraph : Seq → LGraph ℕ
  | [] => { V := Empty, G := ⊥, label := Empty.elim }
  | a :: as => (toFm a).toGraph.union (seqGraph as)

instance Deriv.wireFintype : {Γ : Seq} → (p : Deriv Γ) → Fintype p.Wire
  | _, .ax _ | _, .one => inferInstanceAs (Fintype Unit)
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => p.wireFintype
  | _, .and p q | _, .mix p q =>
    letI := p.wireFintype
    letI := q.wireFintype
    inferInstanceAs (Fintype (p.Wire ⊕ q.Wire))

instance Deriv.wireDecidableEq : {Γ : Seq} → (p : Deriv Γ) → DecidableEq p.Wire
  | _, .ax _ | _, .one => inferInstanceAs (DecidableEq Unit)
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => p.wireDecidableEq
  | _, .and p q | _, .mix p q =>
    letI := p.wireDecidableEq
    letI := q.wireDecidableEq
    inferInstanceAs (DecidableEq (p.Wire ⊕ q.Wire))

private def branchPath {α β : Type} (f : α → Path) (g : β → Path) : α ⊕ β → Path
  | .inl x => false :: f x
  | .inr y => true :: g y

private lemma branchPath_inj {α β : Type} {f : α → Path} {g : β → Path}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (branchPath f g) := by
  rintro (x | x) (y | y) h <;> simp [branchPath] at h ⊢
  exacts [hf h, hg h]

def fmPath : (a : Formula) → (toFm a).toGraph.V → Path
  | .top | .bot | .lit _ _ => fun _ => []
  | .conj a b | .disj a b => branchPath (fmPath a) (fmPath b)

/-- Root slot i is encoded by i right steps and one left step. -/
def seqPath : (Γ : Seq) → (seqGraph Γ).V → Path
  | [] => Empty.elim
  | a :: as => branchPath (fmPath a) (seqPath as)

lemma fmPath_injective (a : Formula) : Function.Injective (fmPath a) := by
  induction a with
  | top | bot => exact fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  | lit a b => cases b <;> exact fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  | conj _ _ ih ik | disj _ _ ih ik => exact branchPath_inj ih ik

lemma seqPath_injective (Γ : Seq) : Function.Injective (seqPath Γ) := by
  induction Γ with
  | nil => exact fun x => Empty.elim x
  | cons a _ ih => exact branchPath_inj (fmPath_injective a) ih

/-- Flattening adds slot prefixes to paths. It adds no edges between roots. -/
def flatten : {Γ : Seq} → CP ι Γ → Graph ι
  | [], _ => .empty
  | _ :: _, g => .fork false g.1 (flatten g.2)

lemma flatten_support (g : CP ι Γ) : (flatten g).support = tokens g := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => rw [flatten, Graph.support_fork, ih]; rfl

lemma flatten_rename (e : ι → κ) (g : CP ι Γ) :
    flatten (Forest.map (fun _ => Graph.rename e) g) = (flatten g).rename e := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih =>
    change Graph.fork false (g.1.rename e) (flatten (Forest.map (fun _ => Graph.rename e) g.2)) =
      (Graph.fork false g.1 (flatten g.2)).rename e
    rw [Graph.rename_fork, ih]

lemma flatten_closed (n : Net ι Γ) : (flatten (E n)).Closed := by
  induction Γ with
  | nil => exact Graph.closed_empty
  | cons a _ ih => exact (extract_closed a n.1).fork (ih n.2) false

lemma flatten_inj {m n : Net ι Γ} (nd : (flatten (E m)).support.Nodup)
    (h : flatten (E m) = flatten (E n)) : E m = E n := by
  induction Γ with
  | nil => rfl
  | cons a _ ih =>
    obtain ⟨hl, hr⟩ := Graph.fork_injective (b := false) (extract_closed a m.1)
      (flatten_closed m.2) (extract_closed a n.1) (flatten_closed n.2) nd h
    rw [flatten, Graph.support_fork, Multiset.nodup_add] at nd
    exact Prod.ext hl (ih nd.2.1 hr)

/-! ## Invariants for fragments of the translation -/

end PWS.LKStar.Units

namespace PWS.LKStar.Graph

variable {ι : Type}

def unitLabel (name : ι → Option ℕ) (u : Token ι) : Atom ℕ :=
  match name u.1 with
  | none => .one
  | some a => if u.2 then .neg a else .pos a

variable {g k : Graph ι} {X Y : LGraph ℕ} {f : X.V → Path} {j : Y.V → Path}
  {name : ι → Option ℕ}

/-- Local information before choosing a total vertex map. The lifting property is
stated only for records present in this fragment, so it also covers a missing disjunct. -/
structure UnitRealises (g : Graph ι) (name : ι → Option ℕ) (X : LGraph ℕ) (f : X.V → Path) : Prop where
  typed : ∀ ⦃u s⦄, (u, s) ∈ g.vertices → ∃ a, f a = s ∧ X.label a = unitLabel name u
  simple : g.edges.Nodup
  edge : ∀ ⦃u v⦄, (u, v) ∈ g.edges → ∃ a b,
    (u, f a) ∈ g.vertices ∧ (v, f b) ∈ g.vertices ∧ Before (f a) (f b) ∧ X.G.Adj a b
  lift : ∀ ⦃u a⦄, (u, f a) ∈ g.vertices → ∀ b, X.G.Adj a b →
    ∃ v c, (v, f c) ∈ g.vertices ∧ g.Linked u v ∧ ¬ X.G.Adj c b

lemma UnitRealises.closed (h : g.UnitRealises name X f) : g.Closed := by
  intro x y e
  obtain ⟨a, b, ha, hb, _⟩ := h.edge e
  exact ⟨mem_support.mpr ⟨_, ha⟩, mem_support.mpr ⟨_, hb⟩⟩

lemma unit_empty : (empty : Graph ι).UnitRealises name X f := by
  constructor <;> simp [empty]

private lemma simple_add (hg : g.UnitRealises name X f) (hk : k.UnitRealises name Y j)
    (d : Disjoint g.support k.support) : (g.edges + k.edges).Nodup := by
  refine Multiset.nodup_add.mpr ⟨hg.simple, hk.simple, Multiset.disjoint_left.mpr ?_⟩
  rintro ⟨u, v⟩ e e'
  exact Multiset.disjoint_left.mp d (hg.closed e).1 (hk.closed e').1

lemma UnitRealises.merge (hg : g.UnitRealises name X f) (hk : k.UnitRealises name X f)
    (d : Disjoint g.support k.support) : (g.merge k).UnitRealises name X f := by
  constructor
  · intro u s h
    exact (Multiset.mem_add.mp h).elim (fun h => hg.typed h) (fun h => hk.typed h)
  · exact simple_add hg hk d
  · intro u v e
    rcases Multiset.mem_add.mp e with e | e
    · obtain ⟨a, b, ha, hb, h⟩ := hg.edge e
      exact ⟨a, b, Multiset.mem_add.mpr (.inl ha), Multiset.mem_add.mpr (.inl hb), h⟩
    · obtain ⟨a, b, ha, hb, h⟩ := hk.edge e
      exact ⟨a, b, Multiset.mem_add.mpr (.inr ha), Multiset.mem_add.mpr (.inr hb), h⟩
  · intro u a ha b hab
    rcases Multiset.mem_add.mp ha with ha | ha
    · obtain ⟨v, c, hc, hv, h⟩ := hg.lift ha b hab
      exact ⟨v, c, Multiset.mem_add.mpr (.inl hc), by
        simp only [Linked, Graph.merge, Multiset.mem_add] at hv ⊢; tauto, h⟩
    · obtain ⟨v, c, hc, hv, h⟩ := hk.lift ha b hab
      exact ⟨v, c, Multiset.mem_add.mpr (.inr hc), by
        simp only [Linked, Graph.merge, Multiset.mem_add] at hv ⊢; tauto, h⟩

/-- Every target vertex has a non-neighbour in the image of a nonempty fragment.
If the first choice is adjacent, take its skew lift. -/
private lemma avoid (hg : g.UnitRealises name X f) (hne : ∃ x, x ∈ g.support) (b : X.V) :
    ∃ v c, (v, f c) ∈ g.vertices ∧ ¬ X.G.Adj c b := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨s, hs⟩ := mem_support.mp hu
  obtain ⟨a, rfl, _⟩ := hg.typed hs
  by_cases e : X.G.Adj a b
  · obtain ⟨v, c, hc, _, h⟩ := hg.lift hs b e
    exact ⟨v, c, hc, h⟩
  · exact ⟨u, a, hs, e⟩

private def branch (b : Bool) (X Y : LGraph ℕ) : LGraph ℕ where
  V := X.V ⊕ Y.V
  G := if b then gJoin X.G Y.G else gUnion X.G Y.G
  label := Sum.elim X.label Y.label

private lemma inl_adj {b : Bool} {x y : X.V} :
    (branch b X Y).G.Adj (.inl x) (.inl y) ↔ X.G.Adj x y := by
  cases b <;> exact Iff.rfl

private lemma inr_adj {b : Bool} {x y : Y.V} :
    (branch b X Y).G.Adj (.inr x) (.inr y) ↔ Y.G.Adj x y := by
  cases b <;> exact Iff.rfl

private lemma cross_adj {b : Bool} {x : X.V} {y : Y.V} :
    (branch b X Y).G.Adj (.inl x) (.inr y) ↔ b = true := by
  cases b <;> simp [branch]

private lemma left_record {u : Token ι} {s : Path} {b : Bool} :
    (u, false :: s) ∈ (fork b g k).vertices ↔ (u, s) ∈ g.vertices := by
  simp [fork, Multiset.mem_map]

private lemma right_record {u : Token ι} {s : Path} {b : Bool} :
    (u, true :: s) ∈ (fork b g k).vertices ↔ (u, s) ∈ k.vertices := by
  simp [fork, Multiset.mem_map]

private lemma across {u v : Token ι} (hu : u ∈ g.support) (hv : v ∈ k.support) :
    (u, v) ∈ (fork true g k).edges :=
  Multiset.mem_add.mpr (.inr (Multiset.mem_product.mpr ⟨hu, hv⟩))

private lemma simple_fork (hg : g.UnitRealises name X f) (hk : k.UnitRealises name Y j)
    (d : Disjoint g.support k.support) (ng : g.support.Nodup) (nk : k.support.Nodup)
    (b : Bool) : (fork b g k).edges.Nodup := by
  cases b
  · simpa [fork] using simple_add hg hk d
  · refine Multiset.nodup_add.mpr ⟨simple_add hg hk d, ng.product nk,
      Multiset.disjoint_left.mpr ?_⟩
    rintro ⟨u, v⟩ e e'
    obtain ⟨hu, hv⟩ := Multiset.mem_product.mp e'
    rcases Multiset.mem_add.mp e with e | e
    · exact Multiset.disjoint_left.mp d (hg.closed e).2 hv
    · exact Multiset.disjoint_left.mp d hu (hk.closed e).1

private lemma unit_fork (b : Bool) (hg : g.UnitRealises name X f) (hk : k.UnitRealises name Y j)
    (nd : (fork b g k).support.Nodup)
    (active : b = true → (∃ u, u ∈ g.support) ∧ (∃ v, v ∈ k.support)) :
    (fork b g k).UnitRealises name (branch b X Y) (Units.branchPath f j) := by
  rw [support_fork, Multiset.nodup_add] at nd
  constructor
  · intro u s h
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨⟨x, p⟩, hp, e⟩ := Multiset.mem_map.mp h
      cases e
      obtain ⟨a, rfl, ha⟩ := hg.typed hp
      exact ⟨.inl a, rfl, ha⟩
    · obtain ⟨⟨x, p⟩, hp, e⟩ := Multiset.mem_map.mp h
      cases e
      obtain ⟨a, rfl, ha⟩ := hk.typed hp
      exact ⟨.inr a, rfl, ha⟩
  · exact simple_fork hg hk nd.2.2 nd.1 nd.2.1 b
  · intro u v e
    rcases Multiset.mem_add.mp e with e | e
    · rcases Multiset.mem_add.mp e with e | e
      · obtain ⟨a, c, ha, hc, lt, h⟩ := hg.edge e
        exact ⟨.inl a, .inl c, left_record.mpr ha, left_record.mpr hc, lt, inl_adj.mpr h⟩
      · obtain ⟨a, c, ha, hc, lt, h⟩ := hk.edge e
        exact ⟨.inr a, .inr c, right_record.mpr ha, right_record.mpr hc, lt, inr_adj.mpr h⟩
    · cases b
      · exact (Multiset.notMem_zero _ e).elim
      · obtain ⟨hu, hv⟩ := Multiset.mem_product.mp e
        obtain ⟨s, hs⟩ := mem_support.mp (show u ∈ g.support from hu)
        obtain ⟨t, ht⟩ := mem_support.mp (show v ∈ k.support from hv)
        obtain ⟨a, rfl, _⟩ := hg.typed hs
        obtain ⟨c, rfl, _⟩ := hk.typed ht
        exact ⟨.inl a, .inr c, left_record.mpr hs, right_record.mpr ht, trivial,
          cross_adj.mpr rfl⟩
  · rintro u (a | a) ha (c | c) e
    · obtain ⟨v, w, hw, hv, h⟩ := hg.lift (left_record.mp ha) c (inl_adj.mp e)
      exact ⟨v, .inl w, left_record.mpr hw, by
        simp only [Linked, fork, Multiset.mem_add] at hv ⊢; tauto, fun z => h (inl_adj.mp z)⟩
    · obtain rfl := cross_adj.mp e
      obtain ⟨v, w, hw, h⟩ := avoid hk (active rfl).2 c
      exact ⟨v, .inr w, right_record.mpr hw, Or.inl (across
        (mem_support.mpr ⟨_, left_record.mp ha⟩) (mem_support.mpr ⟨_, hw⟩)), h⟩
    · obtain rfl := cross_adj.mp e.symm
      obtain ⟨v, w, hw, h⟩ := avoid hg (active rfl).1 c
      exact ⟨v, .inl w, left_record.mpr hw, Or.inr (across
        (mem_support.mpr ⟨_, hw⟩) (mem_support.mpr ⟨_, right_record.mp ha⟩)), h⟩
    · obtain ⟨v, w, hw, hv, h⟩ := hk.lift (right_record.mp ha) c (inr_adj.mp e)
      exact ⟨v, .inr w, right_record.mpr hw, by
        simp only [Linked, fork, Multiset.mem_add] at hv ⊢; tauto, fun z => h (inr_adj.mp z)⟩

end PWS.LKStar.Graph

namespace PWS.LKStar.Units

variable {Γ Δ : Seq} {A B : Formula} {ι κ : Type}

/-! ## Tracking the labels through a derivation -/

open Graph

private def RootOK (name : ι → Option ℕ) (a : Formula) (g : Graph ι) : Prop :=
  (∃ u, u ∈ g.support) ∧ (g.support.Nodup → g.UnitRealises name (toFm a).toGraph (fmPath a))

private def RootsOK (name : ι → Option ℕ) : {Γ : Seq} → CP ι Γ → Prop
  | [], _ => True
  | a :: _, g => RootOK name a g.1 ∧ RootsOK name g.2

variable {name : ι → Option ℕ} {g k : Graph ι}

private lemma point_ok (x : ι) (s : Bool) {a : ℕ} (hx : name x = some a) :
    RootOK name (.lit a s) (point x s) := by
  refine ⟨⟨(x, s), by simp [support, point]⟩, fun _ => ?_⟩
  constructor
  · intro u t h
    have he : (u, t) = ((x, s), []) := Multiset.mem_singleton.mp h
    cases he
    cases s <;> refine ⟨(), rfl, ?_⟩ <;> simp [unitLabel, hx] <;> rfl
  · exact Multiset.nodup_zero
  · intro u v e
    exact (Multiset.notMem_zero _ e).elim
  · intro u a _ b e
    cases s <;> exact (e.ne (Subsingleton.elim (α := Unit) a b)).elim

private lemma one_ok (x : ι) (hx : name x = none) :
    RootOK name .top (point x false) := by
  refine ⟨⟨(x, false), by simp [support, point]⟩, fun _ => ?_⟩
  constructor
  · intro u t h
    have he : (u, t) = ((x, false), []) := Multiset.mem_singleton.mp h
    cases he
    exact ⟨(), rfl, by simp [unitLabel, hx]; rfl⟩
  · exact Multiset.nodup_zero
  · intro u v e
    exact (Multiset.notMem_zero _ e).elim
  · intro u a _ b e
    exact (e.ne (Subsingleton.elim (α := Unit) a b)).elim

private lemma RootOK.orLeft (hg : RootOK name A g) :
    RootOK name (.disj A B) (fork false g empty) := by
  refine ⟨?_, fun nd => ?_⟩
  · simpa only [support_fork, support_empty, add_zero] using hg.1
  · exact unit_fork false (hg.2 (by simpa using nd))
      (unit_empty (X := (toFm B).toGraph) (f := fmPath B)) nd (by simp)

private lemma RootOK.orRight (hk : RootOK name B k) :
    RootOK name (.disj A B) (fork false empty k) := by
  refine ⟨?_, fun nd => ?_⟩
  · simpa only [support_fork, support_empty, zero_add] using hk.1
  · exact unit_fork false (unit_empty (X := (toFm A).toGraph) (f := fmPath A))
      (hk.2 (by simpa using nd)) nd (by simp)

private lemma RootOK.both (hg : RootOK name A g) (hk : RootOK name B k) (b : Bool) :
    RootOK name (if b then .conj A B else .disj A B) (fork b g k) := by
  refine ⟨?_, fun nd => ?_⟩
  · obtain ⟨u, hu⟩ := hg.1
    exact ⟨u, by rw [support_fork]; exact Multiset.mem_add.mpr (.inl hu)⟩
  · have d := Multiset.nodup_add.mp ((support_fork b g k) ▸ nd :
      (g.support + k.support).Nodup)
    have r := unit_fork b (hg.2 d.1) (hk.2 d.2.1) nd (fun _ => ⟨hg.1, hk.1⟩)
    cases b <;> exact r

private lemma RootOK.merge (hg : RootOK name A g) (hk : RootOK name A k) :
    RootOK name A (g.merge k) := by
  obtain ⟨u, hu⟩ := hg.1
  refine ⟨⟨u, by rw [support_merge]; exact Multiset.mem_add.mpr (.inl hu)⟩, fun nd => ?_⟩
  rw [support_merge, Multiset.nodup_add] at nd
  exact (hg.2 nd.1).merge (hk.2 nd.2.1) nd.2.2

private lemma RootsOK.append {s : CP ι Γ} {t : CP ι Δ}
    (hs : RootsOK name s) (ht : RootsOK name t) : RootsOK name (Forest.append s t) := by
  induction Γ with
  | nil => exact ht
  | cons _ _ ih => exact ⟨hs.1, ih hs.2⟩

private lemma RootsOK.exchange (w : Swap Γ Δ) {s : CP ι Γ} (hs : RootsOK name s) :
    RootsOK name (Forest.exchange w s) := by
  induction w with
  | here => exact ⟨hs.2.1, hs.1, hs.2.2⟩
  | keep _ ih => exact ⟨hs.1, ih hs.2⟩

private lemma direct_ok (p : Deriv Γ) (f : p.Wire → ι)
    (h : ∀ x, name (f x) = p.varOf x) : RootsOK name (direct p f) := by
  induction p with
  | one => exact ⟨one_ok _ (h ()), trivial⟩
  | ax a => exact ⟨point_ok _ _ (h ()), point_ok _ _ (h ()), trivial⟩
  | ex s p ih => exact (ih f h).exchange s
  | or₀ _ p ih => exact ⟨(ih f h).1.orLeft, (ih f h).2⟩
  | or₁ _ p ih => exact ⟨(ih f h).1.orRight, (ih f h).2⟩
  | or₂ p ih =>
    have u := ih f h
    exact ⟨u.1.both u.2.1 false, u.2.2⟩
  | ctr _ p ih =>
    have u := ih f h
    exact ⟨u.1.merge u.2.1, u.2.2⟩
  | and p q ih ik =>
    have u := ih (f ∘ Sum.inl) (fun x => h (.inl x))
    have v := ik (f ∘ Sum.inr) (fun x => h (.inr x))
    exact ⟨u.1.both v.1 true, u.2.append v.2⟩
  | mix p q ih ik =>
    exact (ih (f ∘ Sum.inl) (fun x => h (.inl x))).append
      (ik (f ∘ Sum.inr) (fun x => h (.inr x)))

private lemma realise_flat {s : CP ι Γ} (hs : RootsOK name s)
    (nd : (flatten s).support.Nodup) :
    (flatten s).UnitRealises name (seqGraph Γ) (seqPath Γ) := by
  induction Γ with
  | nil => exact unit_empty
  | cons a as ih =>
    have d := nd
    rw [flatten, support_fork, Multiset.nodup_add] at d
    exact unit_fork false (hs.1.2 d.1) (ih hs.2 d.2.1) nd (by simp)

lemma flatten_I_nodup (p : Deriv Γ) : (flatten (I p)).support.Nodup := by
  rw [flatten_support, I_eq_E_EN]
  exact EN_nodup p

theorem I_realises (p : Deriv Γ) :
    (flatten (I p)).UnitRealises p.varOf (seqGraph Γ) (seqPath Γ) :=
  realise_flat (direct_ok p id (fun _ => rfl)) (flatten_I_nodup p)

theorem I_edges_nodup (p : Deriv Γ) : (flatten (I p)).edges.Nodup :=
  (I_realises p).simple

theorem I_record_unique (p : Deriv Γ) {u : Token p.Wire} {s t : Path}
    (hs : (u, s) ∈ (flatten (I p)).vertices) (ht : (u, t) ∈ (flatten (I p)).vertices) : s = t := by
  have nd := flatten_I_nodup p
  have nv := Multiset.Nodup.of_map Prod.fst nd
  exact congrArg Prod.snd ((Multiset.nodup_map_iff_inj_on nv).mp nd _ hs _ ht rfl)

theorem I_support_iff (p : Deriv Γ) (u : Token p.Wire) :
    u ∈ (flatten (I p)).support ↔ hasEnd (p.varOf u.1) u.2 = true := by
  rcases u with ⟨x,s⟩
  rw [flatten_support, ← Multiset.count_pos, I_count_token]
  cases hasEnd (p.varOf x) s <;> simp

theorem I_has_leaf (p : Deriv Γ) (u : Vertex p) :
    ∃! a, (u.val, seqPath Γ a) ∈ (flatten (I p)).vertices := by
  have hu := (I_support_iff p u.val).mpr u.property
  obtain ⟨s, hs⟩ := mem_support.mp hu
  obtain ⟨a, rfl, _⟩ := (I_realises p).typed hs
  exact ⟨a, hs, fun _ h => seqPath_injective Γ (I_record_unique p h hs)⟩

/-- The actual vertex in the disjoint union specified by the unique record of u. -/
noncomputable def leaf (p : Deriv Γ) (u : Vertex p) : (seqGraph Γ).V :=
  Classical.choose (I_has_leaf p u)

lemma leaf_record (p : Deriv Γ) (u : Vertex p) :
    (u.val, seqPath Γ (leaf p u)) ∈ (flatten (I p)).vertices :=
  (Classical.choose_spec (I_has_leaf p u)).1

lemma record_iff (p : Deriv Γ) (u : Vertex p) (s : Path) :
    (u.val, s) ∈ (flatten (I p)).vertices ↔ s = seqPath Γ (leaf p u) :=
  ⟨fun h => I_record_unique p h (leaf_record p u), fun h => h.symm ▸ leaf_record p u⟩

lemma leaf_label (p : Deriv Γ) (u : Vertex p) :
    (seqGraph Γ).label (leaf p u) = unitLabel p.varOf u.val := by
  obtain ⟨a, e, h⟩ := (I_realises p).typed (leaf_record p u)
  rwa [seqPath_injective Γ e] at h

lemma edge_leaves (p : Deriv Γ) {u v : Vertex p} (e : (u.val, v.val) ∈ (flatten (I p)).edges) :
    Before (seqPath Γ (leaf p u)) (seqPath Γ (leaf p v)) ∧
    (seqGraph Γ).G.Adj (leaf p u) (leaf p v) := by
  obtain ⟨a, b, ha, hb, h⟩ := (I_realises p).edge e
  rwa [seqPath_injective Γ ((record_iff p u _).mp ha),
    seqPath_injective Γ ((record_iff p v _).mp hb)] at h

theorem no_zero (p : Deriv Γ) (u : Vertex p) :
    (seqGraph Γ).label (leaf p u) ≠ .zero := by
  rw [leaf_label, unitLabel]
  cases p.varOf u.val.1 <;> cases u.val.2 <;> simp

end PWS.LKStar.Units
