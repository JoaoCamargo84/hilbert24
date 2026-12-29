import ProofsWithoutSyntax.Main
import ProofsWithoutSyntax.LKStarRecovery

/-!
# Unit-free LK* and Hughes's Definition 4.1

The vertices of the proposition are actual occurrences in a disjoint union of labelled
graphs. The vertices of the proof are the two ends of each axiom. We compare proofs by
arbitrary bijections over the proposition, preserving adjacency and the colouring.

A path through the union records a root slot and then a path within that formula. The
auxiliary flattened graph uses these paths to relate the multisets in `I` to a simple graph.
-/

namespace PWS

/-- The data fields of an Annals combinatorial proof, over a fixed labelled graph. -/
structure CPData {V ι : Type*} (P : SimpleGraph V) (ℓ : V → Atom ι) where
  W : Type
  [instFintype : Fintype W]
  C : SimpleGraph W
  colouring : Setoid W
  h : W → V

attribute [instance] CPData.instFintype

variable {V ι : Type*} {P : SimpleGraph V} {ℓ : V → Atom ι}

/-- Isomorphism over the identity on the proposition. -/
def CPData.Iso (X Y : CPData P ℓ) : Prop :=
  ∃ φ : X.W ≃ Y.W,
    (∀ u v, X.C.Adj u v ↔ Y.C.Adj (φ u) (φ v)) ∧
    (∀ u v, X.colouring.r u v ↔ Y.colouring.r (φ u) (φ v)) ∧
    (∀ u, Y.h (φ u) = X.h u)

def CombinatorialProof.toData (p : CombinatorialProof P ℓ) : CPData P ℓ where
  W := p.W
  C := p.C
  colouring := p.colouring
  h := p.h

end PWS

namespace PWS.LKStar

variable {Γ Δ : Seq} {A B : Formula} {ι κ : Type}

/-! ## The proposition and its leaf addresses -/

def toFm : Formula → PWS.Formula ℕ
  | .lit a false => .var a
  | .lit a true => .not (.var a)
  | .conj a b => .and (toFm a) (toFm b)
  | .disj a b => .or (toFm a) (toFm b)

def seqGraph : Seq → LGraph ℕ
  | [] => { V := Empty, G := ⊥, label := Empty.elim }
  | a :: as => (toFm a).toGraph.union (seqGraph as)

instance Deriv.wireFintype : {Γ : Seq} → (p : Deriv Γ) → Fintype p.Wire
  | _, .ax _ => inferInstanceAs (Fintype Unit)
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => p.wireFintype
  | _, .and p q | _, .mix p q =>
    letI := p.wireFintype
    letI := q.wireFintype
    inferInstanceAs (Fintype (p.Wire ⊕ q.Wire))

instance Deriv.wireDecidableEq : {Γ : Seq} → (p : Deriv Γ) → DecidableEq p.Wire
  | _, .ax _ => inferInstanceAs (DecidableEq Unit)
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => p.wireDecidableEq
  | _, .and p q | _, .mix p q =>
    letI := p.wireDecidableEq
    letI := q.wireDecidableEq
    inferInstanceAs (DecidableEq (p.Wire ⊕ q.Wire))

/-- The variable of an axiom, independent of the choice of endpoint. -/
def Deriv.varOf : {Γ : Seq} → (p : Deriv Γ) → p.Wire → ℕ
  | _, .ax a => fun _ => a
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => p.varOf
  | _, .and p q | _, .mix p q => Sum.elim p.varOf q.varOf

private def branchPath {α β : Type} (f : α → Path) (g : β → Path) : α ⊕ β → Path
  | .inl x => false :: f x
  | .inr y => true :: g y

private lemma branchPath_inj {α β : Type} {f : α → Path} {g : β → Path}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (branchPath f g) := by
  rintro (x | x) (y | y) h <;> simp [branchPath] at h ⊢
  exacts [hf h, hg h]

def fmPath : (a : Formula) → (toFm a).toGraph.V → Path
  | .lit _ _ => fun _ => []
  | .conj a b | .disj a b => branchPath (fmPath a) (fmPath b)

/-- Root slot i is encoded by i right steps and one left step. -/
def seqPath : (Γ : Seq) → (seqGraph Γ).V → Path
  | [] => Empty.elim
  | a :: as => branchPath (fmPath a) (seqPath as)

lemma fmPath_injective (a : Formula) : Function.Injective (fmPath a) := by
  induction a with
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

private lemma flatten_closed (n : Net ι Γ) : (flatten (E n)).Closed := by
  induction Γ with
  | nil => exact Graph.closed_empty
  | cons a _ ih => exact (extract_closed a n.1).fork (ih n.2) false

private lemma flatten_inj {m n : Net ι Γ} (nd : (flatten (E m)).support.Nodup)
    (h : flatten (E m) = flatten (E n)) : E m = E n := by
  induction Γ with
  | nil => rfl
  | cons a _ ih =>
    obtain ⟨hl, hr⟩ := Graph.fork_injective (b := false) (extract_closed a m.1)
      (flatten_closed m.2) (extract_closed a n.1) (flatten_closed n.2) nd h
    rw [flatten, Graph.support_fork, Multiset.nodup_add] at nd
    exact Prod.ext hl (ih nd.2.1 hr)

/-! ## Invariants for fragments of the translation -/

namespace Graph

/-- The first differing bit is left in the first path and right in the second. -/
def Before : Path → Path → Prop
  | false :: _, true :: _ => True
  | false :: s, false :: t | true :: s, true :: t => Before s t
  | _, _ => False

lemma Before.asymm {s t : Path} (h : Before s t) : ¬ Before t s := by
  induction s generalizing t with
  | nil => cases h
  | cons b s ih =>
    cases t with
    | nil => cases b <;> cases h
    | cons c t => cases b <;> cases c <;> simp only [Before] at * <;> tauto

def Linked (g : Graph ι) (u v : Token ι) := (u, v) ∈ g.edges ∨ (v, u) ∈ g.edges

def litLabel (name : ι → ℕ) (u : Token ι) : Atom ℕ :=
  if u.2 then .neg (name u.1) else .pos (name u.1)

variable {g k : Graph ι} {X Y : LGraph ℕ} {f : X.V → Path} {j : Y.V → Path}
  {name : ι → ℕ}

/-- Local information before choosing a total vertex map. The lifting property is
stated only for records present in this fragment, so it also covers a missing disjunct. -/
structure Realises (g : Graph ι) (name : ι → ℕ) (X : LGraph ℕ) (f : X.V → Path) : Prop where
  typed : ∀ ⦃u s⦄, (u, s) ∈ g.vertices → ∃ a, f a = s ∧ X.label a = litLabel name u
  simple : g.edges.Nodup
  edge : ∀ ⦃u v⦄, (u, v) ∈ g.edges → ∃ a b,
    (u, f a) ∈ g.vertices ∧ (v, f b) ∈ g.vertices ∧ Before (f a) (f b) ∧ X.G.Adj a b
  lift : ∀ ⦃u a⦄, (u, f a) ∈ g.vertices → ∀ b, X.G.Adj a b →
    ∃ v c, (v, f c) ∈ g.vertices ∧ g.Linked u v ∧ ¬ X.G.Adj c b

lemma Realises.closed (h : g.Realises name X f) : g.Closed := by
  intro x y e
  obtain ⟨a, b, ha, hb, _⟩ := h.edge e
  exact ⟨mem_support.mpr ⟨_, ha⟩, mem_support.mpr ⟨_, hb⟩⟩

lemma realises_empty : (empty : Graph ι).Realises name X f := by
  constructor <;> simp [empty]

private lemma simple_add (hg : g.Realises name X f) (hk : k.Realises name Y j)
    (d : Disjoint g.support k.support) : (g.edges + k.edges).Nodup := by
  refine Multiset.nodup_add.mpr ⟨hg.simple, hk.simple, Multiset.disjoint_left.mpr ?_⟩
  rintro ⟨u, v⟩ e e'
  exact Multiset.disjoint_left.mp d (hg.closed e).1 (hk.closed e').1

lemma Realises.merge (hg : g.Realises name X f) (hk : k.Realises name X f)
    (d : Disjoint g.support k.support) : (g.merge k).Realises name X f := by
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
private lemma avoid (hg : g.Realises name X f) (hne : ∃ x, x ∈ g.support) (b : X.V) :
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

private lemma simple_fork (hg : g.Realises name X f) (hk : k.Realises name Y j)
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

private lemma realise_fork (b : Bool) (hg : g.Realises name X f) (hk : k.Realises name Y j)
    (nd : (fork b g k).support.Nodup)
    (active : b = true → (∃ u, u ∈ g.support) ∧ (∃ v, v ∈ k.support)) :
    (fork b g k).Realises name (branch b X Y) (branchPath f j) := by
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

end Graph

/-! ## Tracking the labels through a derivation -/

open Graph

private def RootOK (name : ι → ℕ) (a : Formula) (g : Graph ι) : Prop :=
  (∃ u, u ∈ g.support) ∧ (g.support.Nodup → g.Realises name (toFm a).toGraph (fmPath a))

private def RootsOK (name : ι → ℕ) : {Γ : Seq} → CP ι Γ → Prop
  | [], _ => True
  | a :: _, g => RootOK name a g.1 ∧ RootsOK name g.2

variable {name : ι → ℕ} {g k : Graph ι}

private lemma point_ok (x : ι) (s : Bool) :
    RootOK name (.lit (name x) s) (point x s) := by
  refine ⟨⟨(x, s), by simp [support, point]⟩, fun _ => ?_⟩
  constructor
  · intro u t h
    have he : (u, t) = ((x, s), []) := Multiset.mem_singleton.mp h
    cases he
    cases s <;> exact ⟨(), rfl, rfl⟩
  · exact Multiset.nodup_zero
  · intro u v e
    exact (Multiset.notMem_zero _ e).elim
  · intro u a _ b e
    cases s <;> exact (e.ne (Subsingleton.elim (α := Unit) a b)).elim

private lemma RootOK.orLeft (hg : RootOK name A g) :
    RootOK name (.disj A B) (fork false g empty) := by
  refine ⟨?_, fun nd => ?_⟩
  · simpa only [support_fork, support_empty, add_zero] using hg.1
  · exact realise_fork false (hg.2 (by simpa using nd))
      (realises_empty (X := (toFm B).toGraph) (f := fmPath B)) nd (by simp)

private lemma RootOK.orRight (hk : RootOK name B k) :
    RootOK name (.disj A B) (fork false empty k) := by
  refine ⟨?_, fun nd => ?_⟩
  · simpa only [support_fork, support_empty, zero_add] using hk.1
  · exact realise_fork false (realises_empty (X := (toFm A).toGraph) (f := fmPath A))
      (hk.2 (by simpa using nd)) nd (by simp)

private lemma RootOK.both (hg : RootOK name A g) (hk : RootOK name B k) (b : Bool) :
    RootOK name (if b then .conj A B else .disj A B) (fork b g k) := by
  refine ⟨?_, fun nd => ?_⟩
  · obtain ⟨u, hu⟩ := hg.1
    exact ⟨u, by rw [support_fork]; exact Multiset.mem_add.mpr (.inl hu)⟩
  · have d := Multiset.nodup_add.mp ((support_fork b g k) ▸ nd :
      (g.support + k.support).Nodup)
    have r := realise_fork b (hg.2 d.1) (hk.2 d.2.1) nd (fun _ => ⟨hg.1, hk.1⟩)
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
  | ax a =>
    change Unit → ι at f
    have e : name (f ()) = a := h ()
    subst a
    exact ⟨point_ok _ _, point_ok _ _, trivial⟩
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
    (flatten s).Realises name (seqGraph Γ) (seqPath Γ) := by
  induction Γ with
  | nil => exact realises_empty
  | cons a as ih =>
    have d := nd
    rw [flatten, support_fork, Multiset.nodup_add] at d
    exact realise_fork false (hs.1.2 d.1) (ih hs.2 d.2.1) nd (by simp)

lemma flatten_I_nodup (p : Deriv Γ) : (flatten (I p)).support.Nodup := by
  rw [flatten_support, I_eq_E_EN]
  exact EN_nodup p

theorem I_realises (p : Deriv Γ) :
    (flatten (I p)).Realises p.varOf (seqGraph Γ) (seqPath Γ) :=
  realise_flat (direct_ok p id (fun _ => rfl)) (flatten_I_nodup p)

theorem I_edges_nodup (p : Deriv Γ) : (flatten (I p)).edges.Nodup :=
  (I_realises p).simple

theorem I_record_unique (p : Deriv Γ) {u : Token p.Wire} {s t : Path}
    (hs : (u, s) ∈ (flatten (I p)).vertices) (ht : (u, t) ∈ (flatten (I p)).vertices) : s = t := by
  have nd := flatten_I_nodup p
  have nv := Multiset.Nodup.of_map Prod.fst nd
  exact congrArg Prod.snd ((Multiset.nodup_map_iff_inj_on nv).mp nd _ hs _ ht rfl)

theorem I_has_leaf (p : Deriv Γ) (u : Token p.Wire) :
    ∃! a, (u, seqPath Γ a) ∈ (flatten (I p)).vertices := by
  have hu : u ∈ (flatten (I p)).support := by
    rw [flatten_support, ← Multiset.count_pos, I_count_token p u.1 u.2]
    exact Nat.zero_lt_one
  obtain ⟨s, hs⟩ := mem_support.mp hu
  obtain ⟨a, rfl, _⟩ := (I_realises p).typed hs
  exact ⟨a, hs, fun _ h => seqPath_injective Γ (I_record_unique p h hs)⟩

/-- The actual vertex in the disjoint union specified by the unique record of u. -/
noncomputable def leaf (p : Deriv Γ) (u : Token p.Wire) : (seqGraph Γ).V :=
  Classical.choose (I_has_leaf p u)

lemma leaf_record (p : Deriv Γ) (u : Token p.Wire) :
    (u, seqPath Γ (leaf p u)) ∈ (flatten (I p)).vertices :=
  (Classical.choose_spec (I_has_leaf p u)).1

lemma record_iff (p : Deriv Γ) (u : Token p.Wire) (s : Path) :
    (u, s) ∈ (flatten (I p)).vertices ↔ s = seqPath Γ (leaf p u) :=
  ⟨fun h => I_record_unique p h (leaf_record p u), fun h => h.symm ▸ leaf_record p u⟩

lemma leaf_label (p : Deriv Γ) (u : Token p.Wire) :
    (seqGraph Γ).label (leaf p u) = litLabel p.varOf u := by
  obtain ⟨a, e, h⟩ := (I_realises p).typed (leaf_record p u)
  rwa [seqPath_injective Γ e] at h

lemma edge_leaves (p : Deriv Γ) {u v : Token p.Wire} (e : (u, v) ∈ (flatten (I p)).edges) :
    Before (seqPath Γ (leaf p u)) (seqPath Γ (leaf p v)) ∧
    (seqGraph Γ).G.Adj (leaf p u) (leaf p v) := by
  obtain ⟨a, b, ha, hb, h⟩ := (I_realises p).edge e
  rwa [seqPath_injective Γ ((record_iff p u _).mp ha),
    seqPath_injective Γ ((record_iff p v _).mp hb)] at h

theorem I_edge_asymm (p : Deriv Γ) {u v : Token p.Wire}
    (e : (u, v) ∈ (flatten (I p)).edges) : (v, u) ∉ (flatten (I p)).edges :=
  fun e' => (edge_leaves p e).1.asymm (edge_leaves p e').1

/-- The simple graph forgets both the orientation and the multiplicities. -/
def proofGraph (p : Deriv Γ) : SimpleGraph (Token p.Wire) where
  Adj := (flatten (I p)).Linked
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => I_edge_asymm p e e) (fun e => I_edge_asymm p e e)⟩

def wireColour (ι : Type) : Setoid (Token ι) where
  r u v := u.1 = v.1
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

noncomputable def toData (p : Deriv Γ) : CPData (seqGraph Γ).G (seqGraph Γ).label where
  W := Token p.Wire
  C := proofGraph p
  colouring := wireColour p.Wire
  h := leaf p

/-- Recover the orientation from the two images in the proposition. -/
theorem I_edge_iff (p : Deriv Γ) (u v : Token p.Wire) :
    (u, v) ∈ (flatten (I p)).edges ↔ (proofGraph p).Adj u v ∧
      Before (seqPath Γ (leaf p u)) (seqPath Γ (leaf p v)) := by
  refine ⟨fun h => ⟨Or.inl h, (edge_leaves p h).1⟩, ?_⟩
  rintro ⟨h | h, lt⟩
  · exact h
  · exact (lt.asymm (edge_leaves p h).1).elim

/-! ## From arbitrary vertex bijections to wire renamings -/

private def isNeg : Atom ℕ → Bool
  | .neg _ => true
  | _ => false

lemma leaf_sign (p : Deriv Γ) (u : Token p.Wire) :
    isNeg ((seqGraph Γ).label (leaf p u)) = u.2 := by
  rw [leaf_label]
  rcases u with ⟨x, _ | _⟩ <;> rfl

/-- Fibres of the colouring give a bijection on wires. The equation over the
proposition fixes which end of each wire is which. -/
theorem wire_of_iso (p q : Deriv Γ) (φ : Token p.Wire ≃ Token q.Wire)
    (col : ∀ u v, u.1 = v.1 ↔ (φ u).1 = (φ v).1)
    (over : ∀ u, leaf q (φ u) = leaf p u) :
    ∃ e : p.Wire ≃ q.Wire, ∀ u, φ u = Prod.map e id u := by
  let f (x : p.Wire) := (φ (x, false)).1
  have repr (u : Token p.Wire) : φ u = (f u.1, u.2) := by
    refine Prod.ext ((col u (u.1, false)).mp rfl) ?_
    exact (leaf_sign q (φ u)).symm.trans
      ((congrArg (isNeg ∘ (seqGraph Γ).label) (over u)).trans (leaf_sign p u))
  have inj : Function.Injective f := fun x y e => (col (x, false) (y, false)).mpr e
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨u, h⟩ := φ.surjective (y, false)
    rw [repr] at h
    exact ⟨u.1, congrArg Prod.fst h⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, repr⟩

private lemma map_mem {α β : Type} {f : α → β} (hf : Function.Injective f)
    (s : Multiset α) (a : α) : f a ∈ s.map f ↔ a ∈ s := by
  rw [Multiset.mem_map]
  exact ⟨fun ⟨_, h, e⟩ => hf e ▸ h, fun h => ⟨a, h, rfl⟩⟩

private lemma map_ext {α β : Type} (e : α ≃ β) {s : Multiset α} {t : Multiset β}
    (ns : s.Nodup) (nt : t.Nodup) (h : ∀ a, a ∈ s ↔ e a ∈ t) :
    s.map e = t := by
  apply (Multiset.Nodup.ext (ns.map e.injective) nt).mpr
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (map_mem e.injective s x).trans (h x)

/-- The record and edge predicates determine the multisets because each has no repeats. -/
private lemma rename_iff (p q : Deriv Γ) (e : p.Wire ≃ q.Wire) :
    (flatten (I p)).rename e = flatten (I q) ↔
      (∀ u, leaf q (Prod.map e id u) = leaf p u) ∧
      (∀ u v, (proofGraph p).Adj u v ↔
        (proofGraph q).Adj (Prod.map e id u) (Prod.map e id v)) := by
  let φ := Equiv.prodCongr e (Equiv.refl Bool)
  constructor
  · intro h
    have edge (u v : Token p.Wire) :
        (u, v) ∈ (flatten (I p)).edges ↔ (φ u, φ v) ∈ (flatten (I q)).edges := by
      rw [← h]
      exact (map_mem (φ.injective.prodMap φ.injective) _ (u, v)).symm
    constructor
    · intro u
      apply seqPath_injective Γ
      symm
      apply (record_iff q _ _).mp
      rw [← h]
      exact (map_mem (φ.injective.prodMap (Function.injective_id (α := Path)))
        _ (u, seqPath Γ (leaf p u))).mpr (leaf_record p u)
    · exact fun u v => or_congr (edge u v) (edge v u)
  · rintro ⟨over, adj⟩
    refine congrArg₂ Graph.mk ?_ ?_
    · refine map_ext (Equiv.prodCongr φ (Equiv.refl Path))
        (Multiset.Nodup.of_map Prod.fst (flatten_I_nodup p))
        (Multiset.Nodup.of_map Prod.fst (flatten_I_nodup q)) ?_
      rintro ⟨u, s⟩
      change (u, s) ∈ (flatten (I p)).vertices ↔
        (Prod.map e id u, s) ∈ (flatten (I q)).vertices
      rw [record_iff, record_iff, over]
    · refine map_ext (Equiv.prodCongr φ φ) (I_edges_nodup p) (I_edges_nodup q) ?_
      rintro ⟨u, v⟩
      change (u, v) ∈ (flatten (I p)).edges ↔
        (Prod.map e id u, Prod.map e id v) ∈ (flatten (I q)).edges
      rw [I_edge_iff, I_edge_iff, over, over, adj]

/-- Isomorphism of the Annals data is exactly the equivalence used in G3. -/
theorem cpDataIso_iff_cpIso (p q : Deriv Γ) :
    (toData p).Iso (toData q) ↔ CPIso (I p) (I q) := by
  constructor
  · rintro ⟨φ, adj, col, over⟩
    obtain ⟨e, he⟩ := wire_of_iso p q φ col over
    have h := (rename_iff p q e).mpr ⟨fun u => by rw [← he]; exact over u,
      fun u v => by rw [← he, ← he]; exact adj u v⟩
    rw [← flatten_rename, I_eq_E_EN p, E_rename, I_eq_E_EN q] at h
    refine ⟨e, ?_⟩
    rw [I_eq_E_EN p, E_rename, I_eq_E_EN q]
    exact (flatten_inj (by rw [flatten_support]; exact EN_nodup q) h.symm).symm
  · rintro ⟨e, he⟩
    have h := congrArg flatten he
    rw [flatten_rename] at h
    obtain ⟨over, adj⟩ := (rename_iff p q e).mp h
    exact ⟨Equiv.prodCongr e (Equiv.refl Bool), adj, fun _ _ => e.injective.eq_iff.symm, over⟩

/-- G3 with the graph, colouring and vertex map of Definition 4.1. -/
theorem cpDataIso_iff_netIso (p q : Deriv Γ) :
    (toData p).Iso (toData q) ↔ NetIso (EN p) (EN q) :=
  (cpDataIso_iff_cpIso p q).trans (cpIso_iff_netIso p q)

namespace Examples

theorem remark4_data : NetIso (EN yzFirst) (EN xzFirst) ∧
    (toData yzFirst).Iso (toData xzFirst) :=
  ⟨remark4.1, (cpDataIso_iff_cpIso _ _).mpr remark4.2⟩

theorem section511_data :
    SameNNet (I contractLeft) (I contractRight) ∧
    ¬ NetIso (EN contractLeft) (EN contractRight) ∧
    ¬ (toData contractLeft).Iso (toData contractRight) :=
  ⟨section511.1, section511.2.1, fun h => section511.2.2 ((cpDataIso_iff_cpIso _ _).mp h)⟩

end Examples

/-! ## Verifying Definition 4.1 for the same data -/

theorem proofGraph_skew (p : Deriv Γ) :
    IsSkewFibration (proofGraph p) (seqGraph Γ).G (leaf p) := by
  constructor
  · rintro u v (e | e)
    · exact (edge_leaves p e).2
    · exact (edge_leaves p e).2.symm
  · intro u b e
    obtain ⟨v, c, hc, hv, h⟩ := (I_realises p).lift (leaf_record p u) b e
    have eq := seqPath_injective Γ ((record_iff p v _).mp hc)
    exact ⟨v, hv, eq ▸ h⟩

lemma wire_class (u : Token ι) :
    colourClass (wireColour ι) u = {(u.1, false), (u.1, true)} := by
  ext ⟨x, s⟩
  change u.1 = x ↔ _
  cases s <;> simp [eq_comm]

theorem proofGraph_axiomatic (p : Deriv Γ) (u : Token p.Wire) :
    IsAxiomatic (seqGraph Γ).label (leaf p) (colourClass (wireColour p.Wire) u) := by
  refine Or.inr ⟨(u.1, false), (u.1, true), by simp, wire_class u, ?_⟩
  rw [leaf_label, leaf_label]
  exact ⟨p.varOf u.1, Or.inl ⟨rfl, rfl⟩⟩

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

private lemma direct_rename (e : ι → κ) (p : Deriv Γ) (f : p.Wire → ι) :
    Forest.map (fun _ => Graph.rename e) (direct p f) = direct p (e ∘ f) := by
  induction p with
  | ax => rfl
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
    IsPortion (proofGraph p) {x | x ∈ (I p).1.support} := by
  have d := flatten_I_nodup p
  rw [flatten, support_fork, Multiset.nodup_add] at d
  have h : (I p).1.Closed := by
    rw [I_eq_E_EN]
    exact extract_closed A (EN p).1
  have k : (flatten (I p).2).Closed := by
    rw [I_eq_E_EN]
    exact flatten_closed (EN p).2
  intro x y hx e
  change x ∈ (I p).1.support at hx
  change (x, y) ∈ arcs (I p) ∨ (y, x) ∈ arcs (I p) at e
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

private lemma nice_binary (p : Deriv Γ) (q : Deriv Δ)
    {s : Multiset (Token p.Wire)} {t : Multiset (Token q.Wire)}
    (hs : IsPortion (proofGraph p) {x | x ∈ s}) (ht : IsPortion (proofGraph q) {x | x ∈ t})
    (hp : NiceGraph (proofGraph p) (wireColour p.Wire))
    (hq : NiceGraph (proofGraph q) (wireColour q.Wire))
    (C : SimpleGraph (Token (p.Wire ⊕ q.Wire)))
    (hc : ∀ u v, C.Adj u v ↔ (u, v) ∈ fusedEdges p q s t ∨ (v, u) ∈ fusedEdges p q s t) :
    NiceGraph C (wireColour (p.Wire ⊕ q.Wire)) := by
  have h := fusion_nice_cograph hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2 hs ht
  refine nice_reindex (Equiv.sumProdDistrib p.Wire q.Wire Bool).symm ?_ ?_ h
  · have el (u) : (Equiv.sumProdDistrib p.Wire q.Wire Bool).symm (.inl u) = tagL u := rfl
    have er (v) : (Equiv.sumProdDistrib p.Wire q.Wire Bool).symm (.inr v) = tagR v := rfl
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
    rintro (⟨x, i⟩ | ⟨x, i⟩) (⟨y, j⟩ | ⟨y, j⟩) <;>
      simp only [hc, el, er, fusedEdges, Multiset.mem_add, ll, rr] <;>
      simp [Multiset.mem_map, tagL, tagR, Prod.map, proofGraph, Linked, arcs]
  · rintro (⟨x, i⟩ | ⟨x, i⟩) (⟨y, j⟩ | ⟨y, j⟩)
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact iff_of_false id (by intro h; cases h)
    · exact iff_of_false id (by intro h; cases h)
    · exact ⟨congrArg Sum.inr, Sum.inr.inj⟩

private lemma nice_unary (p : Deriv Γ) (hp : NiceGraph (proofGraph p) (wireColour p.Wire))
    (C : SimpleGraph (Token p.Wire)) (s : CP p.Wire Δ) (he : arcs s = arcs (I p))
    (hc : ∀ u v, C.Adj u v ↔ (flatten s).Linked u v) :
    NiceGraph C (wireColour p.Wire) := by
  have eq : C = proofGraph p := by
    ext x y
    rw [hc]
    change ((x, y) ∈ arcs s ∨ (y, x) ∈ arcs s) ↔ ((x, y) ∈ arcs (I p) ∨ (y, x) ∈ arcs (I p))
    rw [he]
  exact eq.symm ▸ hp

/-- Niceness uses the fusion lemma of the Annals formalisation. The unary rules
change the target of the map but do not change the coloured source graph. -/
theorem proofGraph_nice (p : Deriv Γ) :
    IsCograph (proofGraph p) ∧ IsColouring (proofGraph p) (wireColour p.Wire) ∧
      IsNice (proofGraph p) (wireColour p.Wire) := by
  induction p with
  | ax a =>
    have h : proofGraph (.ax a) = ⊥ := by
      ext x y
      simp [proofGraph, Linked, I, direct, flatten, fork, empty, point]
    rw [h]
    refine ⟨isCograph_iff.mpr ⟨⟨((), false)⟩, p4Free_bot⟩, fun _ _ _ e =>
      (SimpleGraph.bot_adj _ _).mp e, isNice_bot ?_⟩
    intro x
    rw [wire_class, Set.ncard_pair (by simp)]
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
  W := Token p.Wire
  C := proofGraph p
  colouring := wireColour p.Wire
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

/-- Every valuation satisfies some formula of a derivable unit-free LK* sequent. -/
theorem sequent_valid (p : Deriv Γ) (f : ℕ → Bool) : ∃ a ∈ Γ, (toFm a).eval f = true := by
  by_contra h
  apply (graphTrue_iff_forall_not_falsified.mp (seqGraph_true p)) f
  apply (seqGraph_falsified Γ f).mpr
  intro a ha
  exact Bool.eq_false_iff.mpr (fun e => h ⟨a, ha, e⟩)

end PWS.LKStar
