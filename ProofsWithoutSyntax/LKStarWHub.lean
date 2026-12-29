import ProofsWithoutSyntax.LKStarW

/-!
# Closed sub-couplings

All leaves are vertices of the actual formula graph. Pruning keeps both ends
of a selected wire and exactly the induced edges. The target stays fixed.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Graph

variable {ι κ : Type}

def splitPath {α β : Type} (f : α → Path) (g : β → Path) : α ⊕ β → Path
  | .inl x => false :: f x
  | .inr y => true :: g y

variable {g k : Graph ι} {X Y : LGraph ℕ} {f : X.V → Path} {j : Y.V → Path}
  {name : ι → ℕ}
structure Shape (g : Graph ι) (name : ι → ℕ) (X : LGraph ℕ) (f : X.V → Path) : Prop where
  typed : ∀ ⦃u s⦄, (u, s) ∈ g.vertices → ∃ a, f a = s ∧ X.label a = litLabel name u
  simple : g.edges.Nodup
  edge : ∀ ⦃u v⦄, (u, v) ∈ g.edges → ∃ a b,
    (u, f a) ∈ g.vertices ∧ (v, f b) ∈ g.vertices ∧ Before (f a) (f b) ∧ X.G.Adj a b

lemma Shape.closed (h : g.Shape name X f) : g.Closed := by
  intro x y e
  obtain ⟨a, b, ha, hb, _⟩ := h.edge e
  exact ⟨mem_support.mpr ⟨_, ha⟩, mem_support.mpr ⟨_, hb⟩⟩

lemma shape_empty : (empty : Graph ι).Shape name X f := by
  constructor <;> simp [empty]

lemma simple_add (hg : g.Shape name X f) (hk : k.Shape name Y j)
    (d : Disjoint g.support k.support) : (g.edges + k.edges).Nodup := by
  refine Multiset.nodup_add.mpr ⟨hg.simple, hk.simple, Multiset.disjoint_left.mpr ?_⟩
  rintro ⟨u, v⟩ e e'
  exact Multiset.disjoint_left.mp d (hg.closed e).1 (hk.closed e').1

lemma Shape.merge (hg : g.Shape name X f) (hk : k.Shape name X f)
    (d : Disjoint g.support k.support) : (g.merge k).Shape name X f := by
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

def connect (b : Bool) (X Y : LGraph ℕ) : LGraph ℕ where
  V := X.V ⊕ Y.V
  G := if b then gJoin X.G Y.G else gUnion X.G Y.G
  label := Sum.elim X.label Y.label

lemma inl_adj {b : Bool} {x y : X.V} :
    (connect b X Y).G.Adj (.inl x) (.inl y) ↔ X.G.Adj x y := by
  cases b <;> exact Iff.rfl

lemma inr_adj {b : Bool} {x y : Y.V} :
    (connect b X Y).G.Adj (.inr x) (.inr y) ↔ Y.G.Adj x y := by
  cases b <;> exact Iff.rfl

lemma cross_adj {b : Bool} {x : X.V} {y : Y.V} :
    (connect b X Y).G.Adj (.inl x) (.inr y) ↔ b = true := by
  cases b <;> simp [connect]

lemma left_record {u : Token ι} {s : Path} {b : Bool} :
    (u, false :: s) ∈ (fork b g k).vertices ↔ (u, s) ∈ g.vertices := by
  simp [fork, Multiset.mem_map]

lemma right_record {u : Token ι} {s : Path} {b : Bool} :
    (u, true :: s) ∈ (fork b g k).vertices ↔ (u, s) ∈ k.vertices := by
  simp [fork, Multiset.mem_map]

lemma across {u v : Token ι} (hu : u ∈ g.support) (hv : v ∈ k.support) :
    (u, v) ∈ (fork true g k).edges :=
  Multiset.mem_add.mpr (.inr (Multiset.mem_product.mpr ⟨hu, hv⟩))

lemma simple_fork (hg : g.Shape name X f) (hk : k.Shape name Y j)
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

lemma shape_fork (b : Bool) (hg : g.Shape name X f) (hk : k.Shape name Y j)
    (nd : (fork b g k).support.Nodup) :
    (fork b g k).Shape name (connect b X Y) (splitPath f j) := by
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

/-- Skew lifting, independent of labels and colouring. -/
def Lifts (g : Graph ι) (X : LGraph ℕ) (f : X.V → Path) : Prop :=
  ∀ ⦃u a⦄, (u, f a) ∈ g.vertices → ∀ b, X.G.Adj a b →
    ∃ v c, (v, f c) ∈ g.vertices ∧ g.Linked u v ∧ ¬ X.G.Adj c b

def Active (g : Graph ι) : Prop := ∃ u, u ∈ g.support

lemma Shape.realises (h : g.Shape name X f) (l : g.Lifts X f) : g.Realises name X f :=
  ⟨h.typed,h.simple,h.edge,l⟩

lemma empty_lifts : (empty : Graph ι).Lifts X f := by simp [Lifts,empty]

def keep (K : Set ι) (g : Graph ι) : Graph ι where
  vertices := g.vertices.filter (fun r => r.1.1 ∈ K)
  edges := g.edges.filter (fun e => e.1.1 ∈ K ∧ e.2.1 ∈ K)

variable {K J : Set ι} {u v : Token ι} {s : Path}

@[simp] lemma keep_record : (u,s) ∈ (keep K g).vertices ↔ (u,s) ∈ g.vertices ∧ u.1 ∈ K :=
  Multiset.mem_filter

@[simp] lemma keep_edge : (u,v) ∈ (keep K g).edges ↔
    (u,v) ∈ g.edges ∧ u.1 ∈ K ∧ v.1 ∈ K := Multiset.mem_filter

@[simp] lemma keep_link : (keep K g).Linked u v ↔ g.Linked u v ∧ u.1 ∈ K ∧ v.1 ∈ K := by
  simp only [Linked,keep_edge]; tauto

lemma support_keep (K : Set ι) (g : Graph ι) :
    (keep K g).support = g.support.filter (fun u => u.1 ∈ K) := by
  simp only [support,keep,Multiset.filter_map,Function.comp_def]

@[simp] lemma keep_token : u ∈ (keep K g).support ↔ u ∈ g.support ∧ u.1 ∈ K := by
  rw [support_keep,Multiset.mem_filter]

lemma Shape.keep (h : g.Shape name X f) (K : Set ι) : (Graph.keep K g).Shape name X f := by
  refine ⟨fun _ _ e => h.typed (keep_record.mp e).1,
    h.simple.filter _,?_⟩
  intro u v e
  obtain ⟨he,hu,hv⟩ := keep_edge.mp e
  obtain ⟨a,b,ha,hb,o,l⟩ := h.edge he
  exact ⟨a,b,keep_record.mpr ⟨ha,hu⟩,keep_record.mpr ⟨hb,hv⟩,o,l⟩

lemma keep_product (K : Set ι) (a b : Multiset (Token ι)) :
    (a ×ˢ b).filter (fun e => e.1.1 ∈ K ∧ e.2.1 ∈ K) =
    (a.filter (fun e => e.1 ∈ K)) ×ˢ (b.filter (fun e => e.1 ∈ K)) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    rw [Multiset.cons_product, Multiset.filter_add, ih, Multiset.filter_map]
    by_cases hx : x.1 ∈ K <;> simp [hx,Multiset.cons_product]

@[simp] lemma keep_empty (K : Set ι) : keep K empty = empty := by simp [keep,empty]

@[simp] lemma keep_point (K : Set ι) (i : ι) (b : Bool) :
    keep K (point i b) = if i ∈ K then point i b else empty := by
  by_cases h : i ∈ K <;> simp [keep,point,empty,h]

@[simp] lemma keep_merge (K : Set ι) (g k : Graph ι) :
    keep K (merge g k) = merge (keep K g) (keep K k) := by
  simp [keep,merge]

@[simp] lemma keep_fork (K : Set ι) (b : Bool) (g k : Graph ι) :
    keep K (fork b g k) = fork b (keep K g) (keep K k) := by
  have e := keep_product K g.support k.support
  rw [← support_keep, ← support_keep] at e
  cases b <;> simp [keep,fork,Multiset.filter_map]
  exact e

@[simp] lemma active_fork (b : Bool) :
    (fork b g k).Active ↔ g.Active ∨ k.Active := by simp [Active,exists_or]
@[simp] lemma active_merge : (merge g k).Active ↔ g.Active ∨ k.Active := by
  simp [Active,exists_or]
@[simp] lemma inactive_empty : ¬ (empty : Graph ι).Active := by simp [Active]

lemma Shape.inactive (h : g.Shape name X f) (n : ¬ g.Active) : g = empty := by
  have v : g.vertices = 0 := by
    by_contra hv
    obtain ⟨⟨u,s⟩,hu⟩ := Multiset.exists_mem_of_ne_zero hv
    exact n ⟨u,mem_support.mpr ⟨s,hu⟩⟩
  have e : g.edges = 0 := by
    by_contra he
    obtain ⟨⟨u,w⟩,hu⟩ := Multiset.exists_mem_of_ne_zero he
    exact n ⟨u,(h.closed hu).1⟩
  exact (Graph.mk.injEq _ _ _ _).mpr ⟨v,e⟩

lemma Shape.linked (h : g.Shape name X f) (e : g.Linked u v) :
    u ∈ g.support ∧ v ∈ g.support :=
  e.elim (fun a => h.closed a) (fun a => (h.closed a).symm)

lemma linked_merge : (merge g k).Linked u v ↔ g.Linked u v ∨ k.Linked u v := by
  simp only [Linked,merge,Multiset.mem_add]; tauto

lemma linked_fork {b : Bool} : (fork b g k).Linked u v ↔ g.Linked u v ∨ k.Linked u v ∨
    b = true ∧ ((u ∈ g.support ∧ v ∈ k.support) ∨ (v ∈ g.support ∧ u ∈ k.support)) := by
  have me (u v : Token ι) : (u,v) ∈ Multiset.product g.support k.support ↔
      u ∈ g.support ∧ v ∈ k.support := Multiset.mem_product
  cases b <;> simp [Linked,fork,show g.vertices.map Prod.fst = g.support from rfl,
    show k.vertices.map Prod.fst = k.support from rfl,me] <;> tauto

/-- Contraction only identifies target leaves. Its two source graphs stay disjoint. -/
lemma lifts_merge (hg : g.Shape name X f) (hk : k.Shape name X f)
    (d : Disjoint g.support k.support) :
    (merge g k).Lifts X f ↔ g.Lifts X f ∧ k.Lifts X f := by
  have sep {w} (a : w ∈ g.support) (b : w ∈ k.support) := Multiset.disjoint_left.mp d a b
  constructor
  · intro h
    constructor
    · intro u a ha b e
      obtain ⟨v,c,hc,l,n⟩ := h (Multiset.mem_add.mpr (.inl ha)) b e
      have gl := (linked_merge.mp l).resolve_right fun l =>
        sep (mem_support.mpr ⟨_,ha⟩) (hk.linked l).1
      exact ⟨v,c,(Multiset.mem_add.mp hc).resolve_right (fun hc =>
        sep (hg.linked gl).2 (mem_support.mpr ⟨_,hc⟩)),gl,n⟩
    · intro u a ha b e
      obtain ⟨v,c,hc,l,n⟩ := h (Multiset.mem_add.mpr (.inr ha)) b e
      have kl := (linked_merge.mp l).resolve_left fun l =>
        sep (hg.linked l).1 (mem_support.mpr ⟨_,ha⟩)
      exact ⟨v,c,(Multiset.mem_add.mp hc).resolve_left (fun hc =>
        sep (mem_support.mpr ⟨_,hc⟩) (hk.linked kl).2),kl,n⟩
  · rintro ⟨l,r⟩
    exact ((hg.realises l).merge (hk.realises r) d).lift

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

lemma lifts_fork_up {b : Bool} (hg : g.Realises name X f) (hk : k.Realises name Y j)
    (active : b = true → (g.Active ↔ k.Active)) :
    (fork b g k).Lifts (connect b X Y) (splitPath f j) := by
  rintro u (a | a) ha (c | c) e
  · obtain ⟨v, w, hw, hv, h⟩ := hg.lift (left_record.mp ha) c (inl_adj.mp e)
    exact ⟨v, .inl w, left_record.mpr hw, by
      simp only [Linked, fork, Multiset.mem_add] at hv ⊢; tauto, fun z => h (inl_adj.mp z)⟩
  · obtain rfl := cross_adj.mp e
    obtain ⟨v, w, hw, h⟩ := avoid hk ((active rfl).mp ⟨u,mem_support.mpr ⟨_,left_record.mp ha⟩⟩) c
    exact ⟨v, .inr w, right_record.mpr hw, Or.inl (across
      (mem_support.mpr ⟨_, left_record.mp ha⟩) (mem_support.mpr ⟨_, hw⟩)), h⟩
  · obtain rfl := cross_adj.mp e.symm
    obtain ⟨v, w, hw, h⟩ := avoid hg ((active rfl).mpr ⟨u,mem_support.mpr ⟨_,right_record.mp ha⟩⟩) c
    exact ⟨v, .inl w, left_record.mpr hw, Or.inr (across
      (mem_support.mpr ⟨_, hw⟩) (mem_support.mpr ⟨_, right_record.mp ha⟩)), h⟩
  · obtain ⟨v, w, hw, hv, h⟩ := hk.lift (right_record.mp ha) c (inr_adj.mp e)
    exact ⟨v, .inr w, right_record.mpr hw, by
      simp only [Linked, fork, Multiset.mem_add] at hv ⊢; tauto, fun z => h (inr_adj.mp z)⟩

/-- A skew witness for an internal edge must stay on its own side. If a
conjunction has a selected end on either side, the opposite side must be live. -/
lemma lifts_fork {b : Bool} (hg : g.Shape name X f) (hk : k.Shape name Y j)
    (d : Disjoint g.support k.support) (nx : Nonempty X.V) (ny : Nonempty Y.V) :
    (fork b g k).Lifts (connect b X Y) (splitPath f j) ↔
    g.Lifts X f ∧ k.Lifts Y j ∧ (b = true → (g.Active ↔ k.Active)) := by
  have sep {w} (a : w ∈ g.support) (b : w ∈ k.support) := Multiset.disjoint_left.mp d a b
  have left {u v} (hu : u ∈ g.support) (l : (fork b g k).Linked u v) :
      g.Linked u v ∨ b = true ∧ v ∈ k.support := by
    rcases linked_fork.mp l with a | a | ⟨e,a | a⟩
    · exact .inl a
    · exact (sep hu (hk.linked a).1).elim
    · exact .inr ⟨e,a.2⟩
    · exact (sep hu a.2).elim
  have right {u v} (hu : u ∈ k.support) (l : (fork b g k).Linked u v) :
      k.Linked u v ∨ b = true ∧ v ∈ g.support := by
    rcases linked_fork.mp l with a | a | ⟨e,a | a⟩
    · exact (sep (hg.linked a).1 hu).elim
    · exact .inl a
    · exact (sep a.1 hu).elim
    · exact .inr ⟨e,a.1⟩
  refine ⟨fun h => ⟨?_,?_,?_⟩,fun ⟨a,c,e⟩ => lifts_fork_up (hg.realises a) (hk.realises c) e⟩
  · intro u a ha y hy
    obtain ⟨v,c,hc,l,n⟩ := h (a := .inl a) (left_record.mpr ha) (.inl y) (inl_adj.mpr hy)
    have hl := left (mem_support.mpr ⟨_,ha⟩) l
    cases c with
    | inl c =>
      have hv := left_record.mp hc
      exact ⟨v,c,hv,hl.resolve_right (fun e => sep (mem_support.mpr ⟨_,hv⟩) e.2),
        fun e => n (inl_adj.mpr e)⟩
    | inr c =>
      have hv := right_record.mp hc
      exact (hl.elim (fun e => sep (hg.linked e).2 (mem_support.mpr ⟨_,hv⟩))
        (fun e => n (cross_adj.mpr e.1).symm)).elim
  · intro u a ha y hy
    obtain ⟨v,c,hc,l,n⟩ := h (a := .inr a) (right_record.mpr ha) (.inr y) (inr_adj.mpr hy)
    have hl := right (mem_support.mpr ⟨_,ha⟩) l
    cases c with
    | inr c =>
      have hv := right_record.mp hc
      exact ⟨v,c,hv,hl.resolve_right (fun e => sep e.2 (mem_support.mpr ⟨_,hv⟩)),
        fun e => n (inr_adj.mpr e)⟩
    | inl c =>
      have hv := left_record.mp hc
      exact (hl.elim (fun e => sep (mem_support.mpr ⟨_,hv⟩) (hk.linked e).2)
        (fun e => n (cross_adj.mpr e.1))).elim
  · intro hb
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨s,hs⟩ := mem_support.mp hu
      obtain ⟨a,rfl,_⟩ := hg.typed hs
      obtain ⟨v,c,hc,_,n⟩ := h (a := .inl a) (left_record.mpr hs) (.inr ny.some) (cross_adj.mpr hb)
      cases c with
      | inl c => exact (n (cross_adj.mpr hb)).elim
      | inr c => exact ⟨v,mem_support.mpr ⟨_,right_record.mp hc⟩⟩
    · rintro ⟨u,hu⟩
      obtain ⟨s,hs⟩ := mem_support.mp hu
      obtain ⟨a,rfl,_⟩ := hk.typed hs
      obtain ⟨v,c,hc,_,n⟩ := h (a := .inr a) (right_record.mpr hs) (.inl nx.some) (cross_adj.mpr hb).symm
      cases c with
      | inr c => exact (n (cross_adj.mpr hb).symm).elim
      | inl c => exact ⟨v,mem_support.mpr ⟨_,left_record.mp hc⟩⟩

lemma keep_keep (J K : Set ι) (g : Graph ι) : keep J (keep K g) = keep (K ∩ J) g := by
  simp only [keep, Multiset.filter_filter, Set.mem_inter_iff]
  congr 2 <;> funext e <;> apply propext <;> tauto

lemma keep_congr (h : ∀ u ∈ g.support, u.1 ∈ K ↔ u.1 ∈ J)
    (hc : g.Closed) : keep K g = keep J g := by
  unfold keep
  congr 1
  · apply Multiset.filter_congr
    rintro ⟨u,s⟩ hu
    exact h u (mem_support.mpr ⟨s,hu⟩)
  · apply Multiset.filter_congr
    rintro ⟨u,v⟩ he
    exact and_congr (h u (hc he).1) (h v (hc he).2)

lemma keep_all (g : Graph ι) : keep Set.univ g = g := by simp [keep]

lemma keep_subset (h : K ⊆ J) (a : (keep K g).Active) : (keep J g).Active := by
  obtain ⟨u,hu⟩ := a
  exact ⟨u,keep_token.mpr ((keep_token.mp hu).imp_right (fun hu => h hu))⟩

lemma dkeep (d : Disjoint g.support k.support) (K : Set ι) :
    Disjoint (keep K g).support (keep K k).support :=
  Multiset.disjoint_left.mpr fun a b =>
    Multiset.disjoint_left.mp d (keep_token.mp a).1 (keep_token.mp b).1

end PWS.LKStar.Graph

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ : ASeq} {N : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}

/-- A token in a root carries its address as well as a path in this formula graph. -/
abbrev FG (A : Formula) := (toFm A).toGraph

theorem leaf_nonempty (A : Formula) : Nonempty (FG A).V := by
  induction A with
  | lit _ b => cases b <;> exact ⟨()⟩
  | conj _ _ ih _ | disj _ _ ih _ => exact ⟨.inl ih.some⟩

abbrev Skew (A : Formula) (g : Graph ι) := g.Lifts (FG A) (fmPath A)
abbrev Typed (name : ι → ℕ) (A : Formula) (g : Graph ι) := g.Shape name (FG A) (fmPath A)

def Slot (Γ : ASeq) (N : Drawing ι) (z : Addr) (A : Formula) (g : Graph ι) : Prop :=
  Γ z = some A ∧ N z = some g

def Each (Γ : ASeq) (N : Drawing ι) (P : Addr → Formula → Graph ι → Prop) : Prop :=
  ∀ ⦃z A g⦄, Slot Γ N z A g → P z A g

/-- At a forced root no token may remain. All targets, even at a weak root,
retain their original leaves. -/
def Allowed (Γ : ASeq) (N : Drawing ι) (S : Set Addr) (K : Set ι) : Prop :=
  Each Γ N fun z A g => Skew A (keep K g) ∧ ((keep K g).Active → z ∉ S)

/-- The union is taken on wire sets, with the induced edges on both ends. -/
def Hub (Γ : ASeq) (N : Drawing ι) (S : Set Addr) : Set ι :=
  {i | ∃ K, Allowed Γ N S K ∧ i ∈ K}

theorem allowed_union {U : Set (Set ι)} (h : ∀ K ∈ U, Allowed Γ N S K) :
    Allowed Γ N S (⋃₀ U) := by
  intro z A g hz
  constructor
  · intro u a hu b e
    obtain ⟨hu,K,hK,i⟩ := keep_record.mp hu
    obtain ⟨v,c,hc,l,n⟩ := (h K hK hz).1 (keep_record.mpr ⟨hu,i⟩) b e
    obtain ⟨hv,j⟩ := keep_record.mp hc
    exact ⟨v,c,keep_record.mpr ⟨hv,K,hK,j⟩,keep_link.mpr
      ⟨(keep_link.mp l).1,⟨K,hK,i⟩,⟨K,hK,j⟩⟩,n⟩
  · rintro ⟨u,hu⟩
    obtain ⟨hu,K,hK,i⟩ := keep_token.mp hu
    exact (h K hK hz).2 ⟨u,keep_token.mpr ⟨hu,i⟩⟩

theorem hub_allowed (Γ : ASeq) (N : Drawing ι) (S : Set Addr) :
    Allowed Γ N S (Hub Γ N S) :=
  allowed_union (U := {K | Allowed Γ N S K}) (fun _ h => h)

theorem Allowed.subset_hub (h : Allowed Γ N S K) : K ⊆ Hub Γ N S :=
  fun _ hi => ⟨K,h,hi⟩

theorem hub_greatest (Γ : ASeq) (N : Drawing ι) (S : Set Addr) :
    IsGreatest {K | Allowed Γ N S K} (Hub Γ N S) :=
  ⟨hub_allowed Γ N S,fun _ h => Allowed.subset_hub h⟩

/-- Restrict to a set of wires, retaining the ambient names for comparison. -/
def cut (N : Drawing ι) (K : Set ι) : Drawing ι := fun z => (N z).map (keep K)

def CP (t : WPT) := cut (Ilax t) (Hub t.concl (Ilax t) ∅)

lemma slot_of (h : t.WF) (f : t.Wire → ι) (n : t.concl x ≠ none) :
    ∃ A g, Slot t.concl (lax t f) x A g := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp n
  obtain ⟨g,e⟩ := Option.ne_none_iff_exists'.mp
    (show lax t f x ≠ none from fun e => n ((lax_none h).mp e))
  exact ⟨A,g,a,e⟩

lemma Slot.live {g : Graph ι} (e : Slot Γ N x A g) : Γ x ≠ none := by rw [e.1]; simp

lemma Slot.unique {g k : Graph ι} (e : Slot Γ N x A g) (d : Slot Γ N x B k) :
    A = B ∧ g = k := ⟨Option.some.inj (e.1.symm.trans d.1),Option.some.inj (e.2.symm.trans d.2)⟩

lemma Slot.nodup {g : Graph ι} (e : Slot t.concl (lax t f) x A g)
    (hw : t.WF) (hf : Function.Injective f) : g.support.Nodup := by
  rw [← endsAt_of_some e.2]; exact (distinct_lax hw hf).nodup _

end PWS.LKStar.Weak
