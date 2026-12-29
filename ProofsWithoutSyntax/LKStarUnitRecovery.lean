module

public import ProofsWithoutSyntax.LKStarUnitSyntax

/-! Recovery for raw unit forests. Cross edges recover individual tensor summands, including repeated copies of 1 ∧ 1. -/

@[expose] public section

namespace PWS.LKStar.Units

open PWS.LKStar.Units.Formula

variable {ι α : Type} {A B : Formula} {Γ : Seq}

lemma extract_closed (A : Formula) (t : Tree ι A) : (extract A t).Closed := by
  induction A with
  | top => simp [extract, Graph.Closed, Graph.point]
  | bot => cases t
  | lit => exact Graph.Closed.collect (fun _ => by simp [Graph.Closed, Graph.point])
  | conj A B ih ik => exact Graph.Closed.collect (fun w => (ih w.1).fork (ik w.2) true)
  | disj A B ih ik =>
    cases t with
    | left x => exact (ih x).fork Graph.closed_empty false
    | right y => exact Graph.closed_empty.fork (ik y) false
    | both x y => exact (ih x).fork (ik y) false

/-- The singleton supplies the base case at top. Even a default weakening has an active child. -/
theorem extract_nonempty (A : Formula) (t : Tree ι A) :
    ∃ x, x ∈ (extract A t).support := by
  induction A with
  | top => exact ⟨(t, false), by simp [extract, Graph.support, Graph.point]⟩
  | bot => cases t
  | lit a s =>
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero t.nonempty
    exact ⟨(x, s), Graph.mem_support_collect.mpr ⟨x, hx, by simp [Graph.support, Graph.point]⟩⟩
  | conj A B ih _ =>
    obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero t.nonempty
    obtain ⟨x, hx⟩ := ih w.1
    refine ⟨x, Graph.mem_support_collect.mpr ⟨w, hw, ?_⟩⟩
    rw [Graph.support_fork, Multiset.mem_add]
    exact .inl hx
  | disj A B ih ik =>
    cases t with
    | left x => simpa only [extract, Graph.support_fork, Graph.support_empty, add_zero] using ih x
    | right y => simpa only [extract, Graph.support_fork, Graph.support_empty, zero_add] using ik y
    | both x y =>
      obtain ⟨a, ha⟩ := ih x
      exact ⟨a, by rw [extract, Graph.support_fork, Multiset.mem_add]; exact .inl ha⟩

section
open Graph
variable {g h r : Graph ι} {x y : Token ι}

private lemma cross_join (r : Graph ι) (hx : x ∈ g.support) (hy : y ∈ h.support) :
    ((fork true g h).merge r).CrossEdge x y := by
  obtain ⟨p, hp⟩ := mem_support.mp hx
  obtain ⟨q, hq⟩ := mem_support.mp hy
  refine ⟨Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr ?_))), ⟨p, ?_⟩, ⟨q, ?_⟩⟩
  · change (x, y) ∈ g.support ×ˢ h.support
    exact Multiset.mem_product.mpr ⟨hx, hy⟩
  · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inl (Multiset.mem_map.mpr ⟨(x, p), hp, rfl⟩))))
  · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inr (Multiset.mem_map.mpr ⟨(y, q), hq, rfl⟩))))

/-- A complete bipartite graph with both sides inhabited connects all its vertices. -/
private lemma connected_join (r : Graph ι)
    (hl : ∃ a, a ∈ g.support) (hr : ∃ b, b ∈ h.support)
    (hx : x ∈ (fork true g h).support) (hy : y ∈ (fork true g h).support) :
    ((fork true g h).merge r).CrossConnected x y := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  have toLeft : ∀ z ∈ (fork true g h).support,
      ((fork true g h).merge r).CrossConnected a z := by
    intro z hz
    rw [support_fork, Multiset.mem_add] at hz
    rcases hz with hz | hz
    · exact .trans _ b _ (.rel _ _ (cross_join r ha hb))
        (.symm _ _ (.rel _ _ (cross_join r hz hb)))
    · exact .rel _ _ (cross_join r ha hz)
  exact .trans _ a _ (.symm _ _ (toLeft _ hx)) (toLeft _ hy)

/-- Even allowing paths of arbitrary length, an edge path cannot leave a summand. -/
private lemma stays_in_summand (hg : g.Closed) (hr : r.Closed)
    (hd : Disjoint g.support r.support) (p : (g.merge r).CrossConnected x y) :
    x ∈ g.support ↔ y ∈ g.support := by
  induction p with
  | rel u v e =>
    rcases Multiset.mem_add.mp e.1 with e | e
    · exact iff_of_true (hg e).1 (hg e).2
    · exact iff_of_false (Multiset.disjoint_right.mp hd (hr e).1)
        (Multiset.disjoint_right.mp hd (hr e).2)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

end

/-! ## Recovering the witnesses of a conjunction -/

abbrev Witness (ι : Type) (A B : Formula) := Tree ι A × Tree ι B

def witnessGraph (A B : Formula) (w : Witness ι A B) : Graph ι :=
  Graph.fork true (extract A w.1) (extract B w.2)

lemma witness_closed (w : Witness ι A B) : (witnessGraph A B w).Closed :=
  (extract_closed A w.1).fork (extract_closed B w.2) true
theorem witness_both (w : Witness ι A B) :
    ∃ x ∈ (extract A w.1).support, ∃ y ∈ (extract B w.2).support,
      (x,y) ∈ (witnessGraph A B w).edges := by
  obtain ⟨x,hx⟩ := extract_nonempty A w.1
  obtain ⟨y,hy⟩ := extract_nonempty B w.2
  exact ⟨x,hx,y,hy, Multiset.mem_add.mpr (.inr (Multiset.mem_product.mpr ⟨hx,hy⟩))⟩


lemma witness_nonempty (w : Witness ι A B) : ∃ x, x ∈ (witnessGraph A B w).support := by
  obtain ⟨x, hx⟩ := extract_nonempty A w.1
  exact ⟨x, by rw [witnessGraph, Graph.support_fork, Multiset.mem_add]; exact .inl hx⟩

/-- The component of a token in the cross-edge graph determines its witness.
The second conclusion recovers *all* the edges of that witness using this component,
even the internal edges that did not participate in the connectivity test.

The multiset formulation lets us remove witnesses one at a time. For a conjunction
tree `t`, taking `s = t.terms` gives `g = extract (.conj A B) t` by definition. -/
theorem witness_recovery {s : Multiset (Witness ι A B)} {w : Witness ι A B}
    {x : Token ι} (nd : (Graph.collect s (witnessGraph A B)).support.Nodup)
    (hw : w ∈ s) (hx : x ∈ (witnessGraph A B w).support) :
    let g := Graph.collect s (witnessGraph A B)
    (∀ y, g.CrossConnected x y ↔ y ∈ (witnessGraph A B w).support) ∧
    g.induced (g.CrossConnected x) = witnessGraph A B w := by
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hw
  rw [Graph.collect_cons] at nd ⊢
  rw [Graph.support_merge] at nd
  have hd := Multiset.disjoint_of_nodup_add nd
  have cw := witness_closed w
  have cr : (Graph.collect r (witnessGraph A B)).Closed :=
    Graph.Closed.collect witness_closed
  let g := (witnessGraph A B w).merge (Graph.collect r (witnessGraph A B))
  have component : ∀ y, g.CrossConnected x y ↔ y ∈ (witnessGraph A B w).support := by
    intro y
    exact ⟨fun path => (stays_in_summand cw cr hd path).mp hx,
      fun hy => connected_join _ (extract_nonempty A w.1) (extract_nonempty B w.2) hx hy⟩
  exact ⟨component, Graph.induced_merge cw cr hd component⟩

/-- Each token of the sum belongs to a witness, so every component based at a
vertex is accounted for. Tokens outside the graph are never taken as basepoints. -/
theorem crossConnected_iff {s : Multiset (Witness ι A B)} {x y : Token ι}
    (nd : (Graph.collect s (witnessGraph A B)).support.Nodup)
    (hx : x ∈ (Graph.collect s (witnessGraph A B)).support) :
    (Graph.collect s (witnessGraph A B)).CrossConnected x y ↔
      ∃ w ∈ s, x ∈ (witnessGraph A B w).support ∧ y ∈ (witnessGraph A B w).support := by
  constructor
  · intro p
    obtain ⟨w, hw, h⟩ := Graph.mem_support_collect.mp hx
    exact ⟨w, hw, h, ((witness_recovery nd hw h).1 y).mp p⟩
  · rintro ⟨w, hw, h, h'⟩
    exact ((witness_recovery nd hw h).1 y).mpr h'

/-- In a typed conjunction, every component on the actual vertices is the support
of exactly one witness. Its induced graph is the extraction of that witness. -/
theorem existsUnique_witness (t : Tree ι (.conj A B)) {x : Token ι}
    (nd : (extract (.conj A B) t).support.Nodup)
    (hx : x ∈ (extract (.conj A B) t).support) :
    let g := extract (.conj A B) t
    ∃! w : Witness ι A B, w ∈ t.terms ∧
      (∀ y, g.CrossConnected x y ↔ y ∈ (witnessGraph A B w).support) ∧
      g.induced (g.CrossConnected x) = witnessGraph A B w := by
  change (Graph.collect t.terms (witnessGraph A B)).support.Nodup at nd
  change x ∈ (Graph.collect t.terms (witnessGraph A B)).support at hx
  obtain ⟨w, hw, h⟩ := Graph.mem_support_collect.mp hx
  refine ⟨w, ⟨hw, witness_recovery nd hw h⟩, ?_⟩
  rintro v ⟨hv, comp, _⟩
  have hxv := (comp x).mp (.refl x)
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hw
  rw [hr, Graph.collect_cons, Graph.support_merge] at nd
  rw [hr, Multiset.mem_cons] at hv
  apply hv.resolve_right
  intro hvr
  exact Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add nd) h
    (Graph.mem_support_collect.mpr ⟨v, hvr, hxv⟩)

/-- To match a summand across equal graphs, pick *any* token in it. Recovering the
component of that token on either side gives the same graph. After identifying the two
witnesses, multiset cancellation leaves the same problem for the remaining summands. -/
private lemma sum_injective
    (inj : ∀ u v : Witness ι A B, (witnessGraph A B u).support.Nodup →
      witnessGraph A B u = witnessGraph A B v → u = v)
    (s t : Multiset (Witness ι A B)) (nd : (Graph.collect s (witnessGraph A B)).support.Nodup)
    (e : Graph.collect s (witnessGraph A B) = Graph.collect t (witnessGraph A B)) :
    s = t := by
  induction s using Multiset.induction generalizing t with
  | empty =>
    apply Eq.symm
    apply Multiset.eq_zero_of_forall_notMem
    intro w hw
    obtain ⟨x, hx⟩ := witness_nonempty w
    have h : x ∈ (Graph.collect t (witnessGraph A B)).support :=
      Graph.mem_support_collect.mpr ⟨w, hw, hx⟩
    rw [← e, Graph.mem_support_collect] at h
    simp at h
  | cons w s ih =>
    obtain ⟨x, hx⟩ := witness_nonempty w
    have hw := Multiset.mem_cons_self w s
    have ht : x ∈ (Graph.collect t (witnessGraph A B)).support := by
      rw [← e]
      exact Graph.mem_support_collect.mpr ⟨w, hw, hx⟩
    obtain ⟨v, hv, hy⟩ := Graph.mem_support_collect.mp ht
    have nd' : (Graph.collect t (witnessGraph A B)).support.Nodup := e ▸ nd
    have eq : witnessGraph A B w = witnessGraph A B v := by
      rw [← (witness_recovery nd hw hx).2, e, (witness_recovery nd' hv hy).2]
    rw [Graph.collect_cons, Graph.support_merge, Multiset.nodup_add] at nd
    have ev := inj w v nd.1 eq
    subst v
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hv
    rw [Graph.collect_cons, Graph.collect_cons] at e
    exact (Multiset.cons_inj_right w).mpr (ih r nd.2.1 (Graph.merge_left_cancel e))

/-! ## Recovering the children of a disjunction -/

private def branches {α β : Type} : OrTree α β → Option α × Option β
  | .left x => (some x, none)
  | .right y => (none, some y)
  | .both x y => (some x, some y)

private lemma branches_injective {α β : Type} :
    Function.Injective (branches (α := α) (β := β)) := by
  intro u v
  cases u <;> cases v <;> simp [branches]

private def optional (A : Formula) : Option (Tree ι A) → Graph ι
  | none => .empty
  | some t => extract A t

private lemma optional_closed (A : Formula) (u : Option (Tree ι A)) :
    (optional A u).Closed := by
  cases u with
  | none => exact Graph.closed_empty
  | some t => exact extract_closed A t

private lemma extract_ne_empty (A : Formula) (t : Tree ι A) :
    extract A t ≠ Graph.empty := by
  intro h
  obtain ⟨x, hx⟩ := extract_nonempty A t
  rw [h, Graph.support_empty] at hx
  exact Multiset.notMem_zero _ hx

/-- An empty branch has to be a default weakening, since a genuine tree has a token. -/
private lemma optional_injective
    (ih : ∀ {x y : Tree ι A}, (extract A x).support.Nodup → extract A x = extract A y → x = y)
    {u v : Option (Tree ι A)} (nd : (optional A u).support.Nodup)
    (e : optional A u = optional A v) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some y => exact (extract_ne_empty A y e.symm).elim
  | some x =>
    cases v with
    | none => exact (extract_ne_empty A x e).elim
    | some y => exact congrArg some (ih nd e)

private lemma extract_disj (u : Tree ι (.disj A B)) :
    extract (.disj A B) u =
      Graph.fork false (optional A (branches u).1) (optional B (branches u).2) := by
  cases u <;> rfl

/-! ## Injectivity for trees and forests -/

private lemma terms_injective : Function.Injective (Expansion.terms (α := α)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  exact Expansion.mk.injEq _ _ _ _ |>.mpr h

/-- Extraction determines each tree as soon as the signed wires in the
common graph are distinct. No derivability or switching criterion is required. -/
theorem extract_injective (A : Formula) {s t : Tree ι A}
    (nd : (extract A s).support.Nodup) (e : extract A s = extract A t) : s = t := by
  induction A with
  | top =>
    have hv := congrArg Graph.vertices e
    simp [extract, Graph.point] at hv
    exact congrArg Prod.fst hv
  | bot => cases s
  | lit a b =>
    have hv := congrArg Graph.vertices e
    simp only [extract, Graph.collect, Graph.point, Multiset.bind_singleton] at hv
    apply terms_injective
    exact Multiset.map_injective (fun _ _ h => congrArg (fun z => z.1.1) h) hv
  | conj A B ih ik =>
    apply terms_injective
    refine sum_injective (A := A) (B := B) ?_ s.terms t.terms nd e
    intro u v hu eq
    obtain ⟨hl, hr⟩ := Graph.fork_injective (extract_closed A u.1) (extract_closed B u.2)
      (extract_closed A v.1) (extract_closed B v.2) (b := true) hu eq
    rw [witnessGraph, Graph.support_fork, Multiset.nodup_add] at hu
    exact Prod.ext (ih hu.1 hl) (ik hu.2.1 hr)
  | disj A B ih ik =>
    rw [extract_disj] at nd
    rw [extract_disj, extract_disj] at e
    obtain ⟨hl, hr⟩ := Graph.fork_injective (optional_closed _ _) (optional_closed _ _)
      (optional_closed _ _) (optional_closed _ _) nd e
    rw [Graph.support_fork, Multiset.nodup_add] at nd
    exact branches_injective (Prod.ext (optional_injective ih nd.1 hl)
      (optional_injective ik nd.2.1 hr))

theorem E_injective {m n : Net ι Γ}
    (nd : (tokens (E m)).Nodup) (e : E m = E n) : m = n := by
  induction Γ with
  | nil => exact Subsingleton.elim (α := Unit) _ _
  | cons A Γ ih =>
    change ((extract A m.1).support + tokens (E m.2)).Nodup at nd
    rw [Multiset.nodup_add] at nd
    exact Prod.ext (extract_injective A nd.1 (congrArg Prod.fst e))
      (ih nd.2.1 (congrArg Prod.snd e))

/-! ## McKinley's conjecture for LK* -/

/-- A wire bijection witnessing isomorphism after extraction already witnesses
isomorphism of the two forests. It suffices to check distinctness on the target. -/
theorem E_reflects_iso {κ : Type} {m : Net ι Γ} {n : Net κ Γ}
    (nd : (tokens (E n)).Nodup) (h : CPIso (E m) (E n)) : NetIso m n := by
  obtain ⟨f, hf⟩ := h
  rw [E_rename] at hf
  exact ⟨f, (E_injective nd hf.symm).symm⟩

theorem EN_nodup (p : Deriv Γ) : (tokens (E (EN p))).Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  rintro ⟨x,s⟩
  rw [EN_count_token]
  split <;> simp

theorem netIso_of_cpIso {p q : Deriv Γ} (h : CPIso (I p) (I q)) :
    NetIso (EN p) (EN q) := by
  rw [I_eq_E_EN p, I_eq_E_EN q] at h
  exact E_reflects_iso (EN_nodup q) h

/-- G3. Combinatorial proofs and expansion nets identify exactly the same
LK* derivations of a fixed sequent, up to renaming of wires. -/
theorem cpIso_iff_netIso (p q : Deriv Γ) :
    CPIso (I p) (I q) ↔ NetIso (EN p) (EN q) :=
  ⟨netIso_of_cpIso, cpIso_of_netIso⟩

end PWS.LKStar.Units
