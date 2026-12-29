import ProofsWithoutSyntax.LKStarNTransport

/-! # Theorem N_DE foundations, part 2: bounded local replacements

`G5_LOCAL.md` §5.1 and the Remark after Lemma N2 in `G5_OBSTRUCTION.md` §4.

* `OT`: open derivations without marks, whose leaves may be holes. A hole records
  its index and the map that transports the hole's roots. `OT.fill` fills the
  holes, transporting each copy (`transport`).
* `BRep s σ σ'` bounds both frames and uses one shared filling, as for
  schemes. `BChain s` is its symmetric, reflexive, transitive closure.
  `LKStarNStrong` gives the source-only notion `StrongStep` and proves
  `BRep.strong`.
* (S3) is stated with `HubIso`, as specified. Without marks, `HubIso p q` holds
  exactly when `Iso p q` holds and some function `p.Wire → q.Wire` exists
  (`hubIso_iff_iso_mf`). Once `∗` is allowed the second condition can fail: an
  instance of O5 whose hole has no wire is not a step (`o5_star_not_hubIso`, and
  `o5_star_not_brep` in `LKStarNInst`).
* `BRepIso s` is the same notion with `Iso` in (S3), recorded as a repair that
  contains every such instance. `BRep s σ σ'` implies `BRepIso s σ σ'`
  (`BRep.toIso`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {p q t u v w : FPT} {x y z : Addr} {A B : Formula} {r : URule}
  {Γ : ASeq}

/-! ## Open derivations -/

/-- Open derivations without marks. A hole carries its index and, for a moved copy,
the map that transports its roots; `none` marks a copy in place. -/
inductive OT where
  | hole (i : ℕ) (f : Option (Addr → Addr))
  | ax (p q : Addr) (n : ℕ)
  | ident (p q : Addr) (A : Formula)
  | un (r : URule) (x : Addr) (t : OT)
  | and (x : Addr) (t u : OT)
  | mix (t u : OT)
  | wk (x : Addr) (A : Formula) (t : OT)
  | star

namespace OT

/-- Fill the holes; each copy is the transport of the hole's derivation. -/
def fill (θ : ℕ → FPT) : OT → FPT
  | .hole i none => θ i
  | .hole i (some f) => transport f (θ i)
  | .ax p q n => .ax p q n
  | .ident p q A => .ident p q A
  | .un r x t => .un r x (t.fill θ)
  | .and x t u => .and x (t.fill θ) (u.fill θ)
  | .mix t u => .mix (t.fill θ) (u.fill θ)
  | .wk x A t => .wk x A (t.fill θ)
  | .star => .star

/-- The number of rule instances. Holes and `∗` are not rule instances. -/
def rules : OT → ℕ
  | .hole .. | .star => 0
  | .ax .. | .ident .. => 1
  | .un _ _ t | .wk _ _ t => t.rules + 1
  | .and _ t u | .mix t u => t.rules + u.rules + 1

/-- The hole occurrences, with their transport maps. -/
def holes : OT → List (ℕ × Option (Addr → Addr))
  | .hole i f => [(i, f)]
  | .ax .. | .ident .. | .star => []
  | .un _ _ t | .wk _ _ t => t.holes
  | .and _ t u | .mix t u => t.holes ++ u.holes

/-- The indices of the holes used. -/
def idx (t : OT) : List ℕ := t.holes.map Prod.fst

/-- Each hole is used once, in place. -/
def InPlace (t : OT) : Prop := t.idx.Nodup ∧ ∀ h ∈ t.holes, h.2 = none

/-- A closed mark-free derivation as an open one. -/
def ofFPT : FPT → OT
  | .ax p q n => .ax p q n
  | .ident p q A => .ident p q A
  | .un r x t => .un r x (ofFPT t)
  | .and x t u => .and x (ofFPT t) (ofFPT u)
  | .mix t u => .mix (ofFPT t) (ofFPT u)
  | .wk x A t => .wk x A (ofFPT t)
  | .star => .star
  | .mark _ t => ofFPT t

lemma fill_ofFPT (θ : ℕ → FPT) {t : FPT} (mf : t.MarkFree) : (ofFPT t).fill θ = t := by
  induction t with
  | ax | ident | star => rfl
  | un _ _ _ ih | wk _ _ _ ih => simp [ofFPT, fill, ih mf]
  | and _ _ _ i j | mix _ _ i j => simp [ofFPT, fill, i mf.1, j mf.2]
  | mark => exact mf.elim

@[simp] lemma holes_ofFPT (t : FPT) : (ofFPT t).holes = [] := by
  induction t <;> simp [ofFPT, holes, *]

end OT

/-- The number of conclusion occurrences of a derivation. -/
def FPT.width (t : FPT) : ℕ := ((candidates t).filter (fun z => t.concl z ≠ none)).card

/-! ## The isomorphism of combinatorial proofs -/

lemma forced_markFree {t : FPT} (mf : t.MarkFree) (f : t.Wire → ι) : forced t f = ∅ := by
  induction t with
  | ax | ident | star => rfl
  | mark => exact mf.elim
  | wk _ _ _ ih | un _ _ _ ih => exact ih mf f
  | and _ _ _ i j | mix _ _ i j =>
    change forced _ (f ∘ Sum.inl) ∪ forced _ (f ∘ Sum.inr) = ∅
    rw [i mf.1, j mf.2, Set.empty_union]

/-- Without marks, the semantics is the hub drawing. So `Iso` is the isomorphism of
combinatorial proofs, preserving token leaves and edges. -/
theorem sem_markFree {t : FPT} (mf : t.MarkFree) (f : t.Wire → ι) :
    sem t f = cut (lax t f) (Hub t.concl (lax t f) ∅) := by
  unfold sem Marked.harvest
  rw [forced_markFree mf, pool_empty]

/-- On ordinary proofs of `Γ`, `Iso` and `HubIso` coincide. -/
theorem hubIso_iff_iso (hp : FProves p Γ) (hq : FProves q Γ) (op : p.Ordinary)
    (oq : q.Ordinary) : HubIso p q ↔ Iso p q := by
  constructor
  · intro h
    exact ((hubIso_iff_markedEq hp hq op oq).mp h).sound hp.good
  · intro a
    obtain ⟨wp, np, -, lp, ep⟩ := normalize hp op
    obtain ⟨wq, nq, -, lq, eq⟩ := normalize hq oq
    have Ep := (MixFree.PathIn.forget ep : MarkedEq p (ofW wp))
    have Eq := (MixFree.PathIn.forget eq : MarkedEq q (ofW wq))
    exact hubIso_of_iso hp hq np nq lp lq
      (((MarkedEq.sound Ep hp.good).symm.trans a).trans (MarkedEq.sound Eq hq.good))

/-- **O5 with an empty hole is not `HubIso`.** The left side has one wire, the
right side none. Both combinatorial proofs are empty and the two sides are `Iso`,
but no function of wires exists. -/
theorem o5_star_not_hubIso (x y : Addr) (A : Formula) (n : ℕ) :
    Garbage (.and x (.wk (0::x) A .star) (axAt (1::x) y n false))
        (.wk x (.conj A (lit n false)) (.wk y (lit n true) .star)) ∧
      ¬ HubIso (.and x (.wk (0::x) A .star) (axAt (1::x) y n false))
        (.wk x (.conj A (lit n false)) (.wk y (lit n true) .star)) := by
  refine ⟨.o5R false n, ?_⟩
  rintro ⟨j, -⟩
  exact (j (Sum.inr ())).elim

/-! ## `HubIso` and `Iso` without marks -/

/-- Mark-free contexts. -/
def Context.MarkFree : Context → Prop
  | .hole => True
  | .wk _ _ C | .un _ _ C => C.MarkFree
  | .andL _ C q | .mixL C q => C.MarkFree ∧ q.MarkFree
  | .andR _ p C | .mixR p C => p.MarkFree ∧ C.MarkFree
  | .mark .. => False

lemma Context.markFree_plug {C : Context} {t : FPT} :
    (C.plug t).MarkFree ↔ C.MarkFree ∧ t.MarkFree := by
  induction C with
  | hole => simp [Context.plug, Context.MarkFree]
  | wk _ _ _ ih | un _ _ _ ih => exact ih
  | andL _ _ _ ih | mixL _ _ ih =>
    simp only [Context.plug, FPT.MarkFree, Context.MarkFree, ih]; tauto
  | andR _ _ _ ih | mixR _ _ ih =>
    simp only [Context.plug, FPT.MarkFree, Context.MarkFree, ih]; tauto
  | mark => simp [Context.plug, FPT.MarkFree, Context.MarkFree]

/-- A function of the hole's wires, extended by the identity on the context. -/
def Context.mapWire {p q : FPT} (j : p.Wire → q.Wire) :
    (C : Context) → (C.plug p).Wire → (C.plug q).Wire
  | .hole => j
  | .wk _ _ C => C.mapWire j
  | .un _ _ C => C.mapWire j
  | .mark _ C => C.mapWire j
  | .andL _ C _ => Sum.map (C.mapWire j) _root_.id
  | .mixL C _ => Sum.map (C.mapWire j) _root_.id
  | .andR _ _ C => Sum.map _root_.id (C.mapWire j)
  | .mixR _ C => Sum.map _root_.id (C.mapWire j)

lemma rename_keep_congr {K : Set ι} {g : Graph ι} {f f' : ι → κ}
    (e : ∀ i ∈ K, f i = f' i) : (keep K g).rename f = (keep K g).rename f' := by
  simp only [Graph.rename, keep, Graph.mk.injEq]
  constructor
  · apply Multiset.map_congr rfl
    intro a m
    rw [Multiset.mem_filter] at m
    simp [Prod.map, e _ m.2]
  · apply Multiset.map_congr rfl
    intro a m
    rw [Multiset.mem_filter] at m
    simp [Prod.map, e _ m.2.1, e _ m.2.2]

lemma rename_injective {j : ι → κ} (hj : Function.Injective j) :
    Function.Injective (Graph.rename j) := by
  rintro ⟨v, e⟩ ⟨v', e'⟩ h
  simp only [Graph.rename, Graph.mk.injEq] at h
  have t : Function.Injective (Prod.map j (_root_.id : Bool → Bool)) :=
    hj.prodMap Function.injective_id
  obtain ⟨h1, h2⟩ := h
  rw [Multiset.map_injective (t.prodMap Function.injective_id) h1,
    Multiset.map_injective (t.prodMap t) h2]

lemma support_rename' (g : Graph ι) (f : ι → κ) :
    (g.rename f).support = g.support.map (Prod.map f _root_.id) := by
  simp only [Graph.support, Graph.rename, Multiset.map_map]
  rfl

/-- Without marks, the semantics under an injective labelling is the renamed
combinatorial proof. -/
lemma sem_cp {t : FPT} (mf : t.MarkFree) {l : t.Wire → ι} (hl : Function.Injective l)
    (z : Addr) : sem t l z = (CP t z).map (Graph.rename l) := by
  have e := sem_comp t _root_.id hl z
  rw [Function.comp_id] at e
  rw [e, sem_markFree mf]
  rfl

lemma cp_live {t : FPT} {z : Addr} {g : Graph t.Wire} (e : CP t z = some g)
    {u : Token t.Wire} (m : u ∈ g.support) : u.1 ∈ LiveWires t := by
  have e' : (Ilax t z).map (keep (LiveWires t)) = some g := e
  obtain ⟨g0, -, rfl⟩ := Option.map_eq_some_iff.mp e'
  obtain ⟨⟨u', s⟩, m', rfl⟩ := Multiset.mem_map.mp m
  exact (keep_record.mp m').2

/-- Every live wire has a token in the combinatorial proof. -/
lemma live_end {t : FPT} (hw : t.WF) {w : t.Wire} (hl : w ∈ LiveWires t) :
    ∃ z g b, CP t z = some g ∧ (w, b) ∈ g.support := by
  obtain ⟨z, m⟩ := end_exists hw _root_.id w false
  cases e : lax t _root_.id z with
  | none => simp [endsAt, e] at m
  | some g0 =>
    simp only [endsAt, e, Option.map_some, Option.getD_some] at m
    obtain ⟨⟨u, s⟩, m', hu⟩ := Multiset.mem_map.mp m
    simp only at hu
    subst hu
    refine ⟨z, keep (LiveWires t) g0, false, ?_, ?_⟩
    · show (lax t _root_.id z).map (keep (LiveWires t)) = _
      rw [e]; rfl
    · exact Multiset.mem_map.mpr ⟨(_, s), keep_record.mpr ⟨m', hl⟩, rfl⟩

lemma map_cp_congr {t : FPT} {z : Addr} {f f' : t.Wire → κ}
    (e : ∀ i ∈ LiveWires t, f i = f' i) :
    (CP t z).map (Graph.rename f) = (CP t z).map (Graph.rename f') := by
  show ((Ilax t z).map (keep (LiveWires t))).map _ = ((Ilax t z).map (keep (LiveWires t))).map _
  rw [Option.map_map, Option.map_map]
  congr 1
  funext g0
  exact rename_keep_congr e

/-- `HubIso` gives `Iso` without marks. -/
theorem iso_of_hubIso (mp : p.MarkFree) (mq : q.MarkFree) (h : HubIso p q) : Iso p q := by
  obtain ⟨j, b, d⟩ := h
  let l : p.Wire → q.Wire ⊕ p.Wire := fun w => if w ∈ LiveWires p then .inl (j w) else .inr w
  have hl : Function.Injective l := by
    intro w w' e
    by_cases a : w ∈ LiveWires p <;> by_cases a' : w' ∈ LiveWires p <;>
      simp only [l, a, a', ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
    · exact b.injOn a a' e
    · exact e
  refine ⟨q.Wire ⊕ p.Wire, l, Sum.inl, hl, Sum.inl_injective, funext fun z => ?_⟩
  rw [sem_cp mp hl, sem_cp mq Sum.inl_injective, ← d z, Option.map_map]
  have c : (Graph.rename (Sum.inl : q.Wire → q.Wire ⊕ p.Wire) ∘ Graph.rename j) =
      Graph.rename ((Sum.inl : q.Wire → q.Wire ⊕ p.Wire) ∘ j) := by
    funext g; exact rename_comp g j Sum.inl
  rw [c]
  exact map_cp_congr fun i hi => by simp [l, hi]

/-- Without marks, `Iso` together with any function of wires gives `HubIso`. -/
theorem hubIso_of_iso_mf (hp : p.WF) (hq : q.WF) (mp : p.MarkFree) (mq : q.MarkFree)
    (a : Iso p q) (d : Nonempty (p.Wire → q.Wire)) : HubIso p q := by
  obtain ⟨d⟩ := d
  obtain ⟨ι, l, j, hl, hj, e⟩ := a
  have E : ∀ z, (CP p z).map (Graph.rename l) = (CP q z).map (Graph.rename j) := fun z => by
    rw [← sem_cp mp hl, ← sem_cp mq hj, e]
  have side : ∀ {p q : FPT} (hp : p.WF) {l : p.Wire → ι} {j : q.Wire → ι}
      (E : ∀ z, (CP p z).map (Graph.rename l) = (CP q z).map (Graph.rename j)),
      ∀ w ∈ LiveWires p, ∃ v ∈ LiveWires q, j v = l w := by
    intro p q hp l j E w hw
    obtain ⟨z, g, b, eg, m⟩ := live_end hp hw
    have k := E z
    rw [eg] at k
    cases eq : CP q z with
    | none => rw [eq] at k; simp at k
    | some g' =>
      rw [eq] at k
      simp only [Option.map_some, Option.some.injEq] at k
      have m1 : (l w, b) ∈ (g.rename l).support := by
        rw [support_rename']; exact Multiset.mem_map.mpr ⟨_, m, rfl⟩
      rw [k, support_rename'] at m1
      obtain ⟨u, mu, hu⟩ := Multiset.mem_map.mp m1
      exact ⟨u.1, cp_live eq mu, congrArg Prod.fst hu⟩
  have fw := side hp E
  have bw := side hq (fun z => (E z).symm)
  let k : p.Wire → q.Wire := fun w => if h : ∃ v ∈ LiveWires q, j v = l w then h.choose else d w
  have hk : ∀ w ∈ LiveWires p, k w ∈ LiveWires q ∧ j (k w) = l w := fun w hw => by
    have h := fw w hw
    simp only [k, h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨k, ⟨fun w hw => (hk w hw).1,
    fun w hw w' hw' c => hl (by rw [← (hk w hw).2, ← (hk w' hw').2, c]), fun v hv => ?_⟩,
    fun z => ?_⟩
  · obtain ⟨w, hw, c⟩ := bw v hv
    exact ⟨w, hw, hj (by rw [(hk w hw).2, c])⟩
  · apply Option.map_injective (rename_injective hj)
    rw [← E z, Option.map_map]
    have c : (Graph.rename j ∘ Graph.rename k) = Graph.rename (j ∘ k) := by
      funext g; exact rename_comp g k j
    rw [c]
    exact map_cp_congr fun i hi => (hk i hi).2

/-- **`HubIso` without marks**: `Iso` together with a function of wires. -/
theorem hubIso_iff_iso_mf (hp : p.WF) (hq : q.WF) (mp : p.MarkFree) (mq : q.MarkFree) :
    HubIso p q ↔ Iso p q ∧ Nonempty (p.Wire → q.Wire) :=
  ⟨fun h => ⟨iso_of_hubIso mp mq h, let ⟨j, _⟩ := h; ⟨j⟩⟩,
    fun ⟨a, d⟩ => hubIso_of_iso_mf hp hq mp mq a d⟩

lemma wireFun {α β : Sort*} (h : Nonempty α → Nonempty β) : Nonempty (α → β) := by
  by_cases a : Nonempty α
  · obtain ⟨b⟩ := h a
    exact ⟨fun _ => b⟩
  · exact ⟨fun x => (a ⟨x⟩).elim⟩

/-! ## Bounded local replacements -/

/-- The shape shared by bounded local replacements, with the relation `S3` that
(S3) asks of the redex and the reduct. -/
def BRepBy (S3 : FPT → FPT → Prop) (s : ℕ) (σ σ' : FPT) : Prop :=
  ∃ (C : Context) (L R : OT) (θ : ℕ → FPT),
    σ = C.plug (L.fill θ) ∧ σ' = C.plug (R.fill θ) ∧ σ.MarkFree ∧ σ'.MarkFree ∧
    L.InPlace ∧ L.rules ≤ s ∧ R.rules ≤ s ∧
    (∀ i ∈ L.idx, i ∈ R.idx ∨ (θ i).width ≤ s) ∧ (∀ i ∈ R.idx, i ∈ L.idx) ∧
    (∀ i f, (i, some f) ∈ R.holes → FGood (θ i) ∧ (θ i).MarkFree ∧ TMap (θ i).concl f) ∧
    FGood (L.fill θ) ∧ FGood (R.fill θ) ∧ (L.fill θ).concl = (R.fill θ).concl ∧
    S3 (L.fill θ) (R.fill θ)

/-- **A replacement with both frames bounded by `s`**. See `StrongStep` for the source bound.
`σ = C[L(θ)]` and `σ′ = C[R(θ)]` in a context `C`, between mark-free derivations,
where
* (S1) `L` uses each hole once, in place, and `L` and `R` have at most `s` rule
  instances each;
* (S2) each hole of `L` is used by `R`, or its derivation has at most `s`
  conclusion occurrences; `R` uses only holes of `L`, and every copy in `R` is a
  transport along an injective map with incomparable images;
* (S3) `L(θ)` and `R(θ)` are well formed, prove the same sequent and are
  `HubIso`. -/
def BRep (s : ℕ) : FPT → FPT → Prop := BRepBy HubIso s

/-- The repair of (S3) with `Iso` in place of `HubIso`. It contains `BRep s`
(`BRep.toIso`) and every instance of O5. -/
def BRepIso (s : ℕ) : FPT → FPT → Prop := BRepBy Iso s

/-- Chains of bounded local replacements, in both directions. -/
def BChain (s : ℕ) : FPT → FPT → Prop := Relation.EqvGen (BRep s)

lemma BRepBy.mono {S3 : FPT → FPT → Prop} {s s' : ℕ} (h : BRepBy S3 s p q) (k : s ≤ s') :
    BRepBy S3 s' p q := by
  obtain ⟨C, L, R, θ, e1, e2, m1, m2, ip, rl, rr, s2, s2', tr, g1, g2, c, a⟩ := h
  exact ⟨C, L, R, θ, e1, e2, m1, m2, ip, rl.trans k, rr.trans k,
    fun i hi => (s2 i hi).imp_right (·.trans k), s2', tr, g1, g2, c, a⟩

lemma BRep.mono {s s' : ℕ} (h : BRep s p q) (k : s ≤ s') : BRep s' p q :=
  BRepBy.mono h k

lemma BRepBy.structural {S3 : FPT → FPT → Prop} {s : ℕ} (h : BRepBy S3 s p q) :
    (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  obtain ⟨C, L, R, θ, rfl, rfl, -, -, -, -, -, -, -, -, g1, g2, c, -⟩ := h
  exact ⟨plug_wf C c (iff_of_true g1.1 g2.1), plug_concl C c⟩

theorem BRep.structural {s : ℕ} (h : BRep s p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl :=
  BRepBy.structural h

/-- Steps keep (S3) when it gives `Iso` on mark-free derivations. -/
theorem BRepBy.iso {S3 : FPT → FPT → Prop} {s : ℕ}
    (k : ∀ {a b : FPT}, a.MarkFree → b.MarkFree → S3 a b → Iso a b)
    (h : BRepBy S3 s p q) (hp : FGood p) : Iso p q := by
  obtain ⟨C, L, R, θ, rfl, rfl, m1, m2, -, -, -, -, -, -, g1, g2, c, a⟩ := h
  exact (k (Context.markFree_plug.mp m1).2 (Context.markFree_plug.mp m2).2 a).context C c hp
    ((plug_good C c (iff_of_true g1.1 g2.1)).mp hp)

/-- A bounded local replacement is a sound step in its context. -/
theorem BRep.iso {s : ℕ} (h : BRep s p q) (hp : FGood p) : Iso p q :=
  BRepBy.iso (fun ma mb a => iso_of_hubIso ma mb a) h hp

theorem BRepIso.iso {s : ℕ} (h : BRepIso s p q) (hp : FGood p) : Iso p q :=
  BRepBy.iso (fun _ _ a => a) h hp

/-- **A bounded local replacement is `HubIso` in its context.** -/
theorem BRep.hubIso {s : ℕ} (h : BRep s p q) (hp : FGood p) : HubIso p q := by
  have a := h.iso hp
  have w := h.structural.1.mp hp.1
  obtain ⟨C, L, R, θ, rfl, rfl, m1, m2, -, -, -, -, -, -, -, -, -, j, -⟩ := h
  exact hubIso_of_iso_mf hp.1 w m1 m2 a ⟨C.mapWire j⟩

theorem BRep.toIso {s : ℕ} (h : BRep s p q) : BRepIso s p q := by
  obtain ⟨C, L, R, θ, e1, e2, m1, m2, ip, rl, rr, s2, s2', tr, g1, g2, c, a⟩ := h
  have m1' := m1
  have m2' := m2
  rw [e1] at m1'
  rw [e2] at m2'
  exact ⟨C, L, R, θ, e1, e2, m1, m2, ip, rl, rr, s2, s2', tr, g1, g2, c,
    iso_of_hubIso (Context.markFree_plug.mp m1').2 (Context.markFree_plug.mp m2').2 a⟩

end PWS.LKStar.Weak.Full
