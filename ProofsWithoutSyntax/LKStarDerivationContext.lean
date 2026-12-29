import ProofsWithoutSyntax.LKStarDerivationFollow

/-! # Contexts and equations

The graph evaluation is compositional. The results of a derivation are
determined by the sets of results of its immediate premises, rule by rule.
A context uses one whole figure of its hole at a time, so correlations
between several ports of one subproof are kept. Therefore a subproof can
be replaced by any other subproof with the same results, in every
context. For cut-free subproofs this contains every ordinary equation. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Derivation

open PWS.LKStar.Formula
open Gentzen
open Stepwise (Nest)

variable {A B : Formula} {F G H : Figure ℕ} {L M N K : Seq} {p p' q q' r s : Code}
  {C : Code → Code} {σ τ : List Place}

/-! ## One rule at a time -/

theorem value_ex (t : LK p L) (s : Shuffle) : Value (.ex s p) (s.act L) H ↔
    ∃ F, Value p L F ∧ (F.move (moved s L.length)).Iso H := by
  constructor
  · intro h
    generalize e : s.act L = N at h
    cases h with
    | ex _ h k =>
      obtain rfl := typed_unique t h.typed
      exact ⟨_,h,k⟩
  · rintro ⟨F,h,k⟩; exact .ex s h k

theorem value_wk : Value (.wk A p) (A::L) H ↔ ∃ F, Value p L F ∧ (F.move (shift 1)).Iso H :=
  ⟨fun h => by cases h with | wk _ h k => exact ⟨_,h,k⟩,fun ⟨_,h,k⟩ => .wk A h k⟩

theorem value_par : Value (.par p) (disj A B::L) H ↔
    ∃ F, Value p (A::B::L) F ∧ (F.move pair).Iso H :=
  ⟨fun h => by cases h with | par h k => exact ⟨_,h,k⟩,fun ⟨_,h,k⟩ => .par h k⟩

theorem value_ctr : Value (.ctr p) (A::L) H ↔ ∃ F, Value p (A::A::L) F ∧ (F.move fold).Iso H :=
  ⟨fun h => by cases h with | ctr h k => exact ⟨_,h,k⟩,fun ⟨_,h,k⟩ => .ctr h k⟩

theorem value_mix (t : LK p L) : Value (.mix L.length p q) (L ++ M) H ↔
    ∃ F G, Value p L F ∧ Value q M G ∧ (F.mix L.length G).Iso H := by
  constructor
  · intro h
    generalize e : L ++ M = N at h
    generalize f : L.length = n at h
    cases h with
    | mix h g k =>
      obtain rfl := typed_unique t h.typed
      obtain rfl := List.append_cancel_left e
      exact ⟨_,_,h,g,k⟩
  · rintro ⟨F,G,h,g,k⟩; exact .mix h g k

theorem value_tensor (t : LK p (A::L)) :
    Value (.tensor L.length p q) (conj A B::(L ++ M)) H ↔
      ∃ F G, Value p (A::L) F ∧ Value q (B::M) G ∧
        ((F.fuse L.length G).core (conj A B::(L ++ M))).Iso H := by
  constructor
  · intro h
    generalize e : conj A B::(L ++ M) = N at h
    generalize f : L.length = n at h
    cases h with
    | tensor h g k =>
      obtain ⟨a,e₁⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := Formula.conj.inj a
      obtain ⟨-,rfl⟩ := List.cons.inj (typed_unique t h.typed)
      obtain rfl := List.append_cancel_left e₁
      exact ⟨_,_,h,g,k⟩
  · rintro ⟨F,G,h,g,k⟩; exact .tensor h g k

theorem value_cut (t : LK p (A::L)) : Value (.cut A p q) (L ++ M) H ↔
    ∃ F G, Value p (A::L) F ∧ Value q (A.dual::M) G ∧ CutFigure A L M F G H := by
  constructor
  · intro h
    generalize e : L ++ M = N at h
    cases h with
    | cut _ h g k =>
      obtain ⟨-,rfl⟩ := List.cons.inj (typed_unique t h.typed)
      obtain rfl := List.append_cancel_left e
      exact ⟨_,_,h,g,k⟩
  · rintro ⟨F,G,h,g,k⟩; exact .cut A h g k

/-! ## Contexts -/

/-- A context reads one whole result of its hole. -/
theorem through (c : Nest N L C) (t : LK p N) :
    Value (C p) L H ↔ ∃ q, Norm p q ∧ Value (C q) L H := by
  induction c generalizing H with
  | nil =>
    rw [value_iff t]
    constructor
    · rintro ⟨q,n,e⟩; exact ⟨q,n,(value_free (n.free t)).mpr e⟩
    · rintro ⟨q,n,e⟩; exact ⟨q,n,(value_free (n.free t)).mp e⟩
  | snoc c s i =>
    have w (q : Code) (n : Norm p q) := c.typed (n.free t).admitCuts
    cases s with
    | ex s =>
      rw [value_ex (c.typed t)]
      constructor
      · rintro ⟨F,h,k⟩
        obtain ⟨q,n,h⟩ := i.mp h
        exact ⟨q,n,.ex s h k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,h,k⟩ := (value_ex (w q n) s).mp h
        exact ⟨F,i.mpr ⟨q,n,h⟩,k⟩
    | wk A =>
      rw [value_wk]
      constructor
      · rintro ⟨F,h,k⟩
        obtain ⟨q,n,h⟩ := i.mp h
        exact ⟨q,n,.wk A h k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,h,k⟩ := value_wk.mp h
        exact ⟨F,i.mpr ⟨q,n,h⟩,k⟩
    | par =>
      rw [value_par]
      constructor
      · rintro ⟨F,h,k⟩
        obtain ⟨q,n,h⟩ := i.mp h
        exact ⟨q,n,.par h k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,h,k⟩ := value_par.mp h
        exact ⟨F,i.mpr ⟨q,n,h⟩,k⟩
    | ctr =>
      rw [value_ctr]
      constructor
      · rintro ⟨F,h,k⟩
        obtain ⟨q,n,h⟩ := i.mp h
        exact ⟨q,n,.ctr h k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,h,k⟩ := value_ctr.mp h
        exact ⟨F,i.mpr ⟨q,n,h⟩,k⟩
    | mixL u =>
      rw [value_mix (c.typed t)]
      constructor
      · rintro ⟨F,G,h,g,k⟩
        obtain ⟨q,n,h⟩ := i.mp h
        exact ⟨q,n,.mix h g k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,G,h,g,k⟩ := (value_mix (w q n)).mp h
        exact ⟨F,G,i.mpr ⟨q,n,h⟩,g,k⟩
    | mixR u =>
      rw [value_mix u]
      constructor
      · rintro ⟨F,G,h,g,k⟩
        obtain ⟨q,n,g⟩ := i.mp g
        exact ⟨q,n,.mix h g k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,G,h,g,k⟩ := (value_mix u).mp h
        exact ⟨F,G,h,i.mpr ⟨q,n,g⟩,k⟩
    | tensorL u =>
      rw [value_tensor (c.typed t)]
      constructor
      · rintro ⟨F,G,h,g,k⟩
        obtain ⟨q,n,h⟩ := i.mp h
        exact ⟨q,n,.tensor h g k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,G,h,g,k⟩ := (value_tensor (w q n)).mp h
        exact ⟨F,G,i.mpr ⟨q,n,h⟩,g,k⟩
    | tensorR u =>
      rw [value_tensor u]
      constructor
      · rintro ⟨F,G,h,g,k⟩
        obtain ⟨q,n,g⟩ := i.mp g
        exact ⟨q,n,.tensor h g k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,G,h,g,k⟩ := (value_tensor u).mp h
        exact ⟨F,G,h,i.mpr ⟨q,n,g⟩,k⟩
    | cutL u =>
      rw [value_cut (c.typed t)]
      constructor
      · rintro ⟨F,G,h,g,k⟩
        obtain ⟨q,n,h⟩ := i.mp h
        exact ⟨q,n,.cut _ h g k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,G,h,g,k⟩ := (value_cut (w q n)).mp h
        exact ⟨F,G,i.mpr ⟨q,n,h⟩,g,k⟩
    | cutR u =>
      rw [value_cut u]
      constructor
      · rintro ⟨F,G,h,g,k⟩
        obtain ⟨q,n,g⟩ := i.mp g
        exact ⟨q,n,.cut _ h g k⟩
      · rintro ⟨q,n,h⟩
        obtain ⟨F,G,h,g,k⟩ := (value_cut u).mp h
        exact ⟨F,G,h,i.mpr ⟨q,n,g⟩,k⟩

/-! ## Derivations with the same results -/

/-- Every result of the first derivation is a result of the second. -/
structure Below (L : Seq) (p q : Code) : Prop where
  src : LK p L
  dst : LK q L
  all : ∀ F, Value p L F → Value q L F

/-- The two derivations have the same results. -/
structure Same (L : Seq) (p q : Code) : Prop where
  src : LK p L
  dst : LK q L
  all : ∀ F, Value p L F ↔ Value q L F

lemma Same.refl (t : LK p L) : Same L p p := ⟨t,t,fun _ => .rfl⟩
lemma Same.symm (h : Same L p q) : Same L q p := ⟨h.dst,h.src,fun F => (h.all F).symm⟩
lemma Same.trans (h : Same L p q) (g : Same L q r) : Same L p r :=
  ⟨h.src,g.dst,fun F => (h.all F).trans (g.all F)⟩
lemma same_iff : Same L p q ↔ Below L p q ∧ Below L q p :=
  ⟨fun h => ⟨⟨h.src,h.dst,fun F => (h.all F).mp⟩,⟨h.dst,h.src,fun F => (h.all F).mpr⟩⟩,
    fun h => ⟨h.1.src,h.1.dst,fun F => ⟨h.1.all F,h.2.all F⟩⟩⟩

lemma Below.shell {D : Code → Code} (h : Below N p q) (s : Shell N L D) : Below L (D p) (D q) := by
  refine ⟨s.typed h.src,s.typed h.dst,fun F v => ?_⟩
  have a := h.src
  have b := h.dst
  have i := h.all
  cases s with
  | ex s => obtain ⟨F,h,k⟩ := (value_ex a s).mp v; exact .ex s (i _ h) k
  | wk A => obtain ⟨F,h,k⟩ := value_wk.mp v; exact .wk A (i _ h) k
  | par => obtain ⟨F,h,k⟩ := value_par.mp v; exact .par (i _ h) k
  | ctr => obtain ⟨F,h,k⟩ := value_ctr.mp v; exact .ctr (i _ h) k
  | mixL u => obtain ⟨F,G,h,g,k⟩ := (value_mix a).mp v; exact .mix (i _ h) g k
  | mixR u => obtain ⟨F,G,h,g,k⟩ := (value_mix u).mp v; exact .mix h (i _ g) k
  | tensorL u => obtain ⟨F,G,h,g,k⟩ := (value_tensor a).mp v; exact .tensor (i _ h) g k
  | tensorR u => obtain ⟨F,G,h,g,k⟩ := (value_tensor u).mp v; exact .tensor h (i _ g) k
  | cutL u => obtain ⟨F,G,h,g,k⟩ := (value_cut a).mp v; exact .cut _ (i _ h) g k
  | cutR u => obtain ⟨F,G,h,g,k⟩ := (value_cut u).mp v; exact .cut _ h (i _ g) k

/-- The evaluation is monotone in the hole of every context. -/
theorem Below.nest (h : Below N p q) (c : Nest N L C) : Below L (C p) (C q) := by
  induction c with
  | nil => exact h
  | snoc _ s i => exact i.shell s

/-- Derivations with the same results can be exchanged in every context. -/
theorem Same.nest (h : Same N p q) (c : Nest N L C) : Same L (C p) (C q) :=
  same_iff.mpr ⟨(same_iff.mp h).1.nest c,(same_iff.mp h).2.nest c⟩

/-- For cut-free derivations this is the ordinary proof identity. -/
theorem same_free (h : Free p L) (g : Free q L) : Same L p q ↔ Convert L p q := by
  rw [shown_equations h g]
  constructor
  · intro e F; rw [← value_free h,← value_free g]; exact e.all F
  · intro e
    exact ⟨h.admitCuts,g.admitCuts,fun F => by rw [value_free h,value_free g]; exact e F⟩

lemma Same.convert (h : Convert L p q) : Same L p q := (same_free h.src h.dst).mpr h

/-- **An equivalent cut-free subtree can be put in place of another one.**
The attainable classes of the whole derivation stay the same. -/
theorem replace (h : Convert N p q) (c : Nest N L C) : Same L (C p) (C q) :=
  (Same.convert h).nest c

/-- The same for the evaluation along schedules. The two derivations have
the same cuts at the same places. -/
theorem replace_follows (h : Convert N p q) (c : Nest N L C)
    (l : Legal (places (C p)) σ) (l' : Legal (places (C q)) τ) :
    Follows (C p) σ L F ↔ Follows (C q) τ L F := by
  have e := replace h c
  rw [follows_value e.src,follows_value e.dst,e.all F]
  simp only [l,l',true_and]

/-- The equations of derivations with cuts that are proved here: an
ordinary equation between two cut-free subproofs, in any context. -/
inductive Equation (L : Seq) : Code → Code → Prop
  | local {N : Seq} {C : Code → Code} {p q : Code} :
      Nest N L C → Convert N p q → Equation L (C p) (C q)

theorem equations_sound (t : LK p L) (h : Relation.ReflTransGen (Equation L) p q) :
    Same L p q := by
  induction h with
  | refl => exact .refl t
  | tail _ e i => cases e with | «local» c h => exact i.trans (replace h c)

/-! ## The number of results -/

/-- A derivation has a unique result if its results are all equal up to
renaming. Only then a single normal form represents all of them. -/
def Sole (L : Seq) (p : Code) : Prop := ∀ F G, Value p L F → Value p L G → F.Iso G

theorem sole_free (h : Free p L) : Sole L p := fun _ _ a b =>
  ((value_free h).mp a).unique ((value_free h).mp b)

/-- One normal form stands for the results of a derivation exactly if the
result is unique. -/
theorem sole_iff (t : LK p L) (n : Norm p q) : Sole L p ↔ Same L p q := by
  have f := n.free t
  constructor
  · intro s
    refine ⟨t,f.admitCuts,fun F => ⟨fun v => ?_,fun v => ?_⟩⟩
    · obtain ⟨G,e⟩ := shown_total f
      exact (value_free f).mpr (e.map (s _ _ (n.project t e) v))
    · exact n.project t ((value_free f).mp v)
  · intro e F G a b
    exact sole_free f F G ((e.all F).mp a) ((e.all G).mp b)

end PWS.LKStar.Derivation
