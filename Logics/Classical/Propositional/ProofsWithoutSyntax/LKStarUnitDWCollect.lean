import ProofsWithoutSyntax.LKStarUnitDWExcise

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-! Theorem A, with explicit wire inclusion and padding. -/

def pad (Γ : ASeq) (N : Drawing ι) : Drawing ι :=
  fun z => if Γ z = none then none else some ((N z).getD empty)

lemma pad_of_some (e : Γ z = some A) (N : Drawing ι) :
    pad Γ N z = some ((N z).getD empty) := by simp [pad,e]

def collected (t : WPT) (f : t.Wire → ι) (S : Set Addr) : Drawing ι :=
  cut (lax t f) (Hub t.concl (lax t f) S)

variable {a : Part ι}

lemma Result.mem (l : Result t f S a) (i : t.Wire) :
    f i ∈ Hub t.concl (lax t f) S ↔ f i ∈ a.wires :=
  ⟨l.max _ (hub_allowed _ _ _) i,fun m => l.valid.subset_hub m⟩

lemma Result.pad (l : Result t f S a) (h : WGood t) (hf : Function.Injective f) :
    collected t f S = pad t.concl a.draw := by
  funext z
  by_cases m : t.concl z = none
  · simp [collected,cut,Weak.pad,m,(lax_none h.1).mpr m]
  obtain ⟨A,g,d⟩ := slot_of h.1 f m
  simp only [collected,cut,d.2,Option.map_some,keep_of_range h hf l.mem d,pad_of_some d.1]
  by_cases n : (keep a.wires g).Active
  · rw [((l.shows d).1 n).2]; rfl
  rw [l.ok.none.mpr ((l.shows d).2 n),((typed_any h hf d).keep _).inactive n]
  rfl

lemma Result.subseq (l : Result t f S a) (h : WGood t) (z : Addr) :
    a.concl z = none ∨ a.concl z = t.concl z := by
  by_cases m : t.concl z = none
  · exact .inl (l.absent _ m)
  obtain ⟨A,g,d⟩ := slot_of h.1 f m
  by_cases n : (keep a.wires g).Active
  · exact .inr (((l.shows d).1 n).1.trans d.1.symm)
  exact .inl ((l.shows d).2 n)

theorem theoremA (h : WGood t) (S : Set Addr) :
    cut (Ilax t) (Hub t.concl (Ilax t) S) = pad t.concl (prune t id S).draw :=
  (prune_result h Function.injective_id S).pad h Function.injective_id

theorem survivors (h : WGood t) (S : Set Addr) :
    (prune t id S).wires = Hub t.concl (Ilax t) S := by
  ext i
  exact ((prune_result h Function.injective_id S).mem i).symm

theorem excise_spec (h : WGood t) {u : PT} (v : excise t S = some u) :
    Proves u u.concl ∧ (∀ z, u.concl z = none ∨ u.concl z = t.concl z) ∧
    ∃ j : u.Wire ↪ t.Wire, Set.range j = Hub t.concl (Ilax t) S ∧
      cut (Ilax t) (Hub t.concl (Ilax t) S) = pad t.concl (Perm.direct u j) := by
  have l := prune_result h Function.injective_id S
  have e := survivors h S
  have w := theoremA h S
  unfold excise at v
  cases he : prune t id S with
  | zero => simp [he,Part.proof] at v
  | tree p j =>
    simp only [he,Part.proof,Option.some.injEq] at v
    subst u
    rw [he] at l e w
    exact ⟨⟨l.ok.1,rfl,l.inc h⟩,l.subseq h,⟨j,l.ok.2⟩,e,w⟩

lemma excise_zero (h : WGood t) (v : excise t S = none) :
    Hub t.concl (Ilax t) S = ∅ ∧
    cut (Ilax t) (Hub t.concl (Ilax t) S) = pad t.concl (fun _ => none) := by
  have e := survivors h S
  have w := theoremA h S
  unfold excise at v
  cases he : prune t id S with
  | zero =>
    rw [he] at e w
    exact ⟨e.symm,w⟩
  | tree => simp [he,Part.proof] at v

lemma rebuild_nonempty (h : a.proof ≠ none) (r : URule) (x : Addr) (Γ : ASeq) :
    (a.rebuild r x Γ).proof ≠ none := by
  cases a with
  | zero => exact (h rfl).elim
  | tree u j =>
    cases r <;> simp only [Part.rebuild] <;> split_ifs <;>
      simp [Part.proof,Part.unary,Part.rise]

lemma join_left {b : Part ι} (h : a.proof ≠ none) : (a.join b).proof ≠ none := by
  cases a <;> cases b <;> simp_all [Part.proof,Part.join]

lemma join_right {b : Part ι} (h : b.proof ≠ none) : (a.join b).proof ≠ none := by
  cases a <;> cases b <;> simp_all [Part.proof,Part.join]

lemma pair_live {b : Part ι} (l : a.proof ≠ none) (r : b.proof ≠ none) :
    (a.pair x b).proof ≠ none := by
  cases a <;> cases b <;> simp_all [Part.proof,Part.pair]

lemma prune_nonempty (t : WPT) (f : t.Wire → ι) : (prune t f ∅).proof ≠ none := by
  induction t with
  | one | ax => simp [prune,Part.proof]
  | wk _ _ _ ih => exact ih f
  | un r x t ih =>
    have e : pull ∅ r x = ∅ := by ext; simp [pull]
    rw [prune,e]; exact rebuild_nonempty (ih f) _ _ _
  | mix p q ip _ => exact join_left (ip (f ∘ Sum.inl))
  | and x p q ip iq =>
    have d (z : Addr) : force ∅ z (x ∈ (∅ : Set Addr)) = ∅ := by ext; simp [force]
    simp only [prune,d]
    split
    · exact join_left (ip _)
    split
    · exact join_right (iq _)
    exact pair_live (ip _) (iq _)

theorem ε_nonempty (t : WPT) : ε t ≠ none := prune_nonempty t id

def core (t : WPT) : PT := (ε t).get (Option.isSome_iff_ne_none.mpr (ε_nonempty t))

theorem ε_core (t : WPT) : ε t = some (core t) := (Option.some_get _).symm

theorem core_proves (h : WGood t) : Proves (core t) (core t).concl :=
  (excise_spec h (ε_core t)).1

/-- Include the weakening-free fragment. -/
def strong : PT → WPT
  | .one x => .one x
  | .ax x y n => .ax x y n
  | .un r x u => .un r x (strong u)
  | .and x u v => .and x (strong u) (strong v)
  | .mix u v => .mix (strong u) (strong v)

def strongWire : (u : PT) → (strong u).Wire ≃ u.Wire
  | .one _ | .ax .. => Equiv.refl _
  | .un _ _ u => strongWire u
  | .and _ u v | .mix u v => Equiv.sumCongr (strongWire u) (strongWire v)

@[simp] lemma strong_concl (u : PT) : (strong u).concl = u.concl := by
  induction u <;> simp [strong,PT.concl,WPT.concl, *]

@[simp] lemma strong_wf (u : PT) : (strong u).WF ↔ u.WF := by
  induction u <;> simp [strong,PT.WF,WPT.WF, *]

lemma strong_good (u : PT) : WGood (strong u) ↔ Good u := by simp [Good,WGood]

lemma strong_lax (u : PT) (j : u.Wire → ι) :
    lax (strong u) (j ∘ strongWire u) = Perm.direct u j := by
  induction u with
  | one | ax => rfl
  | un r x u ih =>
    exact congrArg (fun m => unOp r x (r.graph x m) m) (ih j)
  | and x u v l r =>
    exact congrArg₂ (fun m n => andOp x (andV (fork true) x m n) m n)
      (l (j ∘ Sum.inl)) (r (j ∘ Sum.inr))
  | mix u v l r => exact congrArg₂ mixOp (l (j ∘ Sum.inl)) (r (j ∘ Sum.inr))

lemma direct_comp (u : PT) (j : u.Wire → ι) (e : ι → κ) (z : Addr) :
    Perm.direct u (e ∘ j) z = (Perm.direct u j z).map (Graph.rename e) := by
  rw [← strong_lax,← strong_lax]
  exact lax_comp (strong u) (j ∘ strongWire u) e z

lemma keep_univ (N : Drawing ι) : cut N Set.univ = N := by
  funext z
  cases e : N z <;> simp [cut,e,keep_all]

def PTwire : (u : PT) → u.Wire
  | .one _ | .ax .. => ()
  | .un _ _ u => PTwire u
  | .mix u _ | .and _ u _ => Sum.inl (PTwire u)

theorem hub_nonempty (h : WGood t) : (Hub t.concl (Ilax t) ∅).Nonempty := by
  obtain ⟨j,e,_⟩ := (excise_spec h (ε_core t)).2.2
  exact ⟨j (PTwire _),by rw [← e]; exact ⟨_,rfl⟩⟩

end PWS.LKStar.Units.Structural.Weak
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-! Garbage-collected form. Dead roots are inserted in increasing address order. -/

def candidates : WPT → Finset Addr
  | .one x => {x}
  | .ax x y _ => {x,y}
  | .wk x _ t | .un _ x t => insert x (candidates t)
  | .mix p q => candidates p ∪ candidates q
  | .and x p q => insert x (candidates p ∪ candidates q)

lemma covered (m : t.concl z ≠ none) : z ∈ candidates t := by
  induction t with
  | one x =>
    simp only [WPT.concl,oneOp] at m
    split_ifs at m <;> simp_all [candidates]
  | ax x y n =>
    simp only [WPT.concl,axOp] at m
    split_ifs at m <;> simp_all [candidates]
  | wk x A t ih =>
    simp only [WPT.concl,addRoot] at m
    split at m
    · simp [candidates, *]
    exact Finset.mem_insert_of_mem (ih m)
  | un r x t ih =>
    simp only [WPT.concl,unOp] at m
    split_ifs at m
    · simp [candidates, *]
    · contradiction
    exact Finset.mem_insert_of_mem (ih m)
  | mix p q ip iq =>
    simp only [WPT.concl,mixOp,ne_eq,Option.or_eq_none_iff,not_and_or] at m
    exact Finset.mem_union.mpr (m.imp ip iq)
  | and x p q ip iq =>
    simp only [WPT.concl,andOp] at m
    split_ifs at m
    · simp [candidates, *]
    · contradiction
    · contradiction
    simp only [ne_eq,Option.or_eq_none_iff,not_and_or] at m
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (m.imp ip iq))

def deadSet (t : WPT) :=
  (candidates t).filter (fun z => t.concl z ≠ none ∧ (core t).concl z = none)

lemma mem_dead : z ∈ deadSet t ↔ t.concl z ≠ none ∧ (core t).concl z = none :=
  Finset.mem_filter.trans ⟨And.right,fun h => ⟨covered h.1,h⟩⟩

def dead (t : WPT) := (deadSet t).toList.mergeSort

lemma dead_eq (c : p.concl = q.concl) (d : (core p).concl = (core q).concl) :
    dead p = dead q := by
  have e : deadSet p = deadSet q := by ext; rw [mem_dead,mem_dead,c,d]
  rw [dead,dead,e]

def put (Γ : ASeq) (z : Addr) (t : WPT) : WPT := .wk z ((Γ z).getD (.lit 0 false)) t

def restore (Γ : ASeq) : List Addr → WPT → WPT
  | [], u => u
  | z::zs, u => restore Γ zs (put Γ z u)

def restoreWire (Γ : ASeq) : (l : List Addr) → (t : WPT) → (restore Γ l t).Wire ≃ t.Wire
  | [], t => Equiv.refl t.Wire
  | z::zs,t => restoreWire Γ zs (put Γ z t)

lemma restore_spec (l : List Addr) (d : l.Nodup) (hw : t.WF)
    (s : ∀ z, t.concl z = none ∨ t.concl z = Γ z)
    (e : ∀ z, z ∈ l ↔ Γ z ≠ none ∧ t.concl z = none)
    (f : t.Wire → ι) :
    (restore Γ l t).WF ∧ (restore Γ l t).concl = Γ ∧
      lax (restore Γ l t) (f ∘ restoreWire Γ l t) = pad Γ (lax t f) := by
  induction l generalizing t with
  | nil =>
    have c : t.concl = Γ := by
      funext z
      rcases s z with a | a
      · have n : Γ z = none := by by_contra b; exact List.not_mem_nil ((e z).mpr ⟨b,a⟩)
        exact a.trans n.symm
      exact a
    refine ⟨hw,c,?_⟩
    change lax t f = _
    funext z
    rw [← c]
    cases h : lax t f z with
    | none => simp [pad,(lax_none hw).mp h]
    | some g =>
      have n : t.concl z ≠ none := by intro a; rw [(lax_none hw).mpr a] at h; contradiction
      simp [pad,n,h]
  | cons x l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    obtain ⟨a,b⟩ := (e x).mp (by simp)
    obtain ⟨A,c⟩ := Option.ne_none_iff_exists'.mp a
    have w : (put Γ x t).WF := ⟨hw,b⟩
    have sub (z) : (put Γ x t).concl z = none ∨ (put Γ x t).concl z = Γ z := by
      by_cases m : z = x
      · simp [put,WPT.concl,addRoot,m,c]
      simpa [put,WPT.concl,addRoot,m] using s z
    have l' (z) : z ∈ l ↔ Γ z ≠ none ∧ (put Γ x t).concl z = none := by
      by_cases m : z = x
      · simp [put,WPT.concl,addRoot,m,n]
      simpa [put,WPT.concl,addRoot,m] using e z
    have pd : pad Γ (lax (put Γ x t) f) = pad Γ (lax t f) := by
      funext z
      by_cases m : z = x
      · subst z; simp [put,lax,addRoot,pad,(lax_none hw).mpr b]
      simp [pad,put,lax,addRoot,m]
    obtain ⟨v,j,k⟩ := ih d w sub l' f
    exact ⟨v,j,k.trans pd⟩

def gc (t : WPT) := restore t.concl (dead t) (strong (core t))

def gcWire (t : WPT) : (gc t).Wire ≃ (core t).Wire :=
  (restoreWire t.concl (dead t) (strong (core t))).trans (strongWire (core t))

lemma gc_spec (h : WGood t) (j : (core t).Wire → ι) :
    WProves (gc t) t.concl ∧ lax (gc t) (j ∘ gcWire t) = pad t.concl (Perm.direct (core t) j) := by
  obtain ⟨v,s,_⟩ := excise_spec h (ε_core t)
  have d : (dead t).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have ms (z) : z ∈ dead t ↔ t.concl z ≠ none ∧ (strong (core t)).concl z = none := by
    simp [dead,mem_dead]
  obtain ⟨w,e,m⟩ := restore_spec (dead t) d ((strong_wf _).mpr v.1)
    (by simpa using s) ms (j ∘ strongWire (core t))
  rw [strong_lax] at m
  exact ⟨⟨w,e,h.2⟩,m⟩

theorem gc_proves (h : WGood t) : WProves (gc t) t.concl := (gc_spec h id).1

theorem corollaryA'' (h : WGood t) :
    ∃ j : (gc t).Wire ↪ t.Wire, Set.range j = Hub t.concl (Ilax t) ∅ ∧
      CP t = lax (gc t) j := by
  obtain ⟨k,e,c⟩ := (excise_spec h (ε_core t)).2.2
  refine ⟨(gcWire t).toEmbedding.trans k,?_,c.trans (gc_spec h k).2.symm⟩
  change Set.range (k ∘ gcWire t) = _
  rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,e]

end PWS.LKStar.Units.Structural.Weak
end

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

/-! Typed traces for the rotation proofs. The two projections are exactly
the conclusion and the lax graph. This makes the G4 forest identities
applicable even at a weakened slot. -/

abbrev Ink (ι : Type) := Formula × Graph ι

def sumInk (v w : Ink ι) : Option (Ink ι) :=
  if w.1 = v.1 ∧ contractible v.1 then some (v.1,merge v.2 w.2) else none

def combineInk (v w : Ink ι) : Ink ι := (.conj v.1 w.1,fork true v.2 w.2)

def _root_.PWS.LKStar.Units.Structural.Perm.URule.ink (x : Addr) (N : Addr → Option (Ink ι)) :
    URule → Option (Ink ι)
  | .or₀ B => (N (0 :: x)).map (fun v => (disj v.1 B, fork false v.2 empty))
  | .or₁ A => (N (1 :: x)).map (fun v => (disj A v.1, fork false empty v.2))
  | .or₂ => match N (0 :: x), N (1 :: x) with
    | some v, some w => some (disj v.1 w.1, fork false v.2 w.2)
    | _, _ => none
  | .ctr => match N (2 :: x), N (3 :: x) with
    | some v, some w => sumInk v w
    | _, _ => none

def inkAnd (x : Addr) (L R : Addr → Option (Ink ι)) := andV combineInk x L R

def paint : (t : WPT) → (t.Wire → ι) → Addr → Option (Ink ι)
  | .one p, f => oneOp p (top, point (f ()) false)
  | .ax p q a, f => axOp p q (lit a false,point (f ()) false) (lit a true,point (f ()) true)
  | .un r x t, f => unOp r x (r.ink x (paint t f)) (paint t f)
  | .and x p q, f => andOp x (inkAnd x (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr)))
      (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .mix p q, f => mixOp (paint p (f ∘ Sum.inl)) (paint q (f ∘ Sum.inr))
  | .wk x A t, f => addRoot x (A,empty) (paint t f)

lemma fst_sumInk (v w : Ink ι) :
    (sumInk v w).map Prod.fst =
      if w.1 = v.1 ∧ contractible v.1 = true then some v.1 else none := by
  unfold sumInk; split <;> rfl


lemma fst_ink (r : URule) (x : Addr) (N : Addr → Option (Ink ι)) :
    (r.ink x N).map Prod.fst = r.seq x (fun z => (N z).map Prod.fst) := by
  cases r with
  | or₀ B => simp [URule.ink, URule.seq, Option.map_map, Function.comp_def]
  | or₁ A => simp [URule.ink, URule.seq, Option.map_map, Function.comp_def]
  | or₂ =>
    simp only [URule.ink, URule.seq]
    cases N (0 :: x) <;> cases N (1 :: x) <;> rfl
  | ctr =>
    simp only [URule.ink, URule.seq]
    cases N (2 :: x) <;> cases N (3 :: x) <;> simp [fst_sumInk]

lemma fst_inkAnd (x : Addr) (L R : Addr → Option (Ink ι)) :
    (inkAnd x L R).map Prod.fst =
      andSeq x (fun z => (L z).map Prod.fst) (fun z => (R z).map Prod.fst) := by
  simp only [inkAnd, andSeq, andV]
  cases L (0 :: x) <;> cases R (1 :: x) <;> rfl
theorem fst_paint (t : WPT) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.fst = t.concl z := by
  induction t generalizing z with
  | one p => simp only [paint, WPT.concl, oneOp]; split <;> rfl
  | ax p q a => simp only [paint, WPT.concl, map_axOp]
  | un r x t ih =>
    have h : (fun z => (paint t f z).map Prod.fst) = t.concl := funext (ih f)
    simp only [paint, WPT.concl, map_unOp, fst_ink, h]
  | and x t₁ t₂ ih₁ ih₂ =>
    simp only [paint, WPT.concl, map_andOp, fst_inkAnd, ih₁, ih₂]
  | mix t₁ t₂ ih₁ ih₂ =>
    simp only [paint, WPT.concl, map_mixOp, ih₁, ih₂]
  | wk x A t ih =>
    by_cases e : z = x
    · simp [paint,WPT.concl,addRoot,e]
    simp only [paint,WPT.concl,addRoot,ite_eq_right e]
    exact ih f z

lemma paint_eq_none {t : WPT} {f : t.Wire → ι} {z : Addr} :
    paint t f z = none ↔ t.concl z = none := by
  rw [← fst_paint t f z, Option.map_eq_none_iff]
lemma _root_.PWS.LKStar.Units.Structural.Perm.URule.ink_congr (r : URule) {x : Addr} {N N' : Addr → Option (Ink ι)}
    (h : ∀ d ∈ r.digits, N (d :: x) = N' (d :: x)) : r.ink x N = r.ink x N' := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.ink, h]
def PaintEq (t t' : WPT) : Prop :=
  ∃ e : t.Wire ≃ t'.Wire, ∀ (ι : Type) (f : t'.Wire → ι), paint t' f = paint t (f ∘ e)
lemma _root_.PWS.LKStar.Units.Structural.Perm.URule.ink_shift {ι : Type} (r : URule) {x x' : Addr} {N N' : Addr → Option (Ink ι)}
    (h : ∀ d ∈ r.digits, N' (d :: x') = N (d :: x)) : r.ink x' N' = r.ink x N := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.ink, h]
lemma paint_congr {ι : Type} {t : WPT} {f g : t.Wire → ι} (h : ∀ w, f w = g w) :
    paint t f = paint t g := by
  rw [funext h]


lemma snd_ink (r : URule) (x : Addr) (N : Addr → Option (Ink ι))
    (e : r.ink x N ≠ none) :
    (r.ink x N).map Prod.snd = r.graph x (fun z => (N z).map Prod.snd) := by
  cases r with
  | or₀ B => cases k : N (0::x) <;> simp [URule.ink,URule.graph,k]
  | or₁ A => cases k : N (1::x) <;> simp [URule.ink,URule.graph,k]
  | or₂ =>
    cases l : N (0::x) <;> cases k : N (1::x) <;> simp [URule.ink,URule.graph,k,l]
  | ctr =>
    cases l : N (2::x) <;> cases k : N (3::x) <;> simp [URule.ink,URule.graph,k,l] at e ⊢
    unfold sumInk at e ⊢
    split <;> simp_all

lemma snd_inkAnd (x : Addr) (L R : Addr → Option (Ink ι)) :
    (inkAnd x L R).map Prod.snd =
      andV (fork true) x (fun z => (L z).map Prod.snd) (fun z => (R z).map Prod.snd) := by
  simp only [inkAnd,andV]
  cases L (0::x) <;> cases R (1::x) <;> rfl

theorem snd_paint (h : t.WF) (f : t.Wire → ι) (z : Addr) :
    (paint t f z).map Prod.snd = lax t f z := by
  induction t generalizing z with
  | one p => simp only [paint, lax, oneOp]; split <;> rfl
  | ax p q n => simp only [paint,lax,map_axOp]
  | wk x A t ih =>
    by_cases e : z = x
    · simp [paint,lax,addRoot,e]
    simp only [paint,lax,addRoot,ite_eq_right e]
    exact ih h.1 f z
  | un r x t ih =>
    change t.Wire → ι at f
    have eq : (fun z => (paint t f z).map Prod.snd) = lax t f := funext (ih h.1 f)
    have m : r.ink x (paint t f) ≠ none := by
      intro n
      have e := fst_ink r x (paint t f)
      simp only [fst_paint,n,Option.map_none] at e
      exact h.2.1 e.symm
    simp only [paint,lax,map_unOp,snd_ink _ _ _ m,eq]
  | and x p q l r =>
    simp only [paint,lax,map_andOp,snd_inkAnd,l h.1,r h.2.1]
  | mix p q l r => simp only [paint,lax,map_mixOp,l h.1,r h.2.1]

def WPT.readdress (σ : Addr → Addr) : WPT → WPT
  | .one p => .one (σ p)
  | .ax p q a => .ax (σ p) (σ q) a
  | .un r x t => .un r (σ x) (t.readdress σ)
  | .and x t₁ t₂ => .and (σ x) (t₁.readdress σ) (t₂.readdress σ)
  | .mix t₁ t₂ => .mix (t₁.readdress σ) (t₂.readdress σ)
  | .wk x A t => .wk (σ x) A (t.readdress σ)

/-- Readdressing keeps the wires. -/
def WPT.readdressWire (σ : Addr → Addr) : (t : WPT) → (t.readdress σ).Wire ≃ t.Wire
  | .one _ | .ax _ _ _ => Equiv.refl Unit
  | .un _ _ t => WPT.readdressWire σ t
  | .and _ t₁ t₂ => Equiv.sumCongr (WPT.readdressWire σ t₁) (WPT.readdressWire σ t₂)
  | .mix t₁ t₂ => Equiv.sumCongr (WPT.readdressWire σ t₁) (WPT.readdressWire σ t₂)
  | .wk _ _ t => WPT.readdressWire σ t

lemma un_shift_gen {ι : Type} (σ : Addr ≃ Addr) (r : URule) (x : Addr)
    (N : Addr → Option (Ink ι)) (hx : ∀ d, σ (d :: x) = d :: σ x) :
    unOp r (σ x) (r.ink (σ x) (fun w => N (σ.symm w))) (fun w => N (σ.symm w)) =
      fun w => unOp r x (r.ink x N) N (σ.symm w) := by
  rw [r.ink_shift (x := x) (N := N) (fun d _ => by rw [← hx d, Equiv.symm_apply_apply])]
  exact unOp_shift σ r x _ _ hx

lemma and_shift_gen {ι : Type} (σ : Addr ≃ Addr) (x : Addr) (N₁ N₂ : Addr → Option (Ink ι))
    (hx : ∀ d, σ (d :: x) = d :: σ x) :
    andOp (σ x) (inkAnd (σ x) (fun w => N₁ (σ.symm w)) (fun w => N₂ (σ.symm w)))
        (fun w => N₁ (σ.symm w)) (fun w => N₂ (σ.symm w)) =
      fun w => andOp x (inkAnd x N₁ N₂) N₁ N₂ (σ.symm w) := by
  rw [inkAnd, inkAnd, andV_shift (x := x) combineInk (L := N₁) (R := N₂)
    (by rw [← hx, Equiv.symm_apply_apply]) (by rw [← hx, Equiv.symm_apply_apply])]
  exact andOp_shift σ x _ _ _ hx

/-- Readdressing preserves the typed trace. -/
theorem paint_readdress {ι : Type} (σ : Addr ≃ Addr) (t : WPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) :
    paint (t.readdress σ) f =
      fun w => paint t (f ∘ (WPT.readdressWire σ t).symm) (σ.symm w) := by
  induction t with
  | one p =>
    funext w
    simp only [WPT.readdress, paint, oneOp, Equiv.symm_apply_eq]
    split <;> rfl
  | ax p q a =>
    simp only [WPT.readdress, paint]
    exact axOp_shift σ p q _ _
  | un r x t ih =>
    have e := ih (fun y hy => hσ y (.inr hy)) f
    exact (congrArg (fun M => unOp r (σ x) (r.ink (σ x) M) M) e).trans
      (un_shift_gen σ r x _ (hσ x (.inl rfl)))
  | and x t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun y hy => hσ y (.inr (.inl hy))) (f ∘ Sum.inl)
    have e₂ := ih₂ (fun y hy => hσ y (.inr (.inr hy))) (f ∘ Sum.inr)
    exact (congrArg₂ (fun M₁ M₂ => andOp (σ x) (inkAnd (σ x) M₁ M₂) M₁ M₂) e₁ e₂).trans
      (and_shift_gen σ x _ _ (hσ x (.inl rfl)))
  | mix t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun y hy => hσ y (.inl hy)) (f ∘ Sum.inl)
    have e₂ := ih₂ (fun y hy => hσ y (.inr hy)) (f ∘ Sum.inr)
    exact congrArg₂ (fun M₁ M₂ => mixOp M₁ M₂) e₁ e₂
  | wk x A t ih =>
    have e := ih hσ f
    refine (congrArg (addRoot (σ x) (A,empty)) e).trans ?_
    funext z
    simp only [addRoot,← Equiv.symm_apply_eq]
    rfl

lemma concl_readdress (σ : Addr ≃ Addr) (t : WPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) (w : Addr) :
    (t.readdress σ).concl w = t.concl (σ.symm w) := by
  rw [← fst_paint (t.readdress σ) (fun _ => ()) w, paint_readdress σ t hσ,
    fst_paint]
lemma wf_readdress (σ : Addr ≃ Addr) (t : WPT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) :
    (t.readdress σ).WF ↔ t.WF := by
  induction t with
  | one p => rfl
  | ax p q a => exact σ.injective.ne_iff
  | un r x t ih =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc := funext (concl_readdress σ t (fun y hy => hσ y (.inr hy)))
    simp only [WPT.readdress, WPT.WF, ih (fun y hy => hσ y (.inr hy)), hc, Equiv.symm_apply_apply]
    rw [r.seq_shift (x := x) (Γ := t.concl) (fun d _ => by simp only [hx'])]
  | and x t₁ t₂ ih₁ ih₂ =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inr (.inl hy))))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr (.inr hy))))
    simp only [WPT.readdress, WPT.WF, ih₁ (fun y hy => hσ y (.inr (.inl hy))),
      ih₂ (fun y hy => hσ y (.inr (.inr hy))), hc₁, hc₂, hx', Equiv.symm_apply_apply, disj_shift]
  | mix t₁ t₂ ih₁ ih₂ =>
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inl hy)))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr hy)))
    simp only [WPT.readdress, WPT.WF, ih₁ (fun y hy => hσ y (.inl hy)),
      ih₂ (fun y hy => hσ y (.inr hy)), hc₁, hc₂, disj_shift]
  | wk x A t ih =>
    simp only [WPT.readdress,WPT.WF,ih hσ,concl_readdress σ t hσ,Equiv.symm_apply_apply]

def ctrInk (a b : Option (Ink ι)) : Option (Ink ι) :=
  match a, b with
  | some v, some w => sumInk v w
  | _, _ => none

lemma ink_ctr (x : Addr) (N : Addr → Option (Ink ι)) :
    URule.ctr.ink x N = ctrInk (N (2 :: x)) (N (3 :: x)) := rfl

@[simp] lemma ctrInk_none_left (b : Option (Ink ι)) : ctrInk none b = none := rfl

@[simp] lemma ctrInk_none_right (a : Option (Ink ι)) : ctrInk a none = none := by
  cases a <;> rfl

lemma ctrInk_comm (a b : Option (Ink ι)) : ctrInk a b = ctrInk b a := by
  rcases a with _|⟨A,g⟩ <;> rcases b with _|⟨B,k⟩ <;> try rfl
  by_cases n : B = A
  · subst B
    simp [ctrInk,sumInk,merge,add_comm]
  simp [ctrInk,sumInk,n,Ne.symm n]

lemma ctrInk_assoc (a b c : Option (Ink ι)) :
    ctrInk (ctrInk a b) c = ctrInk a (ctrInk b c) := by
  rcases a with _|⟨A,g⟩
  · simp
  rcases b with _|⟨B,k⟩
  · simp
  rcases c with _|⟨C,m⟩
  · simp
  by_cases n : B = A
  · subst B
    by_cases e : C = A
    · subst C
      cases h : contractible A <;> simp [ctrInk,sumInk,h,merge,add_assoc]
    cases h : contractible A <;> simp [ctrInk,sumInk,h,e]
  by_cases e : C = B
  · subst C
    cases h : contractible B <;> simp [ctrInk,sumInk,n,h]
  simp [ctrInk,sumInk,n,e]

lemma PaintEq.concl {t' : WPT} (h : PaintEq t t') : t'.concl = t.concl := by
  obtain ⟨e, he⟩ := h
  funext z
  rw [← fst_paint t' id z, he, fst_paint]

lemma PaintEq.lax_eq (h : PaintEq p q) (hp : p.WF) (hq : q.WF) :
    ∃ e : p.Wire ≃ q.Wire, ∀ (ι : Type) (f : q.Wire → ι), lax q f = lax p (f ∘ e) := by
  obtain ⟨e,l⟩ := h
  refine ⟨e,fun ι f => ?_⟩
  funext z
  rw [← snd_paint hq,← snd_paint hp,l]

end PWS.LKStar.Units.Structural.Weak
end
