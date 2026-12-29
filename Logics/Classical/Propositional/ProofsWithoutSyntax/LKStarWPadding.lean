import ProofsWithoutSyntax.LKStarWBinary

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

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
  | ax => simp [prune,Part.proof]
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
  | .ax x y n => .ax x y n
  | .un r x u => .un r x (strong u)
  | .and x u v => .and x (strong u) (strong v)
  | .mix u v => .mix (strong u) (strong v)

def strongWire : (u : PT) → (strong u).Wire ≃ u.Wire
  | .ax .. => Equiv.refl _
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
  | ax => rfl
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
  | .ax .. => ()
  | .un _ _ u => PTwire u
  | .mix u _ | .and _ u _ => Sum.inl (PTwire u)

theorem hub_nonempty (h : WGood t) : (Hub t.concl (Ilax t) ∅).Nonempty := by
  obtain ⟨j,e,_⟩ := (excise_spec h (ε_core t)).2.2
  exact ⟨j (PTwire _),by rw [← e]; exact ⟨_,rfl⟩⟩
