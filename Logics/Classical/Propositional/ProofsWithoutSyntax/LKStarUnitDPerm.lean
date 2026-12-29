module

public import ProofsWithoutSyntax.LKStarUnitDRecovery

/-!
# G7d. Addressed strong cores for either contraction policy and soundness of the G4 permutations

This is the unit extension of `LKStarPerm`. The generators have exactly the G4 hypotheses.
See `G4_PROOF.md`. Occurrences are named by **addresses**, stored with the last digit first:
the root `i` is `[i]`, and the children of `x` are `d :: x`, with `0`/`1` for the two sides of
a connective and `2`/`3` for the two inputs of a contraction. A proof tree `PT` records the
principal address of each rule. Sequents are partial maps `Addr → Option Formula`, so there
are no exchange steps and no permutations of lists.

* `PT.concl`, `PT.WF`, `Proves` — conclusions, well-formedness, and the incomparability
  invariant on conclusions.
* `annotate`, `EN`, `I` — expansion nets and combinatorial proofs, with `I_eq_E_EN` and the
  transferred G3, `cpIso_iff_netIso`.
* `Step`, `PermEq` — the 24 permutation families of `LKSTAR.md`, closed under contexts, with
  `Step.proves_iff` and `permEq_netIso`.
* Facts (A)–(C) of `G4_PROOF.md`: `exists_unique_root`, `annotate_mix_left` etc., and the
  `premise_*` lemmas.
* `erase` — from `Deriv` (with exchanges) to `PT`, preserving `EN` and `I`.
-/

@[expose] public section

namespace PWS.LKStar.Units.Structural.Perm

open PWS.LKStar.Units.Formula

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

/-! ## Addresses and proof trees -/

/-- Addresses, last digit first. `x <:+ y` means that `y` lies below (or at) `x`. -/
abbrev Addr := List ℕ

/-- The unary rules. `or₀ B` and `or₁ A` record the missing disjunct. -/
inductive URule where
  | or₀ (B : Formula)
  | or₁ (A : Formula)
  | or₂
  | ctr
  deriving DecidableEq

/-- The digits of the inputs of a unary rule. -/
def URule.digits : URule → List ℕ
  | .or₀ _ => [0]
  | .or₁ _ => [1]
  | .or₂ => [0, 1]
  | .ctr => [2, 3]

/-- Proof trees with principal addresses. `ax p q a` proves `a` at `p` and `¬a` at `q`. -/
inductive PT where
  | one (p : Addr)
  | ax (pos neg : Addr) (a : ℕ)
  | un (r : URule) (x : Addr) (t : PT)
  | and (x : Addr) (l r : PT)
  | mix (l r : PT)

/-! ## Forests over addresses

The same operations build sequents (`α = Formula`), nets and combinatorial proofs. -/

section Forest

variable {α β : Type}

/-- The only root of a truth axiom. -/
def oneOp (p : Addr) (u : α) : Addr → Option α :=
  fun z => if z = p then some u else none

/-- An axiom's two occurrences. -/
def axOp (p q : Addr) (u v : α) : Addr → Option α :=
  fun z => if z = p then some u else if z = q then some v else none

/-- A unary rule at `x`: write `v` at `x` and delete the inputs. -/
def unOp (r : URule) (x : Addr) (v : Option α) (N : Addr → Option α) : Addr → Option α :=
  fun z => if z = x then v else if z ∈ r.digits.map (· :: x) then none else N z

/-- A conjunction at `x`: write `v` at `x`, delete both inputs, and join the contexts. -/
def andOp (x : Addr) (v : Option α) (L R : Addr → Option α) : Addr → Option α :=
  fun z => if z = x then v else if z = 0 :: x then none else if z = 1 :: x then none
    else (L z).or (R z)

/-- Mix: join the two forests. -/
def mixOp (L R : Addr → Option α) : Addr → Option α := fun z => (L z).or (R z)

/-- Disjoint domains. -/
def Disj (N : Addr → Option α) (M : Addr → Option β) : Prop := ∀ z, N z = none ∨ M z = none

/-- Pairwise incomparable domain. -/
def Incomp (N : Addr → Option α) : Prop :=
  ∀ y z, N y ≠ none → N z ≠ none → y <:+ z → y = z

lemma map_axOp (g : α → β) (p q : Addr) (u v : α) (z : Addr) :
    (axOp p q u v z).map g = axOp p q (g u) (g v) z := by
  unfold axOp; split_ifs <;> rfl

lemma map_unOp (g : α → β) (r : URule) (x : Addr) (v : Option α) (N : Addr → Option α)
    (z : Addr) : (unOp r x v N z).map g = unOp r x (v.map g) (fun z => (N z).map g) z := by
  unfold unOp; split_ifs <;> rfl

lemma map_andOp (g : α → β) (x : Addr) (v : Option α) (L R : Addr → Option α) (z : Addr) :
    (andOp x v L R z).map g = andOp x (v.map g) (fun z => (L z).map g) (fun z => (R z).map g) z := by
  unfold andOp; split_ifs
  · rfl
  · rfl
  · rfl
  · cases h : L z <;> simp [h]

lemma map_mixOp (g : α → β) (L R : Addr → Option α) (z : Addr) :
    (mixOp L R z).map g = mixOp (fun z => (L z).map g) (fun z => (R z).map g) z := by
  unfold mixOp; cases h : L z <;> simp [h]

end Forest

/-! ## Sequents, well-formedness and the invariant -/

/-- Sequents: a formula at finitely many addresses. -/
abbrev ASeq := Addr → Option Formula

/-- Both policies admit atomic and tensor contraction. -/
def contractible : Formula → Bool
  | .lit _ _ => true
  | .conj _ _ => true
  | .top | .bot => pol.wide
  | .disj _ _ => false

/-- The formula a unary rule writes at `x`, read off its inputs. -/
def URule.seq (x : Addr) (Γ : ASeq) : URule → Option Formula
  | .or₀ B => (Γ (0 :: x)).map (fun A => disj A B)
  | .or₁ A => (Γ (1 :: x)).map (fun B => disj A B)
  | .or₂ => match Γ (0 :: x), Γ (1 :: x) with
    | some A, some B => some (disj A B)
    | _, _ => none
  | .ctr => match Γ (2 :: x), Γ (3 :: x) with
    | some A, some B => if B = A ∧ contractible A = true then some A else none
    | _, _ => none

/-- The value written by a conjunction at `x`, combining its two inputs with `c`. -/
def andV {α : Type} (c : α → α → α) (x : Addr) (L R : Addr → Option α) : Option α :=
  match L (0 :: x), R (1 :: x) with
  | some v, some w => some (c v w)
  | _, _ => none

/-- The formula written by a conjunction at `x`. -/
def andSeq (x : Addr) (Γ Δ : ASeq) : Option Formula := andV conj x Γ Δ

/-- The conclusion of a proof tree. -/
def PT.concl : PT → ASeq
  | .one p => oneOp p top
  | .ax p q a => axOp p q (lit a false) (lit a true)
  | .un r x t => unOp r x (r.seq x t.concl) t.concl
  | .and x t₁ t₂ => andOp x (andSeq x t₁.concl t₂.concl) t₁.concl t₂.concl
  | .mix t₁ t₂ => mixOp t₁.concl t₂.concl

/-- Well-formedness: inputs present, new addresses fresh, binary contexts disjoint. -/
def PT.WF : PT → Prop
  | .one _ => True
  | .ax p q _ => p ≠ q
  | .un r x t => t.WF ∧ r.seq x t.concl ≠ none ∧ t.concl x = none
  | .and x t₁ t₂ => t₁.WF ∧ t₂.WF ∧ t₁.concl (0 :: x) ≠ none ∧ t₂.concl (1 :: x) ≠ none ∧
      t₁.concl x = none ∧ t₂.concl x = none ∧ Disj t₁.concl t₂.concl
  | .mix t₁ t₂ => t₁.WF ∧ t₂.WF ∧ Disj t₁.concl t₂.concl

/-- A derivation of `Γ`: a well-formed tree with conclusion `Γ`, whose addresses are pairwise
incomparable. Incomparability then holds at every node (`Good.un` etc.). -/
def Proves (t : PT) (Γ : ASeq) : Prop := t.WF ∧ t.concl = Γ ∧ Incomp Γ

/-- Well-formed with incomparable conclusion. -/
def Good (t : PT) : Prop := t.WF ∧ Incomp t.concl

/-! ## Wires and expansion nets -/

/-- One wire per axiom, tagged by the premise of origin at binary rules. -/
def PT.Wire : PT → Type
  | .one _ => Unit
  | .ax .. => Unit
  | .un _ _ t => t.Wire
  | .and _ t₁ t₂ => t₁.Wire ⊕ t₂.Wire
  | .mix t₁ t₂ => t₁.Wire ⊕ t₂.Wire

/-- A typed expansion tree with its formula. -/
abbrev Val (ι : Type) := Σ A : Formula, Tree ι A

variable {ι κ μ : Type}

def Val.rename (g : ι → κ) (v : Val ι) : Val κ := ⟨v.1, Tree.rename g v.1 v.2⟩

/-- The sum of two witnesses of a contractible formula. -/
def plusTree : (A : Formula) → Tree ι A → Tree ι A → Option (Tree ι A)
  | .lit _ _, x, y => some (Expansion.plus x y)
  | .conj _ _, x, y => some (Expansion.plus x y)
  | .top, x, y => if pol.wide then some (Expansion.plus x y) else none
  | .bot, _, _ => none
  | .disj _ _, _, _ => none

def ctrVal (v w : Val ι) : Option (Val ι) :=
  if h : w.1 = v.1 then (plusTree v.1 v.2 (h ▸ w.2)).map (Sigma.mk v.1) else none

def andVal (v w : Val ι) : Val ι :=
  ⟨conj v.1 w.1, (Expansion.one (v.2, w.2) : Expansion (Tree ι v.1 × Tree ι w.1))⟩

/-- The tree a unary rule writes at `x` (Fig. 8). -/
def URule.net (x : Addr) (N : Addr → Option (Val ι)) : URule → Option (Val ι)
  | .or₀ B => (N (0 :: x)).map
      (fun (v : Val ι) => ⟨disj v.1 B, (OrTree.left v.2 : OrTree (Tree ι v.1) (Tree ι B))⟩)
  | .or₁ A => (N (1 :: x)).map
      (fun (v : Val ι) => ⟨disj A v.1, (OrTree.right v.2 : OrTree (Tree ι A) (Tree ι v.1))⟩)
  | .or₂ => match N (0 :: x), N (1 :: x) with
    | some v, some w => some ⟨disj v.1 w.1, (OrTree.both v.2 w.2 : OrTree (Tree ι v.1) (Tree ι w.1))⟩
    | _, _ => none
  | .ctr => match N (2 :: x), N (3 :: x) with
    | some v, some w => ctrVal v w
    | _, _ => none

def andNet (x : Addr) (L R : Addr → Option (Val ι)) : Option (Val ι) := andV andVal x L R

/-- The annotated calculus (McKinley Fig. 8), with an arbitrary labelling of the axioms. -/
def annotate : (t : PT) → (t.Wire → ι) → Addr → Option (Val ι)
  | .one p, f => oneOp p ⟨top, Expansion.one (f ())⟩
  | .ax p q a, f => axOp p q ⟨lit a false, (Expansion.one (f ()) : Expansion ι)⟩
      ⟨lit a true, (Expansion.one (f ()) : Expansion ι)⟩
  | .un r x t, f => unOp r x (r.net x (annotate t f)) (annotate t f)
  | .and x t₁ t₂, f => andOp x (andNet x (annotate t₁ (f ∘ Sum.inl)) (annotate t₂ (f ∘ Sum.inr)))
      (annotate t₁ (f ∘ Sum.inl)) (annotate t₂ (f ∘ Sum.inr))
  | .mix t₁ t₂, f => mixOp (annotate t₁ (f ∘ Sum.inl)) (annotate t₂ (f ∘ Sum.inr))

/-- The expansion net of a proof tree. -/
def EN (t : PT) : Addr → Option (Val t.Wire) := annotate t id

/-! ### Typing and naturality -/

lemma fst_ctrVal (v w : Val ι) :
    (ctrVal v w).map Sigma.fst =
      if w.1 = v.1 ∧ contractible v.1 = true then some v.1 else none := by
  obtain ⟨A, s⟩ := v
  obtain ⟨B, s'⟩ := w
  by_cases h : B = A
  · subst h
    revert s s'
    cases B <;> intro s s' <;> first | exact Empty.elim s | cases w : pol.wide <;> simp [ctrVal, plusTree, contractible, w] <;> exact ⟨_,rfl⟩
  · simp [ctrVal, h]

lemma fst_net (r : URule) (x : Addr) (N : Addr → Option (Val ι)) :
    (r.net x N).map Sigma.fst = r.seq x (fun z => (N z).map Sigma.fst) := by
  cases r with
  | or₀ B => simp [URule.net, URule.seq, Option.map_map, Function.comp_def]
  | or₁ A => simp [URule.net, URule.seq, Option.map_map, Function.comp_def]
  | or₂ =>
    simp only [URule.net, URule.seq]
    cases N (0 :: x) <;> cases N (1 :: x) <;> rfl
  | ctr =>
    simp only [URule.net, URule.seq]
    cases N (2 :: x) <;> cases N (3 :: x) <;> simp [fst_ctrVal]

lemma fst_andNet (x : Addr) (L R : Addr → Option (Val ι)) :
    (andNet x L R).map Sigma.fst =
      andSeq x (fun z => (L z).map Sigma.fst) (fun z => (R z).map Sigma.fst) := by
  simp only [andNet, andSeq, andV]
  cases L (0 :: x) <;> cases R (1 :: x) <;> rfl

/-- **Typing.** The net of any tree has the formulas of its conclusion, whatever the labels. -/
theorem fst_annotate (t : PT) (f : t.Wire → ι) (z : Addr) :
    (annotate t f z).map Sigma.fst = t.concl z := by
  induction t generalizing z with
  | one p => simp [annotate, PT.concl, oneOp]
  | ax p q a => simp only [annotate, PT.concl, map_axOp]
  | un r x t ih =>
    have h : (fun z => (annotate t f z).map Sigma.fst) = t.concl := funext (ih f)
    simp only [annotate, PT.concl, map_unOp, fst_net, h]
  | and x t₁ t₂ ih₁ ih₂ =>
    simp only [annotate, PT.concl, map_andOp, fst_andNet, ih₁, ih₂]
  | mix t₁ t₂ ih₁ ih₂ =>
    simp only [annotate, PT.concl, map_mixOp, ih₁, ih₂]

lemma annotate_eq_none {t : PT} {f : t.Wire → ι} {z : Addr} :
    annotate t f z = none ↔ t.concl z = none := by
  rw [← fst_annotate t f z, Option.map_eq_none_iff]

lemma Expansion.map_plus {α β : Type} (g : α → β) (s t : Expansion α) :
    (s.plus t).map g = (s.map g).plus (t.map g) := by
  simp [Expansion.map, Expansion.plus, Multiset.map_add]

lemma rename_plusTree (g : ι → κ) (A : Formula) (x y : Tree ι A) :
    (plusTree A x y).map (Tree.rename g A) =
      plusTree A (Tree.rename g A x) (Tree.rename g A y) := by
  cases A with
  | lit a b => exact congrArg some (Expansion.map_plus g x y)
  | conj A B => exact congrArg some (Expansion.map_plus _ x y)
  | top =>
    cases w : pol.wide <;> simp only [plusTree, w, ↓reduceIte, Bool.false_eq_true]
    · rfl
    · exact congrArg some (Expansion.map_plus g x y)
  | bot => rfl
  | disj A B => rfl

lemma rename_ctrVal (g : ι → κ) (v w : Val ι) :
    (ctrVal v w).map (Val.rename g) = ctrVal (v.rename g) (w.rename g) := by
  obtain ⟨A, s⟩ := v
  obtain ⟨B, s'⟩ := w
  unfold ctrVal
  by_cases h : B = A
  · subst h
    simp only [Val.rename, dite_true, Option.map_map]
    rw [← rename_plusTree]
    simp [Function.comp_def, Val.rename]
  · simp [Val.rename, h]

lemma rename_net (g : ι → κ) (r : URule) (x : Addr) (N : Addr → Option (Val ι)) :
    (r.net x N).map (Val.rename g) = r.net x (fun z => (N z).map (Val.rename g)) := by
  cases r with
  | or₀ B =>
    simp only [URule.net, Option.map_map]
    cases N (0 :: x) <;> rfl
  | or₁ A =>
    simp only [URule.net, Option.map_map]
    cases N (1 :: x) <;> rfl
  | or₂ =>
    simp only [URule.net]
    cases N (0 :: x) <;> cases N (1 :: x) <;> rfl
  | ctr =>
    simp only [URule.net]
    cases N (2 :: x) <;> cases N (3 :: x) <;> simp [rename_ctrVal]

lemma rename_andNet (g : ι → κ) (x : Addr) (L R : Addr → Option (Val ι)) :
    (andNet x L R).map (Val.rename g) =
      andNet x (fun z => (L z).map (Val.rename g)) (fun z => (R z).map (Val.rename g)) := by
  simp only [andNet, andV]
  cases L (0 :: x) <;> cases R (1 :: x) <;> rfl

/-- **Naturality.** Relabelling the axioms renames the net. -/
theorem annotate_comp (t : PT) (f : t.Wire → ι) (g : ι → κ) (z : Addr) :
    annotate t (g ∘ f) z = (annotate t f z).map (Val.rename g) := by
  induction t generalizing z with
  | one p =>
    simp only [annotate, oneOp]; split <;> rfl
  | ax p q a =>
    simp only [annotate, map_axOp]
    rfl
  | un r x t ih =>
    have h : (fun z => annotate t (g ∘ f) z) = fun z => (annotate t f z).map (Val.rename g) :=
      funext (ih f)
    simp only [annotate, map_unOp, rename_net]
    simp only [← h]
    rfl
  | and x t₁ t₂ ih₁ ih₂ =>
    have e₁ : annotate t₁ ((g ∘ f) ∘ Sum.inl) =
        fun z => (annotate t₁ (f ∘ Sum.inl) z).map (Val.rename g) := funext (ih₁ (f ∘ Sum.inl))
    have e₂ : annotate t₂ ((g ∘ f) ∘ Sum.inr) =
        fun z => (annotate t₂ (f ∘ Sum.inr) z).map (Val.rename g) := funext (ih₂ (f ∘ Sum.inr))
    simp only [annotate, e₁, e₂, map_andOp, rename_andNet]
  | mix t₁ t₂ ih₁ ih₂ =>
    have e₁ : annotate t₁ ((g ∘ f) ∘ Sum.inl) =
        fun z => (annotate t₁ (f ∘ Sum.inl) z).map (Val.rename g) := funext (ih₁ (f ∘ Sum.inl))
    have e₂ : annotate t₂ ((g ∘ f) ∘ Sum.inr) =
        fun z => (annotate t₂ (f ∘ Sum.inr) z).map (Val.rename g) := funext (ih₂ (f ∘ Sum.inr))
    simp only [annotate, e₁, e₂, map_mixOp]


/-! ## Incomparability and fact (A) -/

section Incomp

variable {α : Type}

lemma mem_inputs {r : URule} {x z : Addr} :
    z ∈ r.digits.map (· :: x) ↔ ∃ d ∈ r.digits, z = d :: x := by
  simp only [List.mem_map]
  exact ⟨fun ⟨d, hd, h⟩ => ⟨d, hd, h.symm⟩, fun ⟨d, hd, h⟩ => ⟨d, hd, h.symm⟩⟩

lemma suffix_of_cons_suffix {d : ℕ} {x z : Addr} (h : d :: x <:+ z) : x <:+ z :=
  (List.suffix_cons d x).trans h

lemma not_cons_suffix_self (d : ℕ) (x : Addr) : ¬ d :: x <:+ x := fun h => by
  have := h.length_le
  simp at this
  omega

lemma suffix_antisymm {x y : Addr} (h₁ : x <:+ y) (h₂ : y <:+ x) : x = y :=
  h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le)

/-- Below an occurrence of an incomparable forest there is nothing else. -/
lemma Incomp.eq_none_below {N : Addr → Option α} (h : Incomp N) {y z : Addr}
    (hy : N y ≠ none) (hyz : y <:+ z) (hne : z ≠ y) : N z = none := by
  by_contra hz
  exact hne (h y z hy hz hyz).symm

lemma incomp_of_unOp {r : URule} {x : Addr} {v : Option α} {N : Addr → Option α}
    (h : Incomp (unOp r x v N)) (hv : v ≠ none) (hx : N x = none) : Incomp N := by
  have side : ∀ z, N z ≠ none → z ∉ r.digits.map (· :: x) → unOp r x v N z ≠ none := by
    intro z hz hin
    have : z ≠ x := fun e => hz (e ▸ hx)
    simpa [unOp, this, hin] using hz
  have hxv : unOp r x v N x ≠ none := by simpa [unOp] using hv
  intro y z hy hz hyz
  by_cases hyi : y ∈ r.digits.map (· :: x) <;> by_cases hzi : z ∈ r.digits.map (· :: x)
  · obtain ⟨d, -, rfl⟩ := mem_inputs.mp hyi
    obtain ⟨e, -, rfl⟩ := mem_inputs.mp hzi
    exact hyz.eq_of_length (by simp)
  · obtain ⟨d, -, rfl⟩ := mem_inputs.mp hyi
    have hzx : z ≠ x := fun e => hz (e ▸ hx)
    exact absurd (h x z hxv (side z hz hzi) (suffix_of_cons_suffix hyz)) (Ne.symm hzx)
  · obtain ⟨e, -, rfl⟩ := mem_inputs.mp hzi
    have hyx : y ≠ x := fun e => hy (e ▸ hx)
    rcases List.suffix_cons_iff.mp hyz with rfl | hyx'
    · exact absurd hzi hyi
    · exact absurd (h y x (side y hy hyi) hxv hyx') hyx
  · exact h y z (side y hy hyi) (side z hz hzi) hyz

lemma incomp_of_andOp {x : Addr} {v : Option α} {L R : Addr → Option α}
    (h : Incomp (andOp x v L R)) (hv : v ≠ none) (hL : L (0 :: x) ≠ none)
    (hR : R (1 :: x) ≠ none) (hLx : L x = none) (hRx : R x = none) (hd : Disj L R) :
    Incomp L ∧ Incomp R := by
  have hxv : andOp x v L R x ≠ none := by simpa [andOp] using hv
  have hL1 : L (1 :: x) = none := (hd _).resolve_right hR
  have hR0 : R (0 :: x) = none := (hd _).resolve_left hL
  have side : ∀ z, (L z ≠ none ∨ R z ≠ none) → z ≠ 0 :: x → z ≠ 1 :: x →
      andOp x v L R z ≠ none := by
    intro z hz h0 h1
    have hzx : z ≠ x := fun e => by subst e; simp_all
    simp only [andOp, hzx, h0, h1, ite_false, ne_eq, Option.or_eq_none_iff, not_and]
    rcases hz with hz | hz
    · exact fun e => absurd e hz
    · exact fun _ => hz
  have one : ∀ (M : Addr → Option α) (c : ℕ), (∀ z, M z ≠ none → L z ≠ none ∨ R z ≠ none) →
      M x = none → M (c :: x) ≠ none → (∀ c', c' ≠ c → M (c' :: x) = none ∨ c' ∉ [0, 1]) →
      Incomp M := by
    intro M c hM hMx hMc hM' y z hy hz hyz
    have hyx : y ≠ x := fun e => hy (e ▸ hMx)
    have hzx : z ≠ x := fun e => hz (e ▸ hMx)
    have nonin : ∀ w, M w ≠ none → w ≠ c :: x → w ≠ 0 :: x ∧ w ≠ 1 :: x := by
      intro w hw hwc
      constructor <;> rintro rfl
      · rcases hM' 0 (fun e => hwc (by rw [e])) with h' | h'
        · exact hw h'
        · simp at h'
      · rcases hM' 1 (fun e => hwc (by rw [e])) with h' | h'
        · exact hw h'
        · simp at h'
    by_cases hyc : y = c :: x <;> by_cases hzc : z = c :: x
    · rw [hyc, hzc]
    · subst hyc
      have := nonin z hz hzc
      exact absurd (h x z hxv (side z (hM z hz) this.1 this.2) (suffix_of_cons_suffix hyz))
        (Ne.symm hzx)
    · subst hzc
      have := nonin y hy hyc
      rcases List.suffix_cons_iff.mp hyz with rfl | hyx'
      · exact absurd rfl hyc
      · exact absurd (h y x (side y (hM y hy) this.1 this.2) hxv hyx') hyx
    · have hy' := nonin y hy hyc
      have hz' := nonin z hz hzc
      exact h y z (side y (hM y hy) hy'.1 hy'.2) (side z (hM z hz) hz'.1 hz'.2) hyz
  refine ⟨one L 0 (fun z hz => .inl hz) hLx hL ?_, one R 1 (fun z hz => .inr hz) hRx hR ?_⟩
  · intro c' hc'
    by_cases h1 : c' = 1
    · subst h1; exact .inl hL1
    · exact .inr (by simp [hc', h1])
  · intro c' hc'
    by_cases h0 : c' = 0
    · subst h0; exact .inl hR0
    · exact .inr (by simp [hc', h0])

lemma incomp_of_mixOp {L R : Addr → Option α} (h : Incomp (mixOp L R)) :
    Incomp L ∧ Incomp R := by
  constructor
  · intro y z hy hz hyz
    exact h y z (by simp [mixOp, hy]) (by simp [mixOp, hz]) hyz
  · intro y z hy hz hyz
    refine h y z ?_ ?_ hyz
    · simp only [mixOp, ne_eq, Option.or_eq_none_iff, not_and]; exact fun _ => hy
    · simp only [mixOp, ne_eq, Option.or_eq_none_iff, not_and]; exact fun _ => hz

end Incomp

lemma Good.un {r : URule} {x : Addr} {t : PT} (h : Good (.un r x t)) : Good t :=
  ⟨h.1.1, incomp_of_unOp h.2 h.1.2.1 h.1.2.2⟩

lemma andSeq_ne_none {x : Addr} {t₁ t₂ : PT} (h₁ : t₁.concl (0 :: x) ≠ none)
    (h₂ : t₂.concl (1 :: x) ≠ none) : andSeq x t₁.concl t₂.concl ≠ none := by
  unfold andSeq andV
  cases e₁ : t₁.concl (0 :: x) <;> cases e₂ : t₂.concl (1 :: x) <;> simp_all

lemma Good.and {x : Addr} {t₁ t₂ : PT} (h : Good (.and x t₁ t₂)) : Good t₁ ∧ Good t₂ := by
  obtain ⟨⟨w₁, w₂, h₀, h₁, hx₁, hx₂, hd⟩, hi⟩ := h
  have := incomp_of_andOp hi (andSeq_ne_none h₀ h₁) h₀ h₁ hx₁ hx₂ hd
  exact ⟨⟨w₁, this.1⟩, ⟨w₂, this.2⟩⟩

lemma Good.mix {t₁ t₂ : PT} (h : Good (.mix t₁ t₂)) : Good t₁ ∧ Good t₂ := by
  have := incomp_of_mixOp h.2
  exact ⟨⟨h.1.1, this.1⟩, ⟨h.1.2.1, this.2⟩⟩

/-- Every address created in a tree: axiom ends and rule outputs. These are exactly the
addresses of the sequents of the derivation. -/
def PT.Occurs : PT → Addr → Prop
  | .one p, z => z = p
  | .ax p q _, z => z = p ∨ z = q
  | .un _ x t, z => z = x ∨ t.Occurs z
  | .and x t₁ t₂, z => z = x ∨ t₁.Occurs z ∨ t₂.Occurs z
  | .mix t₁ t₂, z => t₁.Occurs z ∨ t₂.Occurs z

/-- The principal addresses of the unary rules and conjunctions of a tree. -/
def PT.Principals : PT → Addr → Prop
  | .one _, _ => False
  | .ax .., _ => False
  | .un _ x t, z => z = x ∨ t.Principals z
  | .and x t₁ t₂, z => z = x ∨ t₁.Principals z ∨ t₂.Principals z
  | .mix t₁ t₂, z => t₁.Principals z ∨ t₂.Principals z

lemma PT.occurs_of_principals {t : PT} {z : Addr} (h : t.Principals z) : t.Occurs z := by
  induction t with
  | one => exact h.elim
  | ax => exact h.elim
  | un r x t ih => exact h.imp id ih
  | and x t₁ t₂ ih₁ ih₂ => exact h.imp id (Or.imp ih₁ ih₂)
  | mix t₁ t₂ ih₁ ih₂ => exact h.imp ih₁ ih₂

lemma concl_un_ne_none_of {r : URule} {x z : Addr} {t : PT} (h : t.concl z ≠ none)
    (hz : z ∉ r.digits.map (· :: x)) (hx : t.concl x = none) : (PT.un r x t).concl z ≠ none := by
  have : z ≠ x := fun e => h (e ▸ hx)
  simpa [PT.concl, unOp, this, hz] using h

/-- Every created address lies below some occurrence of the conclusion. -/
lemma PT.exists_root {t : PT} (hw : t.WF) {z : Addr} (hz : t.Occurs z) :
    ∃ y, t.concl y ≠ none ∧ y <:+ z := by
  induction t generalizing z with
  | one p =>
    exact ⟨p, by simp [PT.concl, oneOp], by rw [show z = p from hz]⟩
  | ax p q a =>
    rcases hz with rfl | rfl
    · exact ⟨z, by simp [PT.concl, axOp], List.suffix_refl _⟩
    · refine ⟨z, ?_, List.suffix_refl _⟩
      by_cases h : z = p <;> simp [PT.concl, axOp, h]
  | un r x t ih =>
    obtain ⟨wt, hs, hx⟩ := hw
    have hxx : (PT.un r x t).concl x ≠ none := by simpa [PT.concl, unOp] using hs
    rcases hz with rfl | hz
    · exact ⟨z, hxx, List.suffix_refl _⟩
    obtain ⟨y, hy, hyz⟩ := ih wt hz
    by_cases hin : y ∈ r.digits.map (· :: x)
    · obtain ⟨d, -, rfl⟩ := mem_inputs.mp hin
      exact ⟨x, hxx, suffix_of_cons_suffix hyz⟩
    · exact ⟨y, concl_un_ne_none_of hy hin hx, hyz⟩
  | and x t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, h₀, h₁, hx₁, hx₂, hd⟩ := hw
    have hxx : (PT.and x t₁ t₂).concl x ≠ none := by
      simpa [PT.concl, andOp] using andSeq_ne_none h₀ h₁
    have lift : ∀ y, (t₁.concl y ≠ none ∨ t₂.concl y ≠ none) → y <:+ z →
        ∃ y, (PT.and x t₁ t₂).concl y ≠ none ∧ y <:+ z := by
      intro y hy hyz
      by_cases h0 : y = 0 :: x
      · exact ⟨x, hxx, suffix_of_cons_suffix (h0 ▸ hyz)⟩
      by_cases h1 : y = 1 :: x
      · exact ⟨x, hxx, suffix_of_cons_suffix (h1 ▸ hyz)⟩
      have hyx : y ≠ x := by rintro rfl; simp_all
      refine ⟨y, ?_, hyz⟩
      simp only [PT.concl, andOp, hyx, h0, h1, ite_false, ne_eq,
        Option.or_eq_none_iff, not_and]
      rcases hy with hy | hy
      · exact fun e => absurd e hy
      · exact fun _ => hy
    rcases hz with rfl | hz | hz
    · exact ⟨z, hxx, List.suffix_refl _⟩
    · obtain ⟨y, hy, hyz⟩ := ih₁ w₁ hz; exact lift y (.inl hy) hyz
    · obtain ⟨y, hy, hyz⟩ := ih₂ w₂ hz; exact lift y (.inr hy) hyz
  | mix t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, hd⟩ := hw
    have lift : ∀ y, (t₁.concl y ≠ none ∨ t₂.concl y ≠ none) → (PT.mix t₁ t₂).concl y ≠ none := by
      intro y hy
      simp only [PT.concl, mixOp, ne_eq, Option.or_eq_none_iff, not_and]
      rcases hy with hy | hy
      · exact fun e => absurd e hy
      · exact fun _ => hy
    rcases hz with hz | hz
    · obtain ⟨y, hy, hyz⟩ := ih₁ w₁ hz; exact ⟨y, lift y (.inl hy), hyz⟩
    · obtain ⟨y, hy, hyz⟩ := ih₂ w₂ hz; exact ⟨y, lift y (.inr hy), hyz⟩

/-- **Fact (A).** In a derivation with incomparable conclusion, every address of every
sequent has exactly one root: an occurrence of the conclusion above or at it. -/
theorem exists_unique_root {t : PT} {Γ : ASeq} (h : Proves t Γ) {z : Addr} (hz : t.Occurs z) :
    ∃! y, Γ y ≠ none ∧ y <:+ z := by
  obtain ⟨hw, rfl, hi⟩ := h
  obtain ⟨y, hy, hyz⟩ := PT.exists_root hw hz
  refine ⟨y, ⟨hy, hyz⟩, fun y' ⟨hy', hyz'⟩ => ?_⟩
  rcases List.suffix_or_suffix_of_suffix hyz' hyz with h' | h'
  · exact hi y' y hy' hy h'
  · exact (hi y y' hy hy' h').symm

/-- An address created in a good tree that lies above an occurrence of its conclusion is
that occurrence. -/
lemma Good.eq_of_occurs {t : PT} (h : Good t) {w y : Addr} (hw : t.concl w ≠ none)
    (hy : t.Occurs y) (hyw : y <:+ w) : y = w := by
  obtain ⟨c, hc, hcy⟩ := PT.exists_root h.1 hy
  have := h.2 c w hc hw (hcy.trans hyw)
  subst this
  exact suffix_antisymm hyw hcy

/-- No rule of the premise of a contraction at `x` acts at or above `x`. -/
lemma Good.not_principal_above {r : URule} {x : Addr} {t : PT} (h : Good (.un r x t))
    {d : ℕ} (hd : d ∈ r.digits) {y : Addr} (hy : t.Principals y) : ¬ y <:+ x := by
  intro hyx
  have hg := h.un
  have hin : t.concl (d :: x) ≠ none := by
    obtain ⟨-, hs, -⟩ := h.1
    revert hs
    cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd <;>
      rcases hd with rfl | rfl <;> simp only [URule.seq] <;> intro hs e <;> simp [e] at hs
  have := hg.eq_of_occurs hin (PT.occurs_of_principals hy) (hyx.trans (List.suffix_cons d x))
  subst this
  exact not_cons_suffix_self d x hyx


/-! ## Algebra of forest operations

Each permutation rearranges these operations. The lemmas are generic in the values, so they
apply to conclusions and to nets alike. -/

/-- Two addresses are independent: neither lies below the other. -/
def Indep (x y : Addr) : Prop := ¬ x <:+ y ∧ ¬ y <:+ x

section Algebra

variable {α : Type} {x y z : Addr} {r s : URule}

lemma Indep.symm (h : Indep x y) : Indep y x := ⟨h.2, h.1⟩

lemma Indep.ne (h : Indep x y) : x ≠ y := fun e => h.1 (e ▸ List.suffix_refl x)

lemma Indep.cons_ne (h : Indep x y) (d : ℕ) : d :: x ≠ y := fun e =>
  h.1 (e ▸ List.suffix_cons d x)

lemma Indep.ne_cons (h : Indep x y) (d : ℕ) : x ≠ d :: y := fun e => (h.symm.cons_ne d) e.symm

lemma Indep.cons_ne_cons (h : Indep x y) (d e : ℕ) : d :: x ≠ e :: y := fun h' =>
  h.ne (List.cons.inj h').2

lemma Indep.not_mem_inputs (h : Indep x y) (s : URule) : x ∉ s.digits.map (· :: y) := by
  rw [mem_inputs]; rintro ⟨d, -, e⟩; exact h.ne_cons d e

lemma Indep.input_not_mem (h : Indep x y) (hz : z ∈ r.digits.map (· :: x)) :
    z ∉ s.digits.map (· :: y) := by
  obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
  rw [mem_inputs]; rintro ⟨e, -, h'⟩; exact h.cons_ne_cons d e h'

lemma cons_ne_self (d : ℕ) (x : Addr) : d :: x ≠ x := fun e => by
  have := congrArg List.length e
  simp at this

lemma Indep.cons_not_mem_inputs (h : Indep x y) (d : ℕ) : d :: x ∉ s.digits.map (· :: y) := by
  rw [mem_inputs]; rintro ⟨e, -, h'⟩; exact h.cons_ne_cons d e h'

lemma ne_of_mem_inputs (hz : z ∈ r.digits.map (· :: x)) : z ≠ x := by
  obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
  exact cons_ne_self d x

@[simp] lemma unOp_self (v : Option α) (N : Addr → Option α) : unOp r x v N x = v := by
  simp [unOp]

lemma unOp_input (v : Option α) (N : Addr → Option α) (hz : z ∈ r.digits.map (· :: x)) :
    unOp r x v N z = none := by
  simp [unOp, ne_of_mem_inputs hz, hz]

lemma unOp_of_ne (v : Option α) (N : Addr → Option α) (hx : z ≠ x)
    (hz : z ∉ r.digits.map (· :: x)) : unOp r x v N z = N z := by
  simp [unOp, hx, hz]

@[simp] lemma andOp_self (v : Option α) (L R : Addr → Option α) : andOp x v L R x = v := by
  simp [andOp]

@[simp] lemma andOp_zero (v : Option α) (L R : Addr → Option α) : andOp x v L R (0 :: x) = none := by
  simp [andOp]

@[simp] lemma andOp_one (v : Option α) (L R : Addr → Option α) : andOp x v L R (1 :: x) = none := by
  simp [andOp]

lemma andOp_of_ne (v : Option α) (L R : Addr → Option α) (hx : z ≠ x) (h0 : z ≠ 0 :: x)
    (h1 : z ≠ 1 :: x) : andOp x v L R z = (L z).or (R z) := by
  simp [andOp, hx, h0, h1]

lemma or_comm_of {a b : Option α} (h : a = none ∨ b = none) : a.or b = b.or a := by
  rcases h with rfl | rfl <;> simp

/-- Two unary rules at independent addresses commute. -/
lemma unOp_comm (h : Indep x y) (a b : Option α) (N : Addr → Option α) :
    unOp r x a (unOp s y b N) = unOp s y b (unOp r x a N) := by
  funext z
  by_cases hzx : z = x
  · subst hzx
    rw [unOp_self, unOp_of_ne _ _ h.ne (h.not_mem_inputs s), unOp_self]
  by_cases hzy : z = y
  · subst hzy
    rw [unOp_self, unOp_of_ne _ _ (Ne.symm h.ne) (h.symm.not_mem_inputs r), unOp_self]
  by_cases hzr : z ∈ r.digits.map (· :: x)
  · rw [unOp_input _ _ hzr, unOp_of_ne _ _ hzy (h.input_not_mem hzr), unOp_input _ _ hzr]
  by_cases hzs : z ∈ s.digits.map (· :: y)
  · rw [unOp_of_ne _ _ hzx hzr, unOp_input _ _ hzs, unOp_input _ _ hzs]
  rw [unOp_of_ne _ _ hzx hzr, unOp_of_ne _ _ hzy hzs, unOp_of_ne _ _ hzy hzs,
    unOp_of_ne _ _ hzx hzr]

/-- A unary rule commutes with Mix on the side of its inputs. -/
lemma unOp_mixOp_left (b : Option α) (L R : Addr → Option α) (hy : R y = none)
    (hi : ∀ z ∈ s.digits.map (· :: y), R z = none) :
    unOp s y b (mixOp L R) = mixOp (unOp s y b L) R := by
  funext z
  by_cases hzy : z = y
  · subst hzy; simp [mixOp, hy]
  by_cases hzs : z ∈ s.digits.map (· :: y)
  · simp [mixOp, unOp_input _ _ hzs, hi z hzs]
  simp [mixOp, unOp_of_ne _ _ hzy hzs]

lemma unOp_mixOp_right (b : Option α) (L R : Addr → Option α) (hy : L y = none)
    (hi : ∀ z ∈ s.digits.map (· :: y), L z = none) :
    unOp s y b (mixOp L R) = mixOp L (unOp s y b R) := by
  funext z
  by_cases hzy : z = y
  · subst hzy; simp [mixOp, hy]
  by_cases hzs : z ∈ s.digits.map (· :: y)
  · simp [mixOp, unOp_input _ _ hzs, hi z hzs]
  simp [mixOp, unOp_of_ne _ _ hzy hzs]

/-- A unary rule commutes with a conjunction at an independent address. -/
lemma unOp_andOp_left (h : Indep x y) (a b : Option α) (L R : Addr → Option α)
    (hy : R y = none) (hi : ∀ z ∈ s.digits.map (· :: y), R z = none) :
    unOp s y b (andOp x a L R) = andOp x a (unOp s y b L) R := by
  funext z
  by_cases hzx : z = x
  · subst hzx; rw [andOp_self, unOp_of_ne _ _ h.ne (h.not_mem_inputs s), andOp_self]
  by_cases hz0 : z = 0 :: x
  · subst hz0
    rw [andOp_zero, unOp_of_ne _ _ (h.cons_ne 0) (h.cons_not_mem_inputs 0), andOp_zero]
  by_cases hz1 : z = 1 :: x
  · subst hz1
    rw [andOp_one, unOp_of_ne _ _ (h.cons_ne 1) (h.cons_not_mem_inputs 1), andOp_one]
  rw [andOp_of_ne _ _ _ hzx hz0 hz1]
  by_cases hzy : z = y
  · subst hzy; rw [unOp_self, unOp_self, hy, Option.or_none]
  by_cases hzs : z ∈ s.digits.map (· :: y)
  · rw [unOp_input _ _ hzs, unOp_input _ _ hzs, hi z hzs]; rfl
  rw [unOp_of_ne _ _ hzy hzs, unOp_of_ne _ _ hzy hzs, andOp_of_ne _ _ _ hzx hz0 hz1]


@[simp] lemma cons_ne_self' (d : ℕ) (x : Addr) : (d :: x = x) = False := eq_false (cons_ne_self d x)
@[simp] lemma self_ne_cons' (d : ℕ) (x : Addr) : (x = d :: x) = False :=
  eq_false (fun e => cons_ne_self d x e.symm)

/-- The independence facts, in a form `simp_all` can use. -/
macro "indep_facts" h:term : tactic => `(tactic| (
  have := ($h).ne; have := ($h).ne.symm; have := ($h).cons_ne; have := ($h).ne_cons
  have := ($h).symm.cons_ne; have := ($h).symm.ne_cons; have := ($h).cons_ne_cons
  have := ($h).symm.cons_ne_cons))

lemma unOp_andOp_right (h : Indep x y) (a b : Option α) (L R : Addr → Option α)
    (hy : L y = none) (hi : ∀ z ∈ s.digits.map (· :: y), L z = none) :
    unOp s y b (andOp x a L R) = andOp x a L (unOp s y b R) := by
  funext z
  by_cases hzx : z = x
  · subst hzx; rw [andOp_self, unOp_of_ne _ _ h.ne (h.not_mem_inputs s), andOp_self]
  by_cases hz0 : z = 0 :: x
  · subst hz0
    rw [andOp_zero, unOp_of_ne _ _ (h.cons_ne 0) (h.cons_not_mem_inputs 0), andOp_zero]
  by_cases hz1 : z = 1 :: x
  · subst hz1
    rw [andOp_one, unOp_of_ne _ _ (h.cons_ne 1) (h.cons_not_mem_inputs 1), andOp_one]
  rw [andOp_of_ne _ _ _ hzx hz0 hz1]
  by_cases hzy : z = y
  · subst hzy; rw [unOp_self, unOp_self, hy, Option.none_or]
  by_cases hzs : z ∈ s.digits.map (· :: y)
  · rw [unOp_input _ _ hzs, unOp_input _ _ hzs, hi z hzs]; rfl
  rw [unOp_of_ne _ _ hzy hzs, unOp_of_ne _ _ hzy hzs, andOp_of_ne _ _ _ hzx hz0 hz1]

lemma mixOp_comm (L R : Addr → Option α) (h : Disj L R) : mixOp L R = mixOp R L := by
  funext z; exact or_comm_of (h z)

lemma mixOp_assoc (L M R : Addr → Option α) :
    mixOp (mixOp L M) R = mixOp L (mixOp M R) := by
  funext z; simp [mixOp, Option.or_assoc]

/-- `∧/∧`, the lower conjunct taken from the left branch of the upper rule. -/
lemma rot_aa00 (h : Indep x y) (a b : Option α) (P Q R : Addr → Option α)
    (hQx : Q x = none) (hQ0 : Q (0 :: x) = none) (hQ1 : Q (1 :: x) = none)
    (hRy : R y = none) (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none)
    (hQR : Disj Q R) :
    andOp x a (andOp y b P Q) R = andOp y b (andOp x a P R) Q := by
  funext z
  indep_facts h
  rcases hQR z with hz | hz <;> simp only [andOp] <;> split_ifs <;> simp_all


/-- `∧/∧`, the lower conjunct taken from the right branch of the upper rule. -/
lemma rot_aa01 (h : Indep x y) (a b : Option α) (P Q R : Addr → Option α)
    (hPx : P x = none) (hP0 : P (0 :: x) = none) (hP1 : P (1 :: x) = none)
    (hRy : R y = none) (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) :
    andOp x a (andOp y b P Q) R = andOp y b P (andOp x a Q R) := by
  funext z
  indep_facts h
  simp only [andOp]; split_ifs <;> simp_all [Option.or_assoc]

lemma rot_aa10 (h : Indep x y) (a b : Option α) (P Q R : Addr → Option α)
    (hQx : Q x = none) (hQ0 : Q (0 :: x) = none) (hQ1 : Q (1 :: x) = none)
    (hRy : R y = none) (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) :
    andOp x a R (andOp y b P Q) = andOp y b (andOp x a R P) Q := by
  funext z
  indep_facts h
  simp only [andOp]; split_ifs <;> simp_all [Option.or_assoc]

lemma rot_aa11 (h : Indep x y) (a b : Option α) (P Q R : Addr → Option α)
    (hPx : P x = none) (hP0 : P (0 :: x) = none) (hP1 : P (1 :: x) = none)
    (hRy : R y = none) (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none)
    (hRP : Disj R P) :
    andOp x a R (andOp y b P Q) = andOp y b P (andOp x a R Q) := by
  funext z
  indep_facts h
  rcases hRP z with hz | hz <;> simp only [andOp] <;> split_ifs <;> simp_all

/-- `Mix/∧`: Mix enters the left premise, the other factor beside the left conjunct. -/
lemma rot_ma00 (b : Option α) (P Q R : Addr → Option α) (hRy : R y = none)
    (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) (hQR : Disj Q R) :
    mixOp (andOp y b P Q) R = andOp y b (mixOp P R) Q := by
  funext z
  rcases hQR z with hz | hz <;> simp only [andOp, mixOp] <;> split_ifs <;> simp_all

lemma rot_ma01 (b : Option α) (P Q R : Addr → Option α) (hRy : R y = none)
    (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) :
    mixOp (andOp y b P Q) R = andOp y b P (mixOp Q R) := by
  funext z
  simp only [andOp, mixOp]; split_ifs <;> simp_all [Option.or_assoc]

lemma rot_ma10 (b : Option α) (P Q R : Addr → Option α) (hRy : R y = none)
    (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) :
    mixOp R (andOp y b P Q) = andOp y b (mixOp R P) Q := by
  funext z
  simp only [andOp, mixOp]; split_ifs <;> simp_all [Option.or_assoc]

lemma rot_ma11 (b : Option α) (P Q R : Addr → Option α) (hRy : R y = none)
    (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) (hRP : Disj R P) :
    mixOp R (andOp y b P Q) = andOp y b P (mixOp R Q) := by
  funext z
  rcases hRP z with hz | hz <;> simp only [andOp, mixOp] <;> split_ifs <;> simp_all

/-- A conjunction reads only its two inputs. -/
lemma andV_congr (c : α → α → α) {L L' R R' : Addr → Option α} (h₀ : L (0 :: x) = L' (0 :: x))
    (h₁ : R (1 :: x) = R' (1 :: x)) : andV c x L R = andV c x L' R' := by
  simp only [andV, h₀, h₁]


/-! The rotations with the values written by the conjunctions. -/

lemma rotv_aa00 (c : α → α → α) (h : Indep x y) (P Q R : Addr → Option α)
    (hQx : Q x = none) (hQ0 : Q (0 :: x) = none) (hQ1 : Q (1 :: x) = none)
    (hRy : R y = none) (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none)
    (hQR : Disj Q R) :
    andOp y (andV c y (andOp x (andV c x P R) P R) Q) (andOp x (andV c x P R) P R) Q =
      andOp x (andV c x (andOp y (andV c y P Q) P Q) R) (andOp y (andV c y P Q) P Q) R := by
  have v1 : andV c y (andOp x (andV c x P R) P R) Q = andV c y P Q := andV_congr c (by
    rw [andOp_of_ne _ _ _ (h.symm.cons_ne 0) (h.cons_ne_cons 0 0).symm (h.cons_ne_cons 1 0).symm,
      hR0, Option.or_none]) rfl
  have v2 : andV c x (andOp y (andV c y P Q) P Q) R = andV c x P R := andV_congr c (by
    rw [andOp_of_ne _ _ _ (h.cons_ne 0) (h.cons_ne_cons 0 0) (h.cons_ne_cons 0 1),
      hQ0, Option.or_none]) rfl
  rw [v1, v2]; exact (rot_aa00 h _ _ P Q R hQx hQ0 hQ1 hRy hR0 hR1 hQR).symm


lemma rotv_aa01 (c : α → α → α) (h : Indep x y) (P Q R : Addr → Option α)
    (hPx : P x = none) (hP0 : P (0 :: x) = none) (hP1 : P (1 :: x) = none)
    (hRy : R y = none) (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) :
    andOp y (andV c y P (andOp x (andV c x Q R) Q R)) P (andOp x (andV c x Q R) Q R) =
      andOp x (andV c x (andOp y (andV c y P Q) P Q) R) (andOp y (andV c y P Q) P Q) R := by
  have v1 : andV c y P (andOp x (andV c x Q R) Q R) = andV c y P Q := andV_congr c rfl (by
    rw [andOp_of_ne _ _ _ (h.symm.cons_ne 1) (h.cons_ne_cons 0 1).symm (h.cons_ne_cons 1 1).symm,
      hR1, Option.or_none])
  have v2 : andV c x (andOp y (andV c y P Q) P Q) R = andV c x Q R := andV_congr c (by
    rw [andOp_of_ne _ _ _ (h.cons_ne 0) (h.cons_ne_cons 0 0) (h.cons_ne_cons 0 1),
      hP0, Option.none_or]) rfl
  rw [v1, v2]; exact (rot_aa01 h _ _ P Q R hPx hP0 hP1 hRy hR0 hR1).symm

lemma rotv_aa10 (c : α → α → α) (h : Indep x y) (P Q R : Addr → Option α)
    (hQx : Q x = none) (hQ0 : Q (0 :: x) = none) (hQ1 : Q (1 :: x) = none)
    (hRy : R y = none) (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) :
    andOp y (andV c y (andOp x (andV c x R P) R P) Q) (andOp x (andV c x R P) R P) Q =
      andOp x (andV c x R (andOp y (andV c y P Q) P Q)) R (andOp y (andV c y P Q) P Q) := by
  have v1 : andV c y (andOp x (andV c x R P) R P) Q = andV c y P Q := andV_congr c (by
    rw [andOp_of_ne _ _ _ (h.symm.cons_ne 0) (h.cons_ne_cons 0 0).symm (h.cons_ne_cons 1 0).symm,
      hR0, Option.none_or]) rfl
  have v2 : andV c x R (andOp y (andV c y P Q) P Q) = andV c x R P := andV_congr c rfl (by
    rw [andOp_of_ne _ _ _ (h.cons_ne 1) (h.cons_ne_cons 1 0) (h.cons_ne_cons 1 1),
      hQ1, Option.or_none])
  rw [v1, v2]; exact (rot_aa10 h _ _ P Q R hQx hQ0 hQ1 hRy hR0 hR1).symm

lemma rotv_aa11 (c : α → α → α) (h : Indep x y) (P Q R : Addr → Option α)
    (hPx : P x = none) (hP0 : P (0 :: x) = none) (hP1 : P (1 :: x) = none)
    (hRy : R y = none) (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none)
    (hRP : Disj R P) :
    andOp y (andV c y P (andOp x (andV c x R Q) R Q)) P (andOp x (andV c x R Q) R Q) =
      andOp x (andV c x R (andOp y (andV c y P Q) P Q)) R (andOp y (andV c y P Q) P Q) := by
  have v1 : andV c y P (andOp x (andV c x R Q) R Q) = andV c y P Q := andV_congr c rfl (by
    rw [andOp_of_ne _ _ _ (h.symm.cons_ne 1) (h.cons_ne_cons 0 1).symm (h.cons_ne_cons 1 1).symm,
      hR1, Option.none_or])
  have v2 : andV c x R (andOp y (andV c y P Q) P Q) = andV c x R Q := andV_congr c rfl (by
    rw [andOp_of_ne _ _ _ (h.cons_ne 1) (h.cons_ne_cons 1 0) (h.cons_ne_cons 1 1),
      hP1, Option.none_or])
  rw [v1, v2]; exact (rot_aa11 h _ _ P Q R hPx hP0 hP1 hRy hR0 hR1 hRP).symm

lemma rotv_ma00 (c : α → α → α) (P Q R : Addr → Option α) (hRy : R y = none)
    (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) (hQR : Disj Q R) :
    andOp y (andV c y (mixOp P R) Q) (mixOp P R) Q = mixOp (andOp y (andV c y P Q) P Q) R := by
  have v : andV c y (mixOp P R) Q = andV c y P Q := andV_congr c (by
    simp only [mixOp, hR0, Option.or_none]) rfl
  rw [v]; exact (rot_ma00 _ P Q R hRy hR0 hR1 hQR).symm

lemma rotv_ma01 (c : α → α → α) (P Q R : Addr → Option α) (hRy : R y = none)
    (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) :
    andOp y (andV c y P (mixOp Q R)) P (mixOp Q R) = mixOp (andOp y (andV c y P Q) P Q) R := by
  have v : andV c y P (mixOp Q R) = andV c y P Q := andV_congr c rfl (by
    simp only [mixOp, hR1, Option.or_none])
  rw [v]; exact (rot_ma01 _ P Q R hRy hR0 hR1).symm

lemma rotv_ma10 (c : α → α → α) (P Q R : Addr → Option α) (hRy : R y = none)
    (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) :
    andOp y (andV c y (mixOp R P) Q) (mixOp R P) Q = mixOp R (andOp y (andV c y P Q) P Q) := by
  have v : andV c y (mixOp R P) Q = andV c y P Q := andV_congr c (by
    simp only [mixOp, hR0, Option.none_or]) rfl
  rw [v]; exact (rot_ma10 _ P Q R hRy hR0 hR1).symm

lemma rotv_ma11 (c : α → α → α) (P Q R : Addr → Option α) (hRy : R y = none)
    (hR0 : R (0 :: y) = none) (hR1 : R (1 :: y) = none) (hRP : Disj R P) :
    andOp y (andV c y P (mixOp R Q)) P (mixOp R Q) = mixOp R (andOp y (andV c y P Q) P Q) := by
  have v : andV c y P (mixOp R Q) = andV c y P Q := andV_congr c rfl (by
    simp only [mixOp, hR1, Option.none_or])
  rw [v]; exact (rot_ma11 _ P Q R hRy hR0 hR1 hRP).symm

end Algebra


/-- A unary rule reads only its inputs. -/
lemma URule.seq_congr (r : URule) {x : Addr} {Γ Γ' : ASeq}
    (h : ∀ d ∈ r.digits, Γ (d :: x) = Γ' (d :: x)) : r.seq x Γ = r.seq x Γ' := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.seq, h]

lemma URule.net_congr (r : URule) {x : Addr} {N N' : Addr → Option (Val ι)}
    (h : ∀ d ∈ r.digits, N (d :: x) = N' (d :: x)) : r.net x N = r.net x N' := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.net, h]


/-! ## Soundness of the permutations: unary rules -/

/-- `t'` has the net of `t` for every labelling, up to one bijection of wires. -/
def AnnEq (t t' : PT) : Prop :=
  ∃ e : t.Wire ≃ t'.Wire, ∀ (ι : Type) (f : t'.Wire → ι), annotate t' f = annotate t (f ∘ e)

lemma or_eq_left {α : Type} {a b : Option α} (h : b = none) : a.or b = a := by
  rw [h, Option.or_none]

lemma or_eq_right {α : Type} {a b : Option α} (h : a = none) : a.or b = b := by
  rw [h, Option.none_or]

lemma or_ne_none_left {α : Type} {a b : Option α} (h : a ≠ none) : a.or b ≠ none := by
  cases a <;> simp_all

lemma eq_none_of_or_left {α : Type} {a b : Option α} (h : a.or b = none) : a = none :=
  (Option.or_eq_none_iff.mp h).1

lemma eq_none_of_or_right {α : Type} {a b : Option α} (h : a.or b = none) : b = none :=
  (Option.or_eq_none_iff.mp h).2

/-- Below an occurrence of a good conclusion there is nothing. -/
lemma Good.child_none {t : PT} (h : Good t) {y : Addr} (hy : t.concl y ≠ none) (d : ℕ) :
    t.concl (d :: y) = none :=
  h.2.eq_none_below hy (List.suffix_cons d y) (cons_ne_self d y)

lemma Good.un_seq {r : URule} {x : Addr} {t : PT} (h : Good (.un r x t)) :
    (PT.un r x t).concl x ≠ none := by
  simpa [PT.concl] using h.1.2.1

lemma Good.and_self {x : Addr} {t₁ t₂ : PT} (h : Good (.and x t₁ t₂)) :
    (PT.and x t₁ t₂).concl x ≠ none := by
  simpa [PT.concl] using andSeq_ne_none h.1.2.2.1 h.1.2.2.2.1

/-- The inputs of a unary rule are present. -/
lemma URule.input_ne_none {r : URule} {x : Addr} {Γ : ASeq} (h : r.seq x Γ ≠ none) {z : Addr}
    (hz : z ∈ r.digits.map (· :: x)) : Γ z ≠ none := by
  obtain ⟨d, hd, rfl⟩ := mem_inputs.mp hz
  revert h
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd <;>
    rcases hd with rfl | rfl <;> simp only [URule.seq] <;> intro h e <;> simp [e] at h

section Sound

variable {r s : URule} {x y : Addr} {t P Q R : PT}

theorem sound_uu (h : Indep x y) (hg : Good (.un r x (.un s y t))) :
    (PT.un s y (.un r x t)).WF ∧
      ∀ (ι : Type) (f : t.Wire → ι), annotate (.un s y (.un r x t)) f = annotate (.un r x (.un s y t)) f := by
  obtain ⟨⟨⟨wt, hs, hy⟩, hr, hx⟩, -⟩ := hg
  have cr : ∀ d ∈ r.digits, (PT.un s y t).concl (d :: x) = t.concl (d :: x) := fun d _ =>
    unOp_of_ne _ _ (h.cons_ne d) (h.cons_not_mem_inputs d)
  have cs : ∀ d ∈ s.digits, (PT.un r x t).concl (d :: y) = t.concl (d :: y) := fun d _ =>
    unOp_of_ne _ _ (h.symm.cons_ne d) (h.symm.cons_not_mem_inputs d)
  refine ⟨⟨⟨wt, ?_, ?_⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · rwa [← r.seq_congr cr]
  · simp only [PT.concl] at hx; rwa [unOp_of_ne _ _ h.ne (h.not_mem_inputs s)] at hx
  · simp only [PT.concl] at cs ⊢; rwa [s.seq_congr cs]
  · simp only [PT.concl]; rwa [unOp_of_ne _ _ (Ne.symm h.ne) (h.symm.not_mem_inputs r)]
  · simp only [annotate]
    rw [s.net_congr (N' := annotate t f) (fun d _ =>
        unOp_of_ne _ _ (h.symm.cons_ne d) (h.symm.cons_not_mem_inputs d)),
      r.net_congr (N := unOp s y _ _) (N' := annotate t f) (fun d _ =>
        unOp_of_ne _ _ (h.cons_ne d) (h.cons_not_mem_inputs d)),
      unOp_comm h]


lemma mix_ne_none_left {t₁ t₂ : PT} {z : Addr} (h : t₁.concl z ≠ none) :
    (PT.mix t₁ t₂).concl z ≠ none := or_ne_none_left h

lemma mix_ne_none_right {t₁ t₂ : PT} {z : Addr} (h : t₂.concl z ≠ none) :
    (PT.mix t₁ t₂).concl z ≠ none := by
  simp only [PT.concl, mixOp]; cases t₁.concl z <;> simp_all

theorem sound_mixL (hg : Good (.mix (.un s y P) Q)) :
    (PT.un s y (.mix P Q)).WF ∧
      ∀ (ι : Type) (f : (PT.mix P Q).Wire → ι),
        annotate (.un s y (.mix P Q)) f = annotate (.mix (.un s y P) Q) f := by
  obtain ⟨⟨⟨wP, hs, hy⟩, wQ, hd⟩, -⟩ := id hg
  have hyy : (PT.un s y P).concl y ≠ none := by simpa [PT.concl] using hs
  have hQy : Q.concl y = none := (hd y).resolve_left hyy
  have hQi : ∀ z ∈ s.digits.map (· :: y), Q.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    exact eq_none_of_or_right (hg.child_none (mix_ne_none_left hyy) d)
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inr (hQi z hz)
    by_cases hzy : z = y
    · exact .inl (hzy ▸ hy)
    have := hd z
    simp only [PT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [PT.concl]
    rwa [s.seq_congr (Γ' := P.concl) (fun d hd => or_eq_left (hQi _ (by simp [hd])))]
  · simp only [PT.concl, mixOp, hy, hQy]; rfl
  · have hQi' : ∀ z ∈ s.digits.map (· :: y), annotate Q (f ∘ Sum.inr) z = none :=
      fun z hz => annotate_eq_none.mpr (hQi z hz)
    simp only [annotate]
    rw [s.net_congr (N' := annotate P (f ∘ Sum.inl))
        (fun d hd => or_eq_left (hQi' _ (by simp [hd]))),
      unOp_mixOp_left _ _ _ (annotate_eq_none.mpr hQy) hQi']
    rfl

theorem sound_mixR (hg : Good (.mix P (.un s y Q))) :
    (PT.un s y (.mix P Q)).WF ∧
      ∀ (ι : Type) (f : (PT.mix P Q).Wire → ι),
        annotate (.un s y (.mix P Q)) f = annotate (.mix P (.un s y Q)) f := by
  obtain ⟨⟨wP, ⟨wQ, hs, hy⟩, hd⟩, -⟩ := id hg
  have hyy : (PT.un s y Q).concl y ≠ none := by simpa [PT.concl] using hs
  have hPy : P.concl y = none := (hd y).resolve_right hyy
  have hPi : ∀ z ∈ s.digits.map (· :: y), P.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    exact eq_none_of_or_left (hg.child_none (mix_ne_none_right hyy) d)
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inl (hPi z hz)
    by_cases hzy : z = y
    · exact .inr (hzy ▸ hy)
    have := hd z
    simp only [PT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [PT.concl]
    rwa [s.seq_congr (Γ' := Q.concl) (fun d hd => or_eq_right (hPi _ (by simp [hd])))]
  · simp only [PT.concl, mixOp, hy, hPy]; rfl
  · have hPi' : ∀ z ∈ s.digits.map (· :: y), annotate P (f ∘ Sum.inl) z = none :=
      fun z hz => annotate_eq_none.mpr (hPi z hz)
    simp only [annotate]
    rw [s.net_congr (N' := annotate Q (f ∘ Sum.inr))
        (fun d hd => or_eq_right (hPi' _ (by simp [hd]))),
      unOp_mixOp_right _ _ _ (annotate_eq_none.mpr hPy) hPi']
    rfl


lemma and_concl_of_ne {t₁ t₂ : PT} {z : Addr} (hx : z ≠ x) (h0 : z ≠ 0 :: x) (h1 : z ≠ 1 :: x) :
    (PT.and x t₁ t₂).concl z = (t₁.concl z).or (t₂.concl z) := andOp_of_ne _ _ _ hx h0 h1

theorem sound_andL (h : Indep x y) (hg : Good (.and x (.un s y P) Q)) :
    (PT.un s y (.and x P Q)).WF ∧
      ∀ (ι : Type) (f : (PT.and x P Q).Wire → ι),
        annotate (.un s y (.and x P Q)) f = annotate (.and x (.un s y P) Q) f := by
  obtain ⟨⟨⟨wP, hs, hy⟩, wQ, h0, h1, hx1, hx2, hd⟩, -⟩ := id hg
  have hyy : (PT.un s y P).concl y ≠ none := by simpa [PT.concl] using hs
  have hQy : Q.concl y = none := (hd y).resolve_left hyy
  have ny : ∀ d, d :: y ≠ x ∧ d :: y ≠ 0 :: x ∧ d :: y ≠ 1 :: x := fun d =>
    ⟨h.symm.cons_ne d, (h.cons_ne_cons 0 d).symm, (h.cons_ne_cons 1 d).symm⟩
  have hty : (PT.and x (.un s y P) Q).concl y ≠ none := by
    rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1))]
    exact or_ne_none_left hyy
  have hQi : ∀ z ∈ s.digits.map (· :: y), Q.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    have := hg.child_none hty d
    rw [and_concl_of_ne (ny d).1 (ny d).2.1 (ny d).2.2] at this
    exact eq_none_of_or_right this
  have hP0 : P.concl (0 :: x) ≠ none := by
    simp only [PT.concl] at h0; rwa [unOp_of_ne _ _ (h.cons_ne 0) (h.cons_not_mem_inputs 0)] at h0
  have hPx : P.concl x = none := by
    simp only [PT.concl] at hx1; rwa [unOp_of_ne _ _ h.ne (h.not_mem_inputs s)] at hx1
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inr (hQi z hz)
    by_cases hzy : z = y
    · exact .inl (hzy ▸ hy)
    have := hd z
    simp only [PT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, hP0, h1, hPx, hx2, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [PT.concl]
    rwa [s.seq_congr (Γ' := P.concl) (fun d hd => by
      rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_left (hQi _ (by simp [hd]))])]
  · rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1)), hy, hQy]
    rfl
  · have hQi' : ∀ z ∈ s.digits.map (· :: y), annotate Q (f ∘ Sum.inr) z = none :=
      fun z hz => annotate_eq_none.mpr (hQi z hz)
    simp only [annotate]
    rw [s.net_congr (N' := annotate P (f ∘ Sum.inl)) (fun d hd => by
        rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_left (hQi' _ (by simp [hd]))]),
      unOp_andOp_left h _ _ _ _ (annotate_eq_none.mpr hQy) hQi']
    congr 1
    exact andV_congr _ (unOp_of_ne _ _ (h.cons_ne 0) (h.cons_not_mem_inputs 0)).symm rfl

theorem sound_andR (h : Indep x y) (hg : Good (.and x P (.un s y Q))) :
    (PT.un s y (.and x P Q)).WF ∧
      ∀ (ι : Type) (f : (PT.and x P Q).Wire → ι),
        annotate (.un s y (.and x P Q)) f = annotate (.and x P (.un s y Q)) f := by
  obtain ⟨⟨wP, ⟨wQ, hs, hy⟩, h0, h1, hx1, hx2, hd⟩, -⟩ := id hg
  have hyy : (PT.un s y Q).concl y ≠ none := by simpa [PT.concl] using hs
  have hPy : P.concl y = none := (hd y).resolve_right hyy
  have ny : ∀ d, d :: y ≠ x ∧ d :: y ≠ 0 :: x ∧ d :: y ≠ 1 :: x := fun d =>
    ⟨h.symm.cons_ne d, (h.cons_ne_cons 0 d).symm, (h.cons_ne_cons 1 d).symm⟩
  have hty : (PT.and x P (.un s y Q)).concl y ≠ none := by
    rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1)), hPy]
    simpa using hyy
  have hPi : ∀ z ∈ s.digits.map (· :: y), P.concl z = none := by
    intro z hz
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp hz
    have := hg.child_none hty d
    rw [and_concl_of_ne (ny d).1 (ny d).2.1 (ny d).2.2] at this
    exact eq_none_of_or_left this
  have hQ1 : Q.concl (1 :: x) ≠ none := by
    simp only [PT.concl] at h1; rwa [unOp_of_ne _ _ (h.cons_ne 1) (h.cons_not_mem_inputs 1)] at h1
  have hQx : Q.concl x = none := by
    simp only [PT.concl] at hx2; rwa [unOp_of_ne _ _ h.ne (h.not_mem_inputs s)] at hx2
  have hdis : Disj P.concl Q.concl := by
    intro z
    by_cases hz : z ∈ s.digits.map (· :: y)
    · exact .inl (hPi z hz)
    by_cases hzy : z = y
    · exact .inr (hzy ▸ hy)
    have := hd z
    simp only [PT.concl] at this
    rwa [unOp_of_ne _ _ hzy hz] at this
  refine ⟨⟨⟨wP, wQ, h0, hQ1, hx1, hQx, hdis⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · simp only [PT.concl]
    rwa [s.seq_congr (Γ' := Q.concl) (fun d hd => by
      rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_right (hPi _ (by simp [hd]))])]
  · rw [and_concl_of_ne (Ne.symm h.ne) (Ne.symm (h.cons_ne 0)) (Ne.symm (h.cons_ne 1)), hy, hPy]
    rfl
  · have hPi' : ∀ z ∈ s.digits.map (· :: y), annotate P (f ∘ Sum.inl) z = none :=
      fun z hz => annotate_eq_none.mpr (hPi z hz)
    simp only [annotate]
    rw [s.net_congr (N' := annotate Q (f ∘ Sum.inr)) (fun d hd => by
        rw [andOp_of_ne _ _ _ (ny d).1 (ny d).2.1 (ny d).2.2, or_eq_right (hPi' _ (by simp [hd]))]),
      unOp_andOp_right h _ _ _ _ (annotate_eq_none.mpr hPy) hPi']
    congr 1
    exact andV_congr _ rfl (unOp_of_ne _ _ (h.cons_ne 1) (h.cons_not_mem_inputs 1)).symm


/-- The facts of a good conjunction. -/
lemma Good.and_facts {x : Addr} {t₁ t₂ : PT} (hg : Good (.and x t₁ t₂)) :
    t₁.concl (0 :: x) ≠ none ∧ t₂.concl (1 :: x) ≠ none ∧ t₁.concl x = none ∧
      t₂.concl x = none ∧ Disj t₁.concl t₂.concl ∧ t₁.concl (1 :: x) = none ∧
      t₂.concl (0 :: x) = none :=
  let ⟨⟨_, _, h0, h1, hx1, hx2, hd⟩, _⟩ := hg
  ⟨h0, h1, hx1, hx2, hd, (hd _).resolve_right h1, (hd _).resolve_left h0⟩

theorem sound_aa00 (h : Indep x y) (hP : P.concl (0 :: x) ≠ none)
    (hg : Good (.and x (.and y P Q) R)) :
    (PT.and y (.and x P R) Q).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        annotate (.and y (.and x P R) Q) (Sum.elim (Sum.elim fP fR) fQ) =
          annotate (.and x (.and y P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨hA0, hR1, hAx, hRx, hdAR, -, -⟩ := hg.and_facts
  have hgA := hg.and.1
  obtain ⟨hP0y, hQ1y, hPy, hQy, hdPQ, hP1y, hQ0y⟩ := hgA.and_facts
  have wP := hgA.and.1.1
  have wQ := hgA.and.2.1
  have wR := hg.and.2.1
  have hAy := hgA.and_self
  -- addresses
  have nx := (⟨h.ne, h.ne_cons 0, h.ne_cons 1⟩ : x ≠ y ∧ x ≠ 0 :: y ∧ x ≠ 1 :: y)
  have ny := (⟨Ne.symm h.ne, Ne.symm (h.cons_ne 0), Ne.symm (h.cons_ne 1)⟩ :
    y ≠ x ∧ y ≠ 0 :: x ∧ y ≠ 1 :: x)
  have n0y := (⟨h.symm.cons_ne 0, (h.cons_ne_cons 0 0).symm, (h.cons_ne_cons 1 0).symm⟩ :
    0 :: y ≠ x ∧ 0 :: y ≠ 0 :: x ∧ 0 :: y ≠ 1 :: x)
  have n1y := (⟨h.symm.cons_ne 1, (h.cons_ne_cons 0 1).symm, (h.cons_ne_cons 1 1).symm⟩ :
    1 :: y ≠ x ∧ 1 :: y ≠ 0 :: x ∧ 1 :: y ≠ 1 :: x)
  have n1x := (⟨h.cons_ne 1, h.cons_ne_cons 1 0, h.cons_ne_cons 1 1⟩ :
    1 :: x ≠ y ∧ 1 :: x ≠ 0 :: y ∧ 1 :: x ≠ 1 :: y)
  -- facts
  rw [and_concl_of_ne nx.1 nx.2.1 nx.2.2] at hAx
  have hPx := eq_none_of_or_left hAx
  have hQx := eq_none_of_or_right hAx
  have hQ0x : Q.concl (0 :: x) = none := (hdPQ _).resolve_left hP
  have hQ1x : Q.concl (1 :: x) = none := by
    have := (hdAR (1 :: x)).resolve_right hR1
    rw [and_concl_of_ne n1x.1 n1x.2.1 n1x.2.2] at this
    exact eq_none_of_or_right this
  have hRy : R.concl y = none := (hdAR y).resolve_left hAy
  have hty : (PT.and x (.and y P Q) R).concl y ≠ none := by
    rw [and_concl_of_ne ny.1 ny.2.1 ny.2.2]; exact or_ne_none_left hAy
  have hR0y : R.concl (0 :: y) = none := by
    have := hg.child_none hty 0
    rw [and_concl_of_ne n0y.1 n0y.2.1 n0y.2.2] at this
    exact eq_none_of_or_right this
  have hR1y : R.concl (1 :: y) = none := by
    have := hg.child_none hty 1
    rw [and_concl_of_ne n1y.1 n1y.2.1 n1y.2.2] at this
    exact eq_none_of_or_right this
  have side : ∀ z, z ≠ y → z ≠ 0 :: y → z ≠ 1 :: y →
      (P.concl z ≠ none ∨ Q.concl z ≠ none) → R.concl z = none := by
    intro z h1 h2 h3 hz
    refine (hdAR z).resolve_left ?_
    rw [and_concl_of_ne h1 h2 h3]
    rcases hz with hz | hz
    · exact or_ne_none_left hz
    · rw [or_eq_right ((hdPQ z).resolve_right hz)]; exact hz
  have hdQR : Disj Q.concl R.concl := by
    intro z
    by_cases hz : Q.concl z = none
    · exact .inl hz
    by_cases h1 : z = 1 :: y
    · subst h1; exact .inr hR1y
    refine .inr (side z ?_ ?_ h1 (.inr hz))
    · rintro rfl; exact hz hQy
    · rintro rfl; exact hz hQ0y
  have hdPR : Disj P.concl R.concl := by
    intro z
    by_cases hz : P.concl z = none
    · exact .inl hz
    by_cases h0 : z = 0 :: y
    · subst h0; exact .inr hR0y
    refine .inr (side z ?_ h0 ?_ (.inl hz))
    · rintro rfl; exact hz hPy
    · rintro rfl; exact hz hP1y
  refine ⟨⟨⟨wP, wR, hP, hR1, hPx, hRx, hdPR⟩, wQ, ?_, hQ1y, ?_, hQy, ?_⟩, fun ι fP fQ fR => ?_⟩
  · rw [and_concl_of_ne n0y.1 n0y.2.1 n0y.2.2]; exact or_ne_none_left hP0y
  · rw [and_concl_of_ne ny.1 ny.2.1 ny.2.2, hPy, hRy]; rfl
  · intro z
    by_cases hzx : z = x
    · exact .inr (hzx ▸ hQx)
    by_cases h0 : z = 0 :: x
    · subst h0; exact .inl (andOp_zero _ _ _)
    by_cases h1 : z = 1 :: x
    · subst h1; exact .inl (andOp_one _ _ _)
    rw [and_concl_of_ne hzx h0 h1]
    by_cases hz : Q.concl z = none
    · exact .inr hz
    exact .inl (by rw [(hdPQ z).resolve_right hz, (hdQR z).resolve_left hz]; rfl)
  · have e := fun {t : PT} {g : t.Wire → ι} {z : Addr} =>
      (annotate_eq_none (t := t) (f := g) (z := z)).mpr
    exact rotv_aa00 andVal h (annotate P fP) (annotate Q fQ) (annotate R fR) (e hQx) (e hQ0x)
      (e hQ1x) (e hRy) (e hR0y) (e hR1y) (fun z => (hdQR z).imp e e)


lemma ann_none {ι : Type} {t : PT} {g : t.Wire → ι} {z : Addr} (h : t.concl z = none) :
    annotate t g z = none := annotate_eq_none.mpr h

/-- Facts inside a good conjunction at `y`. -/
structure Inner (y : Addr) (P Q : PT) : Prop where
  wP : P.WF
  wQ : Q.WF
  P0y : P.concl (0 :: y) ≠ none
  Q1y : Q.concl (1 :: y) ≠ none
  Py : P.concl y = none
  Qy : Q.concl y = none
  P1y : P.concl (1 :: y) = none
  Q0y : Q.concl (0 :: y) = none
  dPQ : Disj P.concl Q.concl

lemma Good.inner {y : Addr} {P Q : PT} (hg : Good (.and y P Q)) : Inner y P Q :=
  let ⟨h0, h1, hx1, hx2, hd, h1', h0'⟩ := hg.and_facts
  ⟨hg.and.1.1, hg.and.2.1, h0, h1, hx1, hx2, h1', h0', hd⟩

lemma ny_of {x y : Addr} (h : Indep x y) : y ≠ x ∧ y ≠ 0 :: x ∧ y ≠ 1 :: x :=
  ⟨Ne.symm h.ne, Ne.symm (h.cons_ne 0), Ne.symm (h.cons_ne 1)⟩

lemma ndy_of {x y : Addr} (h : Indep x y) (d : ℕ) :
    d :: y ≠ x ∧ d :: y ≠ 0 :: x ∧ d :: y ≠ 1 :: x :=
  ⟨h.symm.cons_ne d, (h.cons_ne_cons 0 d).symm, (h.cons_ne_cons 1 d).symm⟩

lemma ndx_of {x y : Addr} (h : Indep x y) (d : ℕ) :
    d :: x ≠ y ∧ d :: x ≠ 0 :: y ∧ d :: x ≠ 1 :: y :=
  ⟨h.cons_ne d, h.cons_ne_cons d 0, h.cons_ne_cons d 1⟩

lemma nx_of {x y : Addr} (h : Indep x y) : x ≠ y ∧ x ≠ 0 :: y ∧ x ≠ 1 :: y :=
  ⟨h.ne, h.ne_cons 0, h.ne_cons 1⟩

/-- How a third premise `R` avoids an inner conjunction. -/
lemma outer_facts {y : Addr} {P Q R : PT} (I : Inner y P Q)
    (hAR : ∀ z, (PT.and y P Q).concl z ≠ none → R.concl z = none)
    (hR0 : R.concl (0 :: y) = none) (hR1 : R.concl (1 :: y) = none) :
    R.concl y = none ∧ Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  have hAy : (PT.and y P Q).concl y ≠ none := by
    simpa [PT.concl] using andSeq_ne_none I.P0y I.Q1y
  have gen : ∀ z, z ≠ y → z ≠ 0 :: y → z ≠ 1 :: y → (P.concl z ≠ none ∨ Q.concl z ≠ none) →
      R.concl z = none := by
    intro z h1 h2 h3 hz
    refine hAR z ?_
    rw [and_concl_of_ne h1 h2 h3]
    rcases hz with hz | hz
    · exact or_ne_none_left hz
    · rw [or_eq_right ((I.dPQ z).resolve_right hz)]; exact hz
  refine ⟨hAR y hAy, fun z => ?_, fun z => ?_⟩
  · by_cases hz : P.concl z = none
    · exact .inl hz
    by_cases h0 : z = 0 :: y
    · subst h0; exact .inr hR0
    refine .inr (gen z ?_ h0 ?_ (.inl hz))
    · rintro rfl; exact hz I.Py
    · rintro rfl; exact hz I.P1y
  · by_cases hz : Q.concl z = none
    · exact .inl hz
    by_cases h1 : z = 1 :: y
    · subst h1; exact .inr hR1
    refine .inr (gen z ?_ ?_ h1 (.inr hz))
    · rintro rfl; exact hz I.Qy
    · rintro rfl; exact hz I.Q0y

/-- The facts for `∧/∧` with the inner conjunction in the left premise. -/
lemma aa_left {x y : Addr} {P Q R : PT} (h : Indep x y) (hg : Good (.and x (.and y P Q) R)) :
    Inner y P Q ∧ R.WF ∧ R.concl (1 :: x) ≠ none ∧ R.concl x = none ∧ P.concl x = none ∧
      Q.concl x = none ∧ P.concl (1 :: x) = none ∧ Q.concl (1 :: x) = none ∧
      R.concl y = none ∧ R.concl (0 :: y) = none ∧ R.concl (1 :: y) = none ∧
      Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨-, hR1, hAx, hRx, hdAR, hA1, -⟩ := hg.and_facts
  have I := hg.and.1.inner
  have hAy : (PT.and y P Q).concl y ≠ none := by
    simpa [PT.concl] using andSeq_ne_none I.P0y I.Q1y
  rw [and_concl_of_ne (nx_of h).1 (nx_of h).2.1 (nx_of h).2.2] at hAx
  rw [and_concl_of_ne (ndx_of h 1).1 (ndx_of h 1).2.1 (ndx_of h 1).2.2] at hA1
  have hty : (PT.and x (.and y P Q) R).concl y ≠ none := by
    rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2]; exact or_ne_none_left hAy
  have child : ∀ d, R.concl (d :: y) = none := fun d => by
    have := hg.child_none hty d
    rw [and_concl_of_ne (ndy_of h d).1 (ndy_of h d).2.1 (ndy_of h d).2.2] at this
    exact eq_none_of_or_right this
  have O := outer_facts I (fun z hz => (hdAR z).resolve_left hz) (child 0) (child 1)
  exact ⟨I, hg.and.2.1, hR1, hRx, eq_none_of_or_left hAx, eq_none_of_or_right hAx,
    eq_none_of_or_left hA1, eq_none_of_or_right hA1, O.1, child 0, child 1, O.2.1, O.2.2⟩

/-- The facts for `∧/∧` with the inner conjunction in the right premise. -/
lemma aa_right {x y : Addr} {P Q R : PT} (h : Indep x y) (hg : Good (.and x R (.and y P Q))) :
    Inner y P Q ∧ R.WF ∧ R.concl (0 :: x) ≠ none ∧ R.concl x = none ∧ P.concl x = none ∧
      Q.concl x = none ∧ P.concl (0 :: x) = none ∧ Q.concl (0 :: x) = none ∧
      R.concl y = none ∧ R.concl (0 :: y) = none ∧ R.concl (1 :: y) = none ∧
      Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨hR0, -, hRx, hAx, hdRA, -, hA0⟩ := hg.and_facts
  have I := hg.and.2.inner
  have hAy : (PT.and y P Q).concl y ≠ none := by
    simpa [PT.concl] using andSeq_ne_none I.P0y I.Q1y
  rw [and_concl_of_ne (nx_of h).1 (nx_of h).2.1 (nx_of h).2.2] at hAx
  rw [and_concl_of_ne (ndx_of h 0).1 (ndx_of h 0).2.1 (ndx_of h 0).2.2] at hA0
  have hRy : R.concl y = none := (hdRA y).resolve_right hAy
  have hty : (PT.and x R (.and y P Q)).concl y ≠ none := by
    rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2, or_eq_right hRy]; exact hAy
  have child : ∀ d, R.concl (d :: y) = none := fun d => by
    have := hg.child_none hty d
    rw [and_concl_of_ne (ndy_of h d).1 (ndy_of h d).2.1 (ndy_of h d).2.2] at this
    exact eq_none_of_or_left this
  have O := outer_facts I (fun z hz => (hdRA z).resolve_right hz) (child 0) (child 1)
  exact ⟨I, hg.and.1.1, hR0, hRx, eq_none_of_or_left hAx, eq_none_of_or_right hAx,
    eq_none_of_or_left hA0, eq_none_of_or_right hA0, O.1, child 0, child 1, O.2.1, O.2.2⟩

/-- Disjointness from a conjunction, case by case. -/
lemma disj_and_of {x : Addr} {S T U : PT} (hSx : S.concl x = none)
    (hT : ∀ z, S.concl z ≠ none → T.concl z = none)
    (hU : ∀ z, S.concl z ≠ none → U.concl z = none) :
    Disj S.concl (PT.and x T U).concl := by
  intro z
  by_cases hz : S.concl z = none
  · exact .inl hz
  have hzx : z ≠ x := by rintro rfl; exact hz hSx
  by_cases h0 : z = 0 :: x
  · subst h0; exact .inr (andOp_zero _ _ _)
  by_cases h1 : z = 1 :: x
  · subst h1; exact .inr (andOp_one _ _ _)
  refine .inr ?_
  rw [and_concl_of_ne hzx h0 h1, hT z hz, hU z hz]; rfl

lemma disj_and_of' {x : Addr} {S T U : PT} (hSx : S.concl x = none)
    (hT : ∀ z, S.concl z ≠ none → T.concl z = none)
    (hU : ∀ z, S.concl z ≠ none → U.concl z = none) :
    Disj (PT.and x T U).concl S.concl := fun z => (disj_and_of hSx hT hU z).symm

theorem sound_aa01 (h : Indep x y) (hQ : Q.concl (0 :: x) ≠ none)
    (hg : Good (.and x (.and y P Q) R)) :
    (PT.and y P (.and x Q R)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        annotate (.and y P (.and x Q R)) (Sum.elim fP (Sum.elim fQ fR)) =
          annotate (.and x (.and y P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨I, wR, hR1, hRx, hPx, hQx, hP1x, -, hRy, hR0y, hR1y, hdPR, hdQR⟩ := aa_left h hg
  have hP0x : P.concl (0 :: x) = none := (I.dPQ _).resolve_right hQ
  refine ⟨⟨I.wP, ⟨I.wQ, wR, hQ, hR1, hQx, hRx, hdQR⟩, I.P0y, ?_, I.Py, ?_, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · rw [and_concl_of_ne (ndy_of h 1).1 (ndy_of h 1).2.1 (ndy_of h 1).2.2]
    exact or_ne_none_left I.Q1y
  · rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2, I.Qy, hRy]; rfl
  · exact disj_and_of hPx (fun z hz => (I.dPQ z).resolve_left hz)
      (fun z hz => (hdPR z).resolve_left hz)
  · exact rotv_aa01 andVal h (annotate P fP) (annotate Q fQ) (annotate R fR) (ann_none hPx)
      (ann_none hP0x) (ann_none hP1x) (ann_none hRy) (ann_none hR0y) (ann_none hR1y)

theorem sound_aa10 (h : Indep x y) (hP : P.concl (1 :: x) ≠ none)
    (hg : Good (.and x R (.and y P Q))) :
    (PT.and y (.and x R P) Q).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        annotate (.and y (.and x R P) Q) (Sum.elim (Sum.elim fR fP) fQ) =
          annotate (.and x R (.and y P Q)) (Sum.elim fR (Sum.elim fP fQ)) := by
  obtain ⟨I, wR, hR0, hRx, hPx, hQx, -, hQ0x, hRy, hR0y, hR1y, hdPR, hdQR⟩ := aa_right h hg
  have hQ1x : Q.concl (1 :: x) = none := (I.dPQ _).resolve_left hP
  refine ⟨⟨⟨wR, I.wP, hR0, hP, hRx, hPx, fun z => (hdPR z).symm⟩, I.wQ, ?_, I.Q1y, ?_, I.Qy, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · rw [and_concl_of_ne (ndy_of h 0).1 (ndy_of h 0).2.1 (ndy_of h 0).2.2, or_eq_right hR0y]
    exact I.P0y
  · rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2, hRy, I.Py]; rfl
  · exact disj_and_of' hQx (fun z hz => (hdQR z).resolve_left hz)
      (fun z hz => (I.dPQ z).resolve_right hz)
  · exact rotv_aa10 andVal h (annotate P fP) (annotate Q fQ) (annotate R fR) (ann_none hQx)
      (ann_none hQ0x) (ann_none hQ1x) (ann_none hRy) (ann_none hR0y) (ann_none hR1y)

theorem sound_aa11 (h : Indep x y) (hQ : Q.concl (1 :: x) ≠ none)
    (hg : Good (.and x R (.and y P Q))) :
    (PT.and y P (.and x R Q)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        annotate (.and y P (.and x R Q)) (Sum.elim fP (Sum.elim fR fQ)) =
          annotate (.and x R (.and y P Q)) (Sum.elim fR (Sum.elim fP fQ)) := by
  obtain ⟨I, wR, hR0, hRx, hPx, hQx, hP0x, -, hRy, hR0y, hR1y, hdPR, hdQR⟩ := aa_right h hg
  have hP1x : P.concl (1 :: x) = none := (I.dPQ _).resolve_right hQ
  refine ⟨⟨I.wP, ⟨wR, I.wQ, hR0, hQ, hRx, hQx, fun z => (hdQR z).symm⟩, I.P0y, ?_, I.Py, ?_, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · rw [and_concl_of_ne (ndy_of h 1).1 (ndy_of h 1).2.1 (ndy_of h 1).2.2, or_eq_right hR1y]
    exact I.Q1y
  · rw [and_concl_of_ne (ny_of h).1 (ny_of h).2.1 (ny_of h).2.2, hRy, I.Qy]; rfl
  · exact disj_and_of hPx (fun z hz => (hdPR z).resolve_left hz)
      (fun z hz => (I.dPQ z).resolve_left hz)
  · exact rotv_aa11 andVal h (annotate P fP) (annotate Q fQ) (annotate R fR) (ann_none hPx)
      (ann_none hP0x) (ann_none hP1x) (ann_none hRy) (ann_none hR0y) (ann_none hR1y)
      (fun z => ((hdPR z).symm).imp ann_none ann_none)


/-- The facts for `Mix/∧` with the conjunction in the left premise of Mix. -/
lemma ma_left {y : Addr} {P Q R : PT} (hg : Good (.mix (.and y P Q) R)) :
    Inner y P Q ∧ R.WF ∧ R.concl y = none ∧ R.concl (0 :: y) = none ∧
      R.concl (1 :: y) = none ∧ Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨⟨-, wR, hdAR⟩, -⟩ := id hg
  have I := hg.mix.1.inner
  have hAy : (PT.and y P Q).concl y ≠ none := by
    simpa [PT.concl] using andSeq_ne_none I.P0y I.Q1y
  have child : ∀ d ∈ [0, 1], R.concl (d :: y) = none := fun d hd => by
    have := hg.child_none (mix_ne_none_left (t₂ := R) hAy) d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact eq_none_of_or_right (a := (PT.and y P Q).concl (0 :: y)) this
    · exact eq_none_of_or_right (a := (PT.and y P Q).concl (1 :: y)) this
  have O := outer_facts I (fun z hz => (hdAR z).resolve_left hz) (child 0 (by simp))
    (child 1 (by simp))
  exact ⟨I, wR, O.1, child 0 (by simp), child 1 (by simp), O.2.1, O.2.2⟩

/-- The facts for `Mix/∧` with the conjunction in the right premise of Mix. -/
lemma ma_right {y : Addr} {P Q R : PT} (hg : Good (.mix R (.and y P Q))) :
    Inner y P Q ∧ R.WF ∧ R.concl y = none ∧ R.concl (0 :: y) = none ∧
      R.concl (1 :: y) = none ∧ Disj P.concl R.concl ∧ Disj Q.concl R.concl := by
  obtain ⟨⟨wR, -, hdRA⟩, -⟩ := id hg
  have I := hg.mix.2.inner
  have hAy : (PT.and y P Q).concl y ≠ none := by
    simpa [PT.concl] using andSeq_ne_none I.P0y I.Q1y
  have child : ∀ d, R.concl (d :: y) = none := fun d => by
    have := hg.child_none (mix_ne_none_right (t₁ := R) hAy) d
    exact eq_none_of_or_left this
  have O := outer_facts I (fun z hz => (hdRA z).resolve_right hz) (child 0) (child 1)
  exact ⟨I, wR, O.1, child 0, child 1, O.2.1, O.2.2⟩

lemma disj_mix_of {S T U : PT} (hT : ∀ z, S.concl z ≠ none → T.concl z = none)
    (hU : ∀ z, S.concl z ≠ none → U.concl z = none) : Disj S.concl (PT.mix T U).concl := by
  intro z
  by_cases hz : S.concl z = none
  · exact .inl hz
  exact .inr (by show (T.concl z).or (U.concl z) = none; rw [hT z hz, hU z hz]; rfl)

theorem sound_ma00 (hg : Good (.mix (.and y P Q) R)) :
    (PT.and y (.mix P R) Q).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        annotate (.and y (.mix P R) Q) (Sum.elim (Sum.elim fP fR) fQ) =
          annotate (.mix (.and y P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨I, wR, hRy, hR0, hR1, hdPR, hdQR⟩ := ma_left hg
  refine ⟨⟨⟨I.wP, wR, hdPR⟩, I.wQ, mix_ne_none_left I.P0y, I.Q1y, ?_, I.Qy, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · show (P.concl y).or (R.concl y) = none; rw [I.Py, hRy]; rfl
  · exact fun z => (disj_mix_of (fun z hz => (I.dPQ z).resolve_right hz)
      (fun z hz => (hdQR z).resolve_left hz) z).symm
  · exact rotv_ma00 andVal (annotate P fP) (annotate Q fQ) (annotate R fR) (ann_none hRy)
      (ann_none hR0) (ann_none hR1) (fun z => (hdQR z).imp ann_none ann_none)

theorem sound_ma01 (hg : Good (.mix (.and y P Q) R)) :
    (PT.and y P (.mix Q R)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        annotate (.and y P (.mix Q R)) (Sum.elim fP (Sum.elim fQ fR)) =
          annotate (.mix (.and y P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨I, wR, hRy, hR0, hR1, hdPR, hdQR⟩ := ma_left hg
  refine ⟨⟨I.wP, ⟨I.wQ, wR, hdQR⟩, I.P0y, mix_ne_none_left I.Q1y, I.Py, ?_, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · show (Q.concl y).or (R.concl y) = none; rw [I.Qy, hRy]; rfl
  · exact disj_mix_of (fun z hz => (I.dPQ z).resolve_left hz)
      (fun z hz => (hdPR z).resolve_left hz)
  · exact rotv_ma01 andVal (annotate P fP) (annotate Q fQ) (annotate R fR) (ann_none hRy)
      (ann_none hR0) (ann_none hR1)

theorem sound_ma10 (hg : Good (.mix R (.and y P Q))) :
    (PT.and y (.mix R P) Q).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        annotate (.and y (.mix R P) Q) (Sum.elim (Sum.elim fR fP) fQ) =
          annotate (.mix R (.and y P Q)) (Sum.elim fR (Sum.elim fP fQ)) := by
  obtain ⟨I, wR, hRy, hR0, hR1, hdPR, hdQR⟩ := ma_right hg
  refine ⟨⟨⟨wR, I.wP, fun z => (hdPR z).symm⟩, I.wQ, ?_, I.Q1y, ?_, I.Qy, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · show (R.concl (0 :: y)).or (P.concl (0 :: y)) ≠ none; rw [hR0]; exact I.P0y
  · show (R.concl y).or (P.concl y) = none; rw [I.Py, hRy]; rfl
  · exact fun z => (disj_mix_of (fun z hz => (hdQR z).resolve_left hz)
      (fun z hz => (I.dPQ z).resolve_right hz) z).symm
  · exact rotv_ma10 andVal (annotate P fP) (annotate Q fQ) (annotate R fR) (ann_none hRy)
      (ann_none hR0) (ann_none hR1)

theorem sound_ma11 (hg : Good (.mix R (.and y P Q))) :
    (PT.and y P (.mix R Q)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        annotate (.and y P (.mix R Q)) (Sum.elim fP (Sum.elim fR fQ)) =
          annotate (.mix R (.and y P Q)) (Sum.elim fR (Sum.elim fP fQ)) := by
  obtain ⟨I, wR, hRy, hR0, hR1, hdPR, hdQR⟩ := ma_right hg
  refine ⟨⟨I.wP, ⟨wR, I.wQ, fun z => (hdQR z).symm⟩, I.P0y, ?_, I.Py, ?_, ?_⟩,
    fun ι fP fQ fR => ?_⟩
  · show (R.concl (1 :: y)).or (Q.concl (1 :: y)) ≠ none; rw [hR1]; exact I.Q1y
  · show (R.concl y).or (Q.concl y) = none; rw [I.Qy, hRy]; rfl
  · exact disj_mix_of (fun z hz => (hdPR z).resolve_left hz)
      (fun z hz => (I.dPQ z).resolve_left hz)
  · exact rotv_ma11 andVal (annotate P fP) (annotate Q fQ) (annotate R fR) (ann_none hRy)
      (ann_none hR0) (ann_none hR1) (fun z => ((hdPR z).symm).imp ann_none ann_none)

theorem sound_mixComm (hg : Good (.mix P Q)) :
    (PT.mix Q P).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι),
        annotate (.mix Q P) (Sum.elim fQ fP) = annotate (.mix P Q) (Sum.elim fP fQ) := by
  obtain ⟨⟨wP, wQ, hd⟩, -⟩ := hg
  exact ⟨⟨wQ, wP, fun z => (hd z).symm⟩, fun ι fP fQ =>
    (mixOp_comm (annotate P fP) (annotate Q fQ) (fun z => (hd z).imp ann_none ann_none)).symm⟩

theorem sound_mixAssoc (hg : Good (.mix (.mix P Q) R)) :
    (PT.mix P (.mix Q R)).WF ∧
      ∀ (ι : Type) (fP : P.Wire → ι) (fQ : Q.Wire → ι) (fR : R.Wire → ι),
        annotate (.mix P (.mix Q R)) (Sum.elim fP (Sum.elim fQ fR)) =
          annotate (.mix (.mix P Q) R) (Sum.elim (Sum.elim fP fQ) fR) := by
  obtain ⟨⟨⟨wP, wQ, hdPQ⟩, wR, hd⟩, -⟩ := hg
  have hdQR : Disj Q.concl R.concl := fun z => by
    by_cases hz : Q.concl z = none
    · exact .inl hz
    exact .inr ((hd z).resolve_left (mix_ne_none_right hz))
  refine ⟨⟨wP, ⟨wQ, wR, hdQR⟩, disj_mix_of (fun z hz => (hdPQ z).resolve_left hz)
    (fun z hz => (hd z).resolve_left (mix_ne_none_left hz))⟩, fun ι fP fQ fR => ?_⟩
  exact (mixOp_assoc (annotate P fP) (annotate Q fQ) (annotate R fR)).symm

end Sound


/-! ## Readdressing

C comm and C assoc rename the addresses above a contraction. `readdress σ` renames every
address of a tree. When `σ` is a bijection commuting with the children of the principal
addresses, the net is renamed accordingly (`annotate_readdress`). -/

def PT.readdress (σ : Addr → Addr) : PT → PT
  | .one p => .one (σ p)
  | .ax p q a => .ax (σ p) (σ q) a
  | .un r x t => .un r (σ x) (t.readdress σ)
  | .and x t₁ t₂ => .and (σ x) (t₁.readdress σ) (t₂.readdress σ)
  | .mix t₁ t₂ => .mix (t₁.readdress σ) (t₂.readdress σ)

/-- Readdressing keeps the wires. -/
def PT.readdressWire (σ : Addr → Addr) : (t : PT) → (t.readdress σ).Wire ≃ t.Wire
  | .one _ => Equiv.refl Unit
  | .ax _ _ _ => Equiv.refl Unit
  | .un _ _ t => PT.readdressWire σ t
  | .and _ t₁ t₂ => Equiv.sumCongr (PT.readdressWire σ t₁) (PT.readdressWire σ t₂)
  | .mix t₁ t₂ => Equiv.sumCongr (PT.readdressWire σ t₁) (PT.readdressWire σ t₂)

section Shift

variable {α : Type} (σ : Addr ≃ Addr)

lemma axOp_shift (p q : Addr) (u v : α) :
    axOp (σ p) (σ q) u v = fun w => axOp p q u v (σ.symm w) := by
  funext w
  simp only [axOp, ← Equiv.symm_apply_eq]

lemma unOp_shift (r : URule) (x : Addr) (v : Option α) (N : Addr → Option α)
    (hσ : ∀ d, σ (d :: x) = d :: σ x) :
    unOp r (σ x) v (fun w => N (σ.symm w)) = fun w => unOp r x v N (σ.symm w) := by
  funext w
  have hin : w ∈ r.digits.map (· :: σ x) ↔ σ.symm w ∈ r.digits.map (· :: x) := by
    simp only [mem_inputs]
    refine exists_congr fun d => and_congr_right fun _ => ?_
    rw [← hσ d, Equiv.symm_apply_eq]
  simp only [unOp, ← Equiv.symm_apply_eq, hin]

lemma andOp_shift (x : Addr) (v : Option α) (L R : Addr → Option α)
    (hσ : ∀ d, σ (d :: x) = d :: σ x) :
    andOp (σ x) v (fun w => L (σ.symm w)) (fun w => R (σ.symm w)) =
      fun w => andOp x v L R (σ.symm w) := by
  funext w
  simp only [andOp, ← Equiv.symm_apply_eq, ← hσ]

lemma URule.net_shift {ι : Type} (r : URule) {x x' : Addr} {N N' : Addr → Option (Val ι)}
    (h : ∀ d ∈ r.digits, N' (d :: x') = N (d :: x)) : r.net x' N' = r.net x N := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.net, h]

lemma URule.seq_shift (r : URule) {x x' : Addr} {Γ Γ' : ASeq}
    (h : ∀ d ∈ r.digits, Γ' (d :: x') = Γ (d :: x)) : r.seq x' Γ' = r.seq x Γ := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.seq, h]

lemma andV_shift (c : α → α → α) {x x' : Addr} {L L' R R' : Addr → Option α}
    (h₀ : L' (0 :: x') = L (0 :: x)) (h₁ : R' (1 :: x') = R (1 :: x)) :
    andV c x' L' R' = andV c x L R := by
  simp only [andV, h₀, h₁]

end Shift

lemma un_shift_gen {ι : Type} (σ : Addr ≃ Addr) (r : URule) (x : Addr)
    (N : Addr → Option (Val ι)) (hx : ∀ d, σ (d :: x) = d :: σ x) :
    unOp r (σ x) (r.net (σ x) (fun w => N (σ.symm w))) (fun w => N (σ.symm w)) =
      fun w => unOp r x (r.net x N) N (σ.symm w) := by
  rw [r.net_shift (x := x) (N := N) (fun d _ => by rw [← hx d, Equiv.symm_apply_apply])]
  exact unOp_shift σ r x _ _ hx

lemma and_shift_gen {ι : Type} (σ : Addr ≃ Addr) (x : Addr) (N₁ N₂ : Addr → Option (Val ι))
    (hx : ∀ d, σ (d :: x) = d :: σ x) :
    andOp (σ x) (andNet (σ x) (fun w => N₁ (σ.symm w)) (fun w => N₂ (σ.symm w)))
        (fun w => N₁ (σ.symm w)) (fun w => N₂ (σ.symm w)) =
      fun w => andOp x (andNet x N₁ N₂) N₁ N₂ (σ.symm w) := by
  rw [andNet, andNet, andV_shift (x := x) andVal (L := N₁) (R := N₂)
    (by rw [← hx, Equiv.symm_apply_apply]) (by rw [← hx, Equiv.symm_apply_apply])]
  exact andOp_shift σ x _ _ _ hx

/-- **Readdressing renames the net.** -/
theorem annotate_readdress {ι : Type} (σ : Addr ≃ Addr) (t : PT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y)
    (f : (t.readdress σ).Wire → ι) :
    annotate (t.readdress σ) f =
      fun w => annotate t (f ∘ (PT.readdressWire σ t).symm) (σ.symm w) := by
  induction t with
  | one p =>
    funext w
    simp only [PT.readdress, annotate, oneOp, ← Equiv.symm_apply_eq]
    rfl
  | ax p q a =>
    simp only [PT.readdress, annotate]
    exact axOp_shift σ p q _ _
  | un r x t ih =>
    have e := ih (fun y hy => hσ y (.inr hy)) f
    exact (congrArg (fun M => unOp r (σ x) (r.net (σ x) M) M) e).trans
      (un_shift_gen σ r x _ (hσ x (.inl rfl)))
  | and x t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun y hy => hσ y (.inr (.inl hy))) (f ∘ Sum.inl)
    have e₂ := ih₂ (fun y hy => hσ y (.inr (.inr hy))) (f ∘ Sum.inr)
    exact (congrArg₂ (fun M₁ M₂ => andOp (σ x) (andNet (σ x) M₁ M₂) M₁ M₂) e₁ e₂).trans
      (and_shift_gen σ x _ _ (hσ x (.inl rfl)))
  | mix t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ (fun y hy => hσ y (.inl hy)) (f ∘ Sum.inl)
    have e₂ := ih₂ (fun y hy => hσ y (.inr hy)) (f ∘ Sum.inr)
    exact congrArg₂ (fun M₁ M₂ => mixOp M₁ M₂) e₁ e₂

lemma concl_readdress (σ : Addr ≃ Addr) (t : PT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) (w : Addr) :
    (t.readdress σ).concl w = t.concl (σ.symm w) := by
  rw [← fst_annotate (t.readdress σ) (fun _ => ()) w, annotate_readdress σ t hσ,
    fst_annotate]

lemma disj_shift {α β : Type} (σ : Addr ≃ Addr) (N : Addr → Option α) (M : Addr → Option β) :
    Disj (fun w => N (σ.symm w)) (fun w => M (σ.symm w)) ↔ Disj N M :=
  ⟨fun h z => by simpa using h (σ z), fun h z => h (σ.symm z)⟩

lemma wf_readdress (σ : Addr ≃ Addr) (t : PT)
    (hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y) :
    (t.readdress σ).WF ↔ t.WF := by
  induction t with
  | one p => exact Iff.rfl
  | ax p q a => exact σ.injective.ne_iff
  | un r x t ih =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc := funext (concl_readdress σ t (fun y hy => hσ y (.inr hy)))
    simp only [PT.readdress, PT.WF, ih (fun y hy => hσ y (.inr hy)), hc, Equiv.symm_apply_apply]
    rw [r.seq_shift (x := x) (Γ := t.concl) (fun d _ => by simp only [hx'])]
  | and x t₁ t₂ ih₁ ih₂ =>
    have hx' : ∀ d, σ.symm (d :: σ x) = d :: x := fun d => by
      rw [← hσ x (.inl rfl) d, Equiv.symm_apply_apply]
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inr (.inl hy))))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr (.inr hy))))
    simp only [PT.readdress, PT.WF, ih₁ (fun y hy => hσ y (.inr (.inl hy))),
      ih₂ (fun y hy => hσ y (.inr (.inr hy))), hc₁, hc₂, hx', Equiv.symm_apply_apply, disj_shift]
  | mix t₁ t₂ ih₁ ih₂ =>
    have hc₁ := funext (concl_readdress σ t₁ (fun y hy => hσ y (.inl hy)))
    have hc₂ := funext (concl_readdress σ t₂ (fun y hy => hσ y (.inr hy)))
    simp only [PT.readdress, PT.WF, ih₁ (fun y hy => hσ y (.inl hy)),
      ih₂ (fun y hy => hσ y (.inr hy)), hc₁, hc₂, disj_shift]


/-! ### Bijections below a base address -/

/-- The part of `z` below `a`, meaningful when `a <:+ z`. -/
def stemOf (a z : Addr) : List ℕ := z.take (z.length - a.length)

lemma stemOf_append (w a : Addr) : stemOf a (w ++ a) = w := by
  simp [stemOf]

/-- Permute the part of an address below `a` by `g`, applied to it read from the top. -/
def stemMap (a : Addr) (g : List ℕ → List ℕ) (z : Addr) : Addr :=
  if a <:+ z then (g (stemOf a z).reverse).reverse ++ a else z

lemma stemMap_append (a w : Addr) (g : List ℕ → List ℕ) :
    stemMap a g (w ++ a) = (g w.reverse).reverse ++ a := by
  simp [stemMap, List.suffix_append, stemOf_append]

lemma stemMap_of_not {a z : Addr} (g : List ℕ → List ℕ) (h : ¬ a <:+ z) : stemMap a g z = z := by
  simp [stemMap, h]

lemma stemMap_cone {a z : Addr} (g : List ℕ → List ℕ) (h : a <:+ z) : a <:+ stemMap a g z := by
  obtain ⟨w, rfl⟩ := h
  rw [stemMap_append]
  exact List.suffix_append _ _

lemma stemMap_cons (a : Addr) (g : List ℕ → List ℕ) (z : Addr) (d : ℕ)
    (hg : ∀ w, z = w ++ a → g (w.reverse ++ [d]) = g w.reverse ++ [d])
    (ha : a ≠ d :: z) : stemMap a g (d :: z) = d :: stemMap a g z := by
  by_cases h : a <:+ z
  · obtain ⟨w, rfl⟩ := h
    rw [show d :: (w ++ a) = (d :: w) ++ a from rfl, stemMap_append, stemMap_append,
      List.reverse_cons, hg w rfl, List.reverse_append]
    rfl
  · have h' : ¬ a <:+ d :: z := fun h'' => (List.suffix_cons_iff.mp h'').elim ha h
    rw [stemMap_of_not _ h, stemMap_of_not _ h']

/-- A bijection of addresses permuting the part below `a`. -/
def stemEquiv (a : Addr) (e : List ℕ ≃ List ℕ) : Addr ≃ Addr where
  toFun := stemMap a e
  invFun := stemMap a e.symm
  left_inv z := by
    by_cases h : a <:+ z
    · obtain ⟨w, rfl⟩ := h
      rw [stemMap_append, stemMap_append, List.reverse_reverse, Equiv.symm_apply_apply,
        List.reverse_reverse]
    · rw [stemMap_of_not _ h, stemMap_of_not _ h]
  right_inv z := by
    by_cases h : a <:+ z
    · obtain ⟨w, rfl⟩ := h
      rw [stemMap_append, stemMap_append, List.reverse_reverse, Equiv.apply_symm_apply,
        List.reverse_reverse]
    · rw [stemMap_of_not _ h, stemMap_of_not _ h]

/-- C comm: exchange the two contraction inputs `2` and `3` directly below the base. -/
def commR : List ℕ → List ℕ
  | [] => []
  | c :: v => (if c = 2 then 3 else if c = 3 then 2 else c) :: v

lemma commR_commR (r : List ℕ) : commR (commR r) = r := by
  cases r with
  | nil => rfl
  | cons c v => simp only [commR]; split_ifs <;> simp_all

def commE : List ℕ ≃ List ℕ := ⟨commR, commR, commR_commR, commR_commR⟩

lemma commR_append (r : List ℕ) (d : ℕ) (hr : r ≠ []) : commR (r ++ [d]) = commR r ++ [d] := by
  cases r with
  | nil => exact absurd rfl hr
  | cons c v => simp [commR]

/-- C assoc, `((a,b),c) ↦ (a,(b,c))`: the stems `22…`, `23…`, `3…` go to `2…`, `32…`,
`33…`. The remaining stems `2…` go to `3…` only to make a bijection; on a derivation no
address has such a stem (see `sound_ctrAssoc`). -/
def assocR : List ℕ → List ℕ
  | [] => []
  | [c] => if c = 2 then [3] else if c = 3 then [3, 3] else [c]
  | c :: e :: v => if c = 2 ∧ e = 2 then 2 :: v else if c = 2 ∧ e = 3 then 3 :: 2 :: v
      else if c = 3 then 3 :: 3 :: e :: v else if c = 2 then 3 :: e :: v else c :: e :: v

def assocR' : List ℕ → List ℕ
  | [] => []
  | [c] => if c = 3 then [2] else if c = 2 then [2, 2] else [c]
  | c :: e :: v => if c = 3 ∧ e = 2 then 2 :: 3 :: v else if c = 3 ∧ e = 3 then 3 :: v
      else if c = 3 then 2 :: e :: v else if c = 2 then 2 :: 2 :: e :: v else c :: e :: v

lemma assocR'_assocR (r : List ℕ) : assocR' (assocR r) = r := by
  rcases r with _ | ⟨c, _ | ⟨e, _ | ⟨f, v⟩⟩⟩
  · rfl
  all_goals (simp only [assocR]; split_ifs <;> simp_all [assocR'])

lemma assocR_assocR' (r : List ℕ) : assocR (assocR' r) = r := by
  rcases r with _ | ⟨c, _ | ⟨e, _ | ⟨f, v⟩⟩⟩
  · rfl
  all_goals (simp only [assocR']; split_ifs <;> simp_all [assocR])

def assocE : List ℕ ≃ List ℕ := ⟨assocR, assocR', assocR'_assocR, assocR_assocR'⟩

lemma assocR_append (r : List ℕ) (d : ℕ) (hr : r ≠ []) (h2 : r ≠ [2]) :
    assocR (r ++ [d]) = assocR r ++ [d] := by
  rcases r with _ | ⟨c, _ | ⟨e, v⟩⟩
  · exact absurd rfl hr
  · have hc : c ≠ 2 := fun h => h2 (by rw [h])
    simp only [List.cons_append, List.nil_append, assocR, hc, false_and, ite_false]
    split_ifs <;> simp
  · simp only [List.cons_append, assocR]
    split_ifs <;> simp

/-- The readdressing of C comm at `x`. -/
def commMap (x : Addr) : Addr ≃ Addr := stemEquiv x commE

/-- The readdressing of C assoc at `x`. -/
def assocMap (x : Addr) : Addr ≃ Addr := stemEquiv x assocE

lemma stemEquiv_symm_apply (a : Addr) (e : List ℕ ≃ List ℕ) (w : Addr) :
    (stemEquiv a e).symm (w ++ a) = (e.symm w.reverse).reverse ++ a := stemMap_append a w _

lemma stemEquiv_symm_cone {a z : Addr} (e : List ℕ ≃ List ℕ) (h : a <:+ z) :
    a <:+ (stemEquiv a e).symm z := stemMap_cone _ h

lemma stemEquiv_symm_of_not {a z : Addr} (e : List ℕ ≃ List ℕ) (h : ¬ a <:+ z) :
    (stemEquiv a e).symm z = z := stemMap_of_not _ h


/-! ### Sums of witnesses -/

section Ctr

variable {ι : Type}

def ctrOpt (a b : Option (Val ι)) : Option (Val ι) :=
  match a, b with
  | some v, some w => ctrVal v w
  | _, _ => none

lemma net_ctr (x : Addr) (N : Addr → Option (Val ι)) :
    URule.ctr.net x N = ctrOpt (N (2 :: x)) (N (3 :: x)) := rfl

@[simp] lemma ctrOpt_none_left (b : Option (Val ι)) : ctrOpt none b = none := rfl

@[simp] lemma ctrOpt_none_right (a : Option (Val ι)) : ctrOpt a none = none := by
  cases a <;> rfl

lemma Expansion.plus_comm {α : Type} (s t : Expansion α) : s.plus t = t.plus s := by
  simp [Expansion.plus, add_comm]

lemma Expansion.plus_assoc {α : Type} (s t u : Expansion α) :
    (s.plus t).plus u = s.plus (t.plus u) := by
  simp [Expansion.plus, add_assoc]

lemma plusTree_comm (A : Formula) (s t : Tree ι A) : plusTree A s t = plusTree A t s := by
  cases A with
  | lit a b => exact congrArg some (Expansion.plus_comm s t)
  | conj A B => exact congrArg some (Expansion.plus_comm s t)
  | top => simp only [plusTree, Expansion.plus_comm s t]
  | bot => rfl
  | disj A B => rfl

lemma ctrVal_same (A : Formula) (s t : Tree ι A) :
    ctrVal ⟨A, s⟩ ⟨A, t⟩ = (plusTree A s t).map (Sigma.mk A) := by
  simp [ctrVal]

lemma ctrVal_ne {A B : Formula} (s : Tree ι A) (t : Tree ι B) (h : B ≠ A) :
    ctrVal ⟨A, s⟩ ⟨B, t⟩ = none := by
  simp [ctrVal, h]

lemma ctrVal_comm (v w : Val ι) : ctrVal v w = ctrVal w v := by
  obtain ⟨A, s⟩ := v
  obtain ⟨B, t⟩ := w
  by_cases h : B = A
  · subst h; rw [ctrVal_same, ctrVal_same, plusTree_comm]
  · rw [ctrVal_ne _ _ h, ctrVal_ne _ _ (Ne.symm h)]

lemma ctrOpt_comm (a b : Option (Val ι)) : ctrOpt a b = ctrOpt b a := by
  cases a <;> cases b <;> simp [ctrOpt, ctrVal_comm]

lemma ctrOpt_mk (A : Formula) (s t : Tree ι A) :
    ctrOpt (some ⟨A, s⟩) (some ⟨A, t⟩) = (plusTree A s t).map (Sigma.mk A) := ctrVal_same A s t

lemma ctrOpt_assoc (a b c : Option (Val ι)) :
    ctrOpt (ctrOpt a b) c = ctrOpt a (ctrOpt b c) := by
  rcases a with _ | ⟨A, s⟩
  · simp
  rcases b with _ | ⟨B, t⟩
  · simp
  rcases c with _ | ⟨C, u⟩
  · simp
  by_cases hB : B = A
  · subst hB
    by_cases hC : C = B
    · subst hC
      rw [ctrOpt_mk, ctrOpt_mk]
      cases C with
      | lit a b =>
        have e1 : (plusTree (.lit a b) s t).map (Sigma.mk (.lit a b)) =
            some (Sigma.mk (Formula.lit a b) (Expansion.plus s t)) := rfl
        have e2 : (plusTree (.lit a b) t u).map (Sigma.mk (.lit a b)) =
            some (Sigma.mk (Formula.lit a b) (Expansion.plus t u)) := rfl
        rw [e1, e2]
        exact (ctrOpt_mk (Formula.lit a b) (Expansion.plus s t) u).trans
          ((congrArg (fun z => Option.map (Sigma.mk (Formula.lit a b)) (some z))
            (Expansion.plus_assoc s t u)).trans (ctrOpt_mk (Formula.lit a b) s (Expansion.plus t u)).symm)
      | conj P Q =>
        have e1 : (plusTree (.conj P Q) s t).map (Sigma.mk (.conj P Q)) =
            some (Sigma.mk (Formula.conj P Q) (Expansion.plus s t)) := rfl
        have e2 : (plusTree (.conj P Q) t u).map (Sigma.mk (.conj P Q)) =
            some (Sigma.mk (Formula.conj P Q) (Expansion.plus t u)) := rfl
        rw [e1, e2]
        exact (ctrOpt_mk (Formula.conj P Q) (Expansion.plus s t) u).trans
          ((congrArg (fun z => Option.map (Sigma.mk (Formula.conj P Q)) (some z))
            (Expansion.plus_assoc s t u)).trans (ctrOpt_mk (Formula.conj P Q) s (Expansion.plus t u)).symm)
      | top =>
        cases h : pol.wide <;> simp only [plusTree, h, Bool.false_eq_true, ↓reduceIte]
        · rfl
        · change ctrOpt (some ⟨top,Expansion.plus s t⟩) (some ⟨top,u⟩) =
            ctrOpt (some ⟨top,s⟩) (some ⟨top,Expansion.plus t u⟩)
          refine (ctrOpt_mk top (Expansion.plus s t) u).trans (Eq.trans ?_
            (ctrOpt_mk top s (Expansion.plus t u)).symm)
          simp only [plusTree,h,↓reduceIte]
          exact congrArg (fun a : Expansion ι => some (⟨top,a⟩ : Val ι)) (Expansion.plus_assoc s t u)
      | bot => rfl
      | disj P Q => rfl
    · rw [show ctrOpt (some ⟨B, t⟩) (some ⟨C, u⟩) = none from ctrVal_ne _ _ hC, ctrOpt_none_right,
        ctrOpt_mk]
      cases plusTree B s t with
      | none => rfl
      | some w => exact ctrVal_ne _ _ hC
  · rw [show ctrOpt (some ⟨A, s⟩) (some ⟨B, t⟩) = none from ctrVal_ne _ _ hB, ctrOpt_none_left]
    by_cases hC : C = B
    · subst hC
      rw [ctrOpt_mk]
      cases plusTree C t u with
      | none => rfl
      | some w => exact (ctrVal_ne _ _ hB).symm
    · rw [show ctrOpt (some ⟨B, t⟩) (some ⟨C, u⟩) = none from ctrVal_ne _ _ hC, ctrOpt_none_right]

end Ctr

lemma ctr_seq_ne_none {x : Addr} {Γ : ASeq} (h : URule.ctr.seq x Γ ≠ none) :
    ∃ A, Γ (2 :: x) = some A ∧ Γ (3 :: x) = some A ∧ contractible A = true := by
  simp only [URule.seq] at h
  split at h
  · rename_i A B h2 h3
    split_ifs at h with hc
    · exact ⟨A, h2, hc.1 ▸ h3, hc.2⟩
    · exact absurd rfl h
  · exact absurd rfl h

lemma ctr_seq_eq {x : Addr} {Γ : ASeq} {A : Formula} (h2 : Γ (2 :: x) = some A)
    (h3 : Γ (3 :: x) = some A) (hc : contractible A = true) : URule.ctr.seq x Γ = some A := by
  simp [URule.seq, h2, h3, hc]

/-- Nothing else lies below the principal address of a good unary rule. -/
lemma Good.cone_none {r : URule} {x : Addr} {t : PT} (hg : Good (.un r x t)) {v : Addr}
    (hv : x <:+ v) (hne : v ≠ x) (hin : v ∉ r.digits.map (· :: x)) : t.concl v = none := by
  by_contra h
  have h1 : (PT.un r x t).concl v ≠ none := by simpa [PT.concl, unOp, hne, hin] using h
  exact hne (hg.2 x v hg.un_seq h1 hv).symm

section CtrSound

variable {x : Addr} {t : PT}

lemma mem_ctr_inputs {x w : Addr} :
    w ∈ URule.ctr.digits.map (· :: x) ↔ w = 2 :: x ∨ w = 3 :: x := by
  simp [URule.digits]

lemma commMap_symm_cone {x w : Addr} (h : x <:+ w) : x <:+ (commMap x).symm w :=
  stemEquiv_symm_cone _ h

lemma commMap_symm_of_not {x w : Addr} (h : ¬ x <:+ w) : (commMap x).symm w = w :=
  stemEquiv_symm_of_not _ h

lemma commMap_symm_two (x : Addr) : (commMap x).symm (2 :: x) = 3 :: x := by
  simpa [commMap, commE, commR] using stemEquiv_symm_apply x commE [2]

lemma commMap_symm_three (x : Addr) : (commMap x).symm (3 :: x) = 2 :: x := by
  simpa [commMap, commE, commR] using stemEquiv_symm_apply x commE [3]

lemma commMap_symm_self (x : Addr) : (commMap x).symm x = x := by
  simpa [commMap, commE, commR] using stemEquiv_symm_apply x commE []

theorem sound_ctrComm (hg : Good (.un .ctr x t)) :
    (PT.un .ctr x (t.readdress (commMap x))).WF ∧
      ∀ (ι : Type) (f : (t.readdress (commMap x)).Wire → ι),
        annotate (.un .ctr x (t.readdress (commMap x))) f =
          annotate (.un .ctr x t) (f ∘ (PT.readdressWire (commMap x) t).symm) := by
  have hσ : ∀ y, t.Principals y → ∀ d, commMap x (d :: y) = d :: commMap x y := by
    intro y hy d
    have hy' := hg.not_principal_above (d := 2) (by simp [URule.digits]) hy
    refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
      (fun h => hy' (h ▸ List.suffix_cons d y))
    intro h0
    rw [List.reverse_eq_nil_iff] at h0
    subst h0
    exact hy' (by simp [hw])
  have hc := funext (concl_readdress (commMap x) t hσ)
  obtain ⟨⟨wt, hs, hx⟩, -⟩ := id hg
  obtain ⟨A, h2, h3, hA⟩ := ctr_seq_ne_none hs
  refine ⟨⟨(wf_readdress _ t hσ).mpr wt, ?_, ?_⟩, fun ι f => ?_⟩
  · rw [hc, ctr_seq_eq (A := A) (by simp only [commMap_symm_two, h3])
      (by simp only [commMap_symm_three, h2]) hA]
    simp
  · rw [hc]; simp only [commMap_symm_self, hx]
  · have e := annotate_readdress (commMap x) t hσ f
    refine (congrArg (fun M => unOp .ctr x (URule.ctr.net x M) M) e).trans ?_
    show _ = unOp .ctr x (URule.ctr.net x (annotate t (f ∘ (PT.readdressWire (commMap x) t).symm)))
      (annotate t (f ∘ (PT.readdressWire (commMap x) t).symm))
    have hN : ∀ v, x <:+ v → v ≠ x → v ∉ URule.ctr.digits.map (· :: x) →
        annotate t (f ∘ (PT.readdressWire (commMap x) t).symm) v = none :=
      fun v h1 h2 h3 => ann_none (hg.cone_none h1 h2 h3)
    generalize annotate t (f ∘ (PT.readdressWire (commMap x) t).symm) = N at hN ⊢
    have hval : URule.ctr.net x (fun w => N ((commMap x).symm w)) = URule.ctr.net x N := by
      rw [net_ctr, net_ctr, commMap_symm_two, commMap_symm_three, ctrOpt_comm]
    funext w
    by_cases hwx : w = x
    · subst hwx; simp only [unOp_self, hval]
    by_cases hin : w ∈ URule.ctr.digits.map (· :: x)
    · rw [unOp_input _ _ hin, unOp_input _ _ hin]
    rw [unOp_of_ne _ _ hwx hin, unOp_of_ne _ _ hwx hin]
    by_cases hc : x <:+ w
    · rw [hN w hc hwx hin]
      refine hN _ (commMap_symm_cone hc) ?_ ?_
      · intro h
        exact hwx ((commMap x).symm.injective (h.trans (commMap_symm_self x).symm))
      · rw [mem_ctr_inputs] at hin ⊢
        rintro (h | h)
        · exact hin (.inr ((commMap x).symm.injective (h.trans (commMap_symm_three x).symm)))
        · exact hin (.inl ((commMap x).symm.injective (h.trans (commMap_symm_two x).symm)))
    · rw [commMap_symm_of_not hc]


lemma assocMap_symm_cone {x w : Addr} (h : x <:+ w) : x <:+ (assocMap x).symm w :=
  stemEquiv_symm_cone _ h

lemma assocMap_symm_of_not {x w : Addr} (h : ¬ x <:+ w) : (assocMap x).symm w = w :=
  stemEquiv_symm_of_not _ h

lemma assocMap_symm_self (x : Addr) : (assocMap x).symm x = x := by
  simpa [assocMap, assocE, assocR'] using stemEquiv_symm_apply x assocE []

lemma assocMap_symm_2 (x : Addr) : (assocMap x).symm (2 :: x) = 2 :: 2 :: x := by
  simpa [assocMap, assocE, assocR'] using stemEquiv_symm_apply x assocE [2]

lemma assocMap_symm_23 (x : Addr) : (assocMap x).symm (2 :: 3 :: x) = 3 :: 2 :: x := by
  simpa [assocMap, assocE, assocR'] using stemEquiv_symm_apply x assocE [2, 3]

lemma assocMap_symm_33 (x : Addr) : (assocMap x).symm (3 :: 3 :: x) = 3 :: x := by
  simpa [assocMap, assocE, assocR'] using stemEquiv_symm_apply x assocE [3, 3]

lemma assocMap_symm_3 (x : Addr) : (assocMap x).symm (3 :: x) = 2 :: x := by
  simpa [assocMap, assocE, assocR'] using stemEquiv_symm_apply x assocE [3]

lemma ne_of_length_ne {a b : Addr} (h : a.length ≠ b.length) : a ≠ b := fun e => h (congrArg _ e)

theorem sound_ctrAssoc (hg : Good (.un .ctr x (.un .ctr (2 :: x) t))) :
    (PT.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x)))).WF ∧
      ∀ (ι : Type) (f : (t.readdress (assocMap x)).Wire → ι),
        annotate (.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x)))) f =
          annotate (.un .ctr x (.un .ctr (2 :: x) t)) (f ∘ (PT.readdressWire (assocMap x) t).symm) := by
  have hgS := hg.un
  have hσ : ∀ y, t.Principals y → ∀ d, assocMap x (d :: y) = d :: assocMap x y := by
    intro y hy d
    have hy' := hgS.not_principal_above (d := 2) (by simp [URule.digits]) hy
    refine stemMap_cons x assocR y d (fun w hw => assocR_append _ d ?_ ?_)
      (fun h => hy' ((h ▸ List.suffix_cons d y).trans (List.suffix_cons 2 x)))
    · intro h0
      rw [List.reverse_eq_nil_iff] at h0
      subst h0
      exact hy' (by simp [hw])
    · intro h0
      have : w = [2] := by simpa using congrArg List.reverse h0
      subst this
      exact hy' (by simp [hw])
  have hc := funext (concl_readdress (assocMap x) t hσ)
  -- facts of the two contractions
  obtain ⟨⟨⟨wt, hs2, hf2⟩, hs, hfx⟩, -⟩ := id hg
  obtain ⟨A, h22, h32, hA⟩ := ctr_seq_ne_none hs2
  have n32 : (3 :: x : Addr) ≠ 2 :: x := by simp
  have n3in : (3 :: x : Addr) ∉ URule.ctr.digits.map (· :: 2 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nxin : (x : Addr) ∉ URule.ctr.digits.map (· :: 2 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nx2 : (x : Addr) ≠ 2 :: x := ne_of_length_ne (by simp only [List.length_cons]; omega)
  have hS2 : (PT.un .ctr (2 :: x) t).concl (2 :: x) = some A := by
    simp only [PT.concl, unOp_self]; exact ctr_seq_eq h22 h32 hA
  have hS3 : (PT.un .ctr (2 :: x) t).concl (3 :: x) = t.concl (3 :: x) := by
    simp only [PT.concl]; exact unOp_of_ne _ _ n32 n3in
  obtain ⟨B, hB2, hB3, -⟩ := ctr_seq_ne_none hs
  have h3 : t.concl (3 :: x) = some A := by
    rw [← hS3, hB3, ← hB2, hS2]
  have hx : t.concl x = none := by
    simp only [PT.concl] at hfx; rwa [unOp_of_ne _ _ nx2 nxin] at hfx
  have hcone : ∀ v, x <:+ v → v ≠ 2 :: 2 :: x → v ≠ 3 :: 2 :: x → v ≠ 3 :: x →
      t.concl v = none := by
    intro v hv h1 h2 h3'
    by_cases hvx : v = x
    · subst hvx; exact hx
    by_cases hv2 : v = 2 :: x
    · subst hv2; exact hf2
    have hin : v ∉ URule.ctr.digits.map (· :: x) := by rw [mem_ctr_inputs]; tauto
    have := hg.cone_none hv hvx hin
    simp only [PT.concl] at this
    rwa [unOp_of_ne _ _ hv2 (by rw [mem_ctr_inputs]; tauto)] at this
  have s2 := assocMap_symm_2 x
  have s23 := assocMap_symm_23 x
  have s33 := assocMap_symm_33 x
  have s3 := assocMap_symm_3 x
  have sx := assocMap_symm_self x
  have hT3 : (PT.un .ctr (3 :: x) (t.readdress (assocMap x))).concl (3 :: x) = some A := by
    simp only [PT.concl, unOp_self]
    rw [hc]; exact ctr_seq_eq (by simp only [s23, h32]) (by simp only [s33, h3]) hA
  have n2in : (2 :: x : Addr) ∉ URule.ctr.digits.map (· :: 3 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nxin3 : (x : Addr) ∉ URule.ctr.digits.map (· :: 3 :: x) := by
    rw [mem_ctr_inputs]
    exact fun h => h.elim (ne_of_length_ne (by simp only [List.length_cons]; omega)) (ne_of_length_ne (by simp only [List.length_cons]; omega))
  have nx3 : (x : Addr) ≠ 3 :: x := ne_of_length_ne (by simp only [List.length_cons]; omega)
  have hT2 : (PT.un .ctr (3 :: x) (t.readdress (assocMap x))).concl (2 :: x) = some A := by
    simp only [PT.concl]
    rw [unOp_of_ne _ _ (Ne.symm n32) n2in, hc]
    simp only [s2, h22]
  refine ⟨⟨⟨(wf_readdress _ t hσ).mpr wt, ?_, ?_⟩, ?_, ?_⟩, fun ι f => ?_⟩
  · rw [hc, ctr_seq_eq (A := A) (by simp only [s23, h32]) (by simp only [s33, h3]) hA]; simp
  · rw [hc]; simp only [s3, hf2]
  · rw [ctr_seq_eq hT2 hT3 hA]; simp
  · simp only [PT.concl]
    rw [unOp_of_ne _ _ nx3 nxin3, hc]
    simp only [sx, hx]
  · have e := annotate_readdress (assocMap x) t hσ f
    refine (congrArg (fun M => unOp .ctr x
      (URule.ctr.net x (unOp .ctr (3 :: x) (URule.ctr.net (3 :: x) M) M))
      (unOp .ctr (3 :: x) (URule.ctr.net (3 :: x) M) M)) e).trans ?_
    show _ = unOp .ctr x
      (URule.ctr.net x (unOp .ctr (2 :: x)
        (URule.ctr.net (2 :: x) (annotate t (f ∘ (PT.readdressWire (assocMap x) t).symm)))
        (annotate t (f ∘ (PT.readdressWire (assocMap x) t).symm))))
      (unOp .ctr (2 :: x)
        (URule.ctr.net (2 :: x) (annotate t (f ∘ (PT.readdressWire (assocMap x) t).symm)))
        (annotate t (f ∘ (PT.readdressWire (assocMap x) t).symm)))
    have hN : ∀ v, x <:+ v → v ≠ 2 :: 2 :: x → v ≠ 3 :: 2 :: x → v ≠ 3 :: x →
        annotate t (f ∘ (PT.readdressWire (assocMap x) t).symm) v = none :=
      fun v h1 h2 h3 h4 => ann_none (hcone v h1 h2 h3 h4)
    generalize annotate t (f ∘ (PT.readdressWire (assocMap x) t).symm) = N at hN ⊢
    have hM'2 : unOp .ctr (3 :: x) (URule.ctr.net (3 :: x) (fun w => N ((assocMap x).symm w)))
        (fun w => N ((assocMap x).symm w)) (2 :: x) = N (2 :: 2 :: x) := by
      rw [unOp_of_ne _ _ (Ne.symm n32) n2in, s2]
    have hM'3 : unOp .ctr (3 :: x) (URule.ctr.net (3 :: x) (fun w => N ((assocMap x).symm w)))
        (fun w => N ((assocMap x).symm w)) (3 :: x) = ctrOpt (N (3 :: 2 :: x)) (N (3 :: x)) := by
      rw [unOp_self, net_ctr, s23, s33]
    have hM2 : unOp .ctr (2 :: x) (URule.ctr.net (2 :: x) N) N (2 :: x) =
        ctrOpt (N (2 :: 2 :: x)) (N (3 :: 2 :: x)) := by
      rw [unOp_self, net_ctr]
    have hM3 : unOp .ctr (2 :: x) (URule.ctr.net (2 :: x) N) N (3 :: x) = N (3 :: x) :=
      unOp_of_ne _ _ n32 n3in
    have hval : URule.ctr.net x (unOp .ctr (3 :: x) (URule.ctr.net (3 :: x)
        (fun w => N ((assocMap x).symm w))) (fun w => N ((assocMap x).symm w))) =
        URule.ctr.net x (unOp .ctr (2 :: x) (URule.ctr.net (2 :: x) N) N) := by
      show ctrOpt
          (unOp .ctr (3 :: x) (URule.ctr.net (3 :: x) (fun w => N ((assocMap x).symm w)))
            (fun w => N ((assocMap x).symm w)) (2 :: x))
          (unOp .ctr (3 :: x) (URule.ctr.net (3 :: x) (fun w => N ((assocMap x).symm w)))
            (fun w => N ((assocMap x).symm w)) (3 :: x)) =
        ctrOpt (unOp .ctr (2 :: x) (URule.ctr.net (2 :: x) N) N (2 :: x))
          (unOp .ctr (2 :: x) (URule.ctr.net (2 :: x) N) N (3 :: x))
      rw [hM'2, hM'3, hM2, hM3, ctrOpt_assoc]
    funext w
    by_cases hwx : w = x
    · subst hwx; simp only [unOp_self, hval]
    by_cases hin : w ∈ URule.ctr.digits.map (· :: x)
    · rw [unOp_input _ _ hin, unOp_input _ _ hin]
    rw [unOp_of_ne _ _ hwx hin, unOp_of_ne _ _ hwx hin]
    rw [mem_ctr_inputs] at hin
    have hw2 : w ≠ 2 :: x := fun h => hin (.inl h)
    have hw3 : w ≠ 3 :: x := fun h => hin (.inr h)
    by_cases hc : x <:+ w
    · have lhs : unOp .ctr (3 :: x) (URule.ctr.net (3 :: x) (fun w => N ((assocMap x).symm w)))
          (fun w => N ((assocMap x).symm w)) w = none := by
        by_cases hin3 : w ∈ URule.ctr.digits.map (· :: 3 :: x)
        · exact unOp_input _ _ hin3
        rw [unOp_of_ne _ _ hw3 hin3]
        rw [mem_ctr_inputs] at hin3
        refine hN _ (assocMap_symm_cone hc) ?_ ?_ ?_
        · intro h; exact hw2 ((assocMap x).symm.injective (h.trans s2.symm))
        · intro h; exact hin3 (.inl ((assocMap x).symm.injective (h.trans s23.symm)))
        · intro h; exact hin3 (.inr ((assocMap x).symm.injective (h.trans s33.symm)))
      have rhs : unOp .ctr (2 :: x) (URule.ctr.net (2 :: x) N) N w = none := by
        by_cases hin2 : w ∈ URule.ctr.digits.map (· :: 2 :: x)
        · exact unOp_input _ _ hin2
        rw [unOp_of_ne _ _ hw2 hin2]
        rw [mem_ctr_inputs] at hin2
        exact hN w hc (fun h => hin2 (.inl h)) (fun h => hin2 (.inr h)) hw3
      rw [lhs, rhs]
    · have hin2 : w ∉ URule.ctr.digits.map (· :: 2 :: x) := by
        rw [mem_ctr_inputs]
        rintro (h | h) <;> exact hc (h ▸ (List.suffix_cons _ _).trans (List.suffix_cons _ _))
      have hin3 : w ∉ URule.ctr.digits.map (· :: 3 :: x) := by
        rw [mem_ctr_inputs]
        rintro (h | h) <;> exact hc (h ▸ (List.suffix_cons _ _).trans (List.suffix_cons _ _))
      rw [unOp_of_ne _ _ hw2 hin2, unOp_of_ne _ _ hw3 hin3, assocMap_symm_of_not hc]

end CtrSound


/-! ## The permutation relation and its soundness -/

/-- The root permutation steps: the 24 families of `LKSTAR.md`, from a good tree. -/
inductive RStep : PT → PT → Prop
  /-- Two unary rules at independent addresses (10 families). -/
  | uu {r s : URule} {x y : Addr} {t : PT} : Indep x y → Good (.un r x (.un s y t)) →
      RStep (.un r x (.un s y t)) (.un s y (.un r x t))
  /-- A unary rule below Mix, from the left or right premise (4 families). -/
  | mixL {s : URule} {y : Addr} {P Q : PT} : Good (.mix (.un s y P) Q) →
      RStep (.mix (.un s y P) Q) (.un s y (.mix P Q))
  | mixR {s : URule} {y : Addr} {P Q : PT} : Good (.mix P (.un s y Q)) →
      RStep (.mix P (.un s y Q)) (.un s y (.mix P Q))
  /-- A unary rule below a conjunction at an independent address (4 families). -/
  | andL {s : URule} {x y : Addr} {P Q : PT} : Indep x y → Good (.and x (.un s y P) Q) →
      RStep (.and x (.un s y P) Q) (.un s y (.and x P Q))
  | andR {s : URule} {x y : Addr} {P Q : PT} : Indep x y → Good (.and x P (.un s y Q)) →
      RStep (.and x P (.un s y Q)) (.un s y (.and x P Q))
  /-- `∧/∧`: the lower conjunction moves into the branch holding its conjunct. -/
  | aa00 {x y : Addr} {P Q R : PT} : Indep x y → P.concl (0 :: x) ≠ none →
      Good (.and x (.and y P Q) R) → RStep (.and x (.and y P Q) R) (.and y (.and x P R) Q)
  | aa01 {x y : Addr} {P Q R : PT} : Indep x y → Q.concl (0 :: x) ≠ none →
      Good (.and x (.and y P Q) R) → RStep (.and x (.and y P Q) R) (.and y P (.and x Q R))
  | aa10 {x y : Addr} {P Q R : PT} : Indep x y → P.concl (1 :: x) ≠ none →
      Good (.and x R (.and y P Q)) → RStep (.and x R (.and y P Q)) (.and y (.and x R P) Q)
  | aa11 {x y : Addr} {P Q R : PT} : Indep x y → Q.concl (1 :: x) ≠ none →
      Good (.and x R (.and y P Q)) → RStep (.and x R (.and y P Q)) (.and y P (.and x R Q))
  /-- `∧/Mix`: Mix moves into either premise of a conjunction. -/
  | ma00 {y : Addr} {P Q R : PT} : Good (.mix (.and y P Q) R) →
      RStep (.mix (.and y P Q) R) (.and y (.mix P R) Q)
  | ma01 {y : Addr} {P Q R : PT} : Good (.mix (.and y P Q) R) →
      RStep (.mix (.and y P Q) R) (.and y P (.mix Q R))
  | ma10 {y : Addr} {P Q R : PT} : Good (.mix R (.and y P Q)) →
      RStep (.mix R (.and y P Q)) (.and y (.mix R P) Q)
  | ma11 {y : Addr} {P Q R : PT} : Good (.mix R (.and y P Q)) →
      RStep (.mix R (.and y P Q)) (.and y P (.mix R Q))
  /-- Mix is commutative and associative. -/
  | mixComm {P Q : PT} : Good (.mix P Q) → RStep (.mix P Q) (.mix Q P)
  | mixAssoc {P Q R : PT} : Good (.mix (.mix P Q) R) → RStep (.mix (.mix P Q) R) (.mix P (.mix Q R))
  /-- Contraction is commutative: exchange the two inputs and everything above them. -/
  | ctrComm {x : Addr} {t : PT} : Good (.un .ctr x t) →
      RStep (.un .ctr x t) (.un .ctr x (t.readdress (commMap x)))
  /-- Contraction is associative: `((a,b),c)` becomes `(a,(b,c))`, with the addresses above
  moved accordingly. -/
  | ctrAssoc {x : Addr} {t : PT} : Good (.un .ctr x (.un .ctr (2 :: x) t)) →
      RStep (.un .ctr x (.un .ctr (2 :: x) t))
        (.un .ctr x (.un .ctr (3 :: x) (t.readdress (assocMap x))))


/-- The permutation steps: root steps in any proof context. -/
inductive Step : PT → PT → Prop
  | root {t t' : PT} : RStep t t' → Step t t'
  | un {r : URule} {x : Addr} {t t' : PT} : Step t t' → Step (.un r x t) (.un r x t')
  | andL {x : Addr} {t t' u : PT} : Step t t' → Step (.and x t u) (.and x t' u)
  | andR {x : Addr} {t u u' : PT} : Step u u' → Step (.and x t u) (.and x t u')
  | mixL {t t' u : PT} : Step t t' → Step (.mix t u) (.mix t' u)
  | mixR {t u u' : PT} : Step u u' → Step (.mix t u) (.mix t u')

/-- Equivalence under the 24 permutation families. -/
def PermEq : PT → PT → Prop := Relation.EqvGen Step

/-- Expansion nets of the same addressed sequent, up to one bijection of wires. -/
def NetIso {ι κ : Type} (N : Addr → Option (Val ι)) (M : Addr → Option (Val κ)) : Prop :=
  ∃ e : ι ≃ κ, ∀ z, (N z).map (Val.rename e) = M z

lemma annotate_congr {ι : Type} {t : PT} {f g : t.Wire → ι} (h : ∀ w, f w = g w) :
    annotate t f = annotate t g := by
  rw [funext h]

/-- `(α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β`. -/
def swapRight (α β γ : Type) : (α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β where
  toFun | .inl (.inl a) => .inl (.inl a) | .inl (.inr b) => .inr b | .inr c => .inl (.inr c)
  invFun | .inl (.inl a) => .inl (.inl a) | .inl (.inr c) => .inr c | .inr b => .inl (.inr b)
  left_inv w := by rcases w with (a | b) | c <;> rfl
  right_inv w := by rcases w with (a | c) | b <;> rfl

/-- `γ ⊕ (α ⊕ β) ≃ α ⊕ (γ ⊕ β)`. -/
def swapLeft (α β γ : Type) : γ ⊕ (α ⊕ β) ≃ α ⊕ (γ ⊕ β) where
  toFun | .inl c => .inr (.inl c) | .inr (.inl a) => .inl a | .inr (.inr b) => .inr (.inr b)
  invFun | .inl a => .inr (.inl a) | .inr (.inl c) => .inl c | .inr (.inr b) => .inr (.inr b)
  left_inv w := by rcases w with c | a | b <;> rfl
  right_inv w := by rcases w with a | c | b <;> rfl

/-- **Soundness of the root steps**: the result is well-formed and has the same net. -/
theorem RStep.sound {t t' : PT} (h : RStep t t') : Good t ∧ t'.WF ∧ AnnEq t t' := by
  cases h with
  | uu hi hg => exact ⟨hg, (sound_uu hi hg).1, Equiv.refl _, fun ι f => (sound_uu hi hg).2 ι f⟩
  | mixL hg => exact ⟨hg, (sound_mixL hg).1, Equiv.refl _, fun ι f => (sound_mixL hg).2 ι f⟩
  | mixR hg => exact ⟨hg, (sound_mixR hg).1, Equiv.refl _, fun ι f => (sound_mixR hg).2 ι f⟩
  | andL hi hg => exact ⟨hg, (sound_andL hi hg).1, Equiv.refl _, fun ι f => (sound_andL hi hg).2 ι f⟩
  | andR hi hg => exact ⟨hg, (sound_andR hi hg).1, Equiv.refl _, fun ι f => (sound_andR hi hg).2 ι f⟩
  | aa00 hi hP hg =>
    refine ⟨hg, (sound_aa00 hi hP hg).1, swapRight _ _ _, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_aa00 hi hP hg).2 ι
      (f ∘ Sum.inl ∘ Sum.inl) (f ∘ Sum.inr) (f ∘ Sum.inl ∘ Sum.inr)).trans
      (annotate_congr (fun w => ?_)))
    · rcases w with (a | b) | c <;> rfl
    · rcases w with (a | b) | c <;> rfl
  | aa01 hi hQ hg =>
    refine ⟨hg, (sound_aa01 hi hQ hg).1, Equiv.sumAssoc _ _ _, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_aa01 hi hQ hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr)).trans
      (annotate_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with (a | b) | c <;> rfl
  | aa10 hi hP hg =>
    refine ⟨hg, (sound_aa10 hi hP hg).1, (Equiv.sumAssoc _ _ _).symm, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_aa10 hi hP hg).2 ι
      (f ∘ Sum.inl ∘ Sum.inr) (f ∘ Sum.inr) (f ∘ Sum.inl ∘ Sum.inl)).trans
      (annotate_congr (fun w => ?_)))
    · rcases w with (a | b) | c <;> rfl
    · rcases w with a | b | c <;> rfl
  | aa11 hi hQ hg =>
    refine ⟨hg, (sound_aa11 hi hQ hg).1, swapLeft _ _ _, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_aa11 hi hQ hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr) (f ∘ Sum.inr ∘ Sum.inl)).trans
      (annotate_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with a | b | c <;> rfl
  | ma00 hg =>
    refine ⟨hg, (sound_ma00 hg).1, swapRight _ _ _, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_ma00 hg).2 ι
      (f ∘ Sum.inl ∘ Sum.inl) (f ∘ Sum.inr) (f ∘ Sum.inl ∘ Sum.inr)).trans
      (annotate_congr (fun w => ?_)))
    · rcases w with (a | b) | c <;> rfl
    · rcases w with (a | b) | c <;> rfl
  | ma01 hg =>
    refine ⟨hg, (sound_ma01 hg).1, Equiv.sumAssoc _ _ _, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_ma01 hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr)).trans
      (annotate_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with (a | b) | c <;> rfl
  | ma10 hg =>
    refine ⟨hg, (sound_ma10 hg).1, (Equiv.sumAssoc _ _ _).symm, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_ma10 hg).2 ι
      (f ∘ Sum.inl ∘ Sum.inr) (f ∘ Sum.inr) (f ∘ Sum.inl ∘ Sum.inl)).trans
      (annotate_congr (fun w => ?_)))
    · rcases w with (a | b) | c <;> rfl
    · rcases w with a | b | c <;> rfl
  | ma11 hg =>
    refine ⟨hg, (sound_ma11 hg).1, swapLeft _ _ _, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_ma11 hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr) (f ∘ Sum.inr ∘ Sum.inl)).trans
      (annotate_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with a | b | c <;> rfl
  | mixComm hg =>
    refine ⟨hg, (sound_mixComm hg).1, Equiv.sumComm _ _, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_mixComm hg).2 ι
      (f ∘ Sum.inr) (f ∘ Sum.inl)).trans (annotate_congr (fun w => ?_)))
    · rcases w with a | b <;> rfl
    · rcases w with a | b <;> rfl
  | ctrComm hg =>
    exact ⟨hg, (sound_ctrComm hg).1, (PT.readdressWire _ _).symm, fun ι f => (sound_ctrComm hg).2 ι f⟩
  | ctrAssoc hg =>
    exact ⟨hg, (sound_ctrAssoc hg).1, (PT.readdressWire _ _).symm,
      fun ι f => (sound_ctrAssoc hg).2 ι f⟩
  | mixAssoc hg =>
    refine ⟨hg, (sound_mixAssoc hg).1, Equiv.sumAssoc _ _ _, fun ι f => ?_⟩
    refine (annotate_congr (fun w => ?_)).trans (((sound_mixAssoc hg).2 ι
      (f ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inl) (f ∘ Sum.inr ∘ Sum.inr)).trans
      (annotate_congr (fun w => ?_)))
    · rcases w with a | b | c <;> rfl
    · rcases w with (a | b) | c <;> rfl


section AnnEqLemmas

variable {t t' t'' u : PT}

lemma AnnEq.refl (t : PT) : AnnEq t t := ⟨Equiv.refl _, fun _ _ => rfl⟩

lemma AnnEq.symm (h : AnnEq t t') : AnnEq t' t := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun ι f => ?_⟩
  exact ((he ι (f ∘ e.symm)).trans (annotate_congr (fun w => by simp))).symm

lemma AnnEq.trans (h₁ : AnnEq t t') (h₂ : AnnEq t' t'') : AnnEq t t'' := by
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun ι f => (h₂ ι f).trans (h₁ ι (f ∘ e₂))⟩

lemma AnnEq.concl (h : AnnEq t t') : t'.concl = t.concl := by
  obtain ⟨e, he⟩ := h
  funext z
  rw [← fst_annotate t' id z, he, fst_annotate]

lemma AnnEq.un {r : URule} {x : Addr} (h : AnnEq t t') : AnnEq (.un r x t) (.un r x t') := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι f => congrArg (fun M => unOp r x (r.net x M) M) (he ι f)⟩

lemma AnnEq.andL {x : Addr} (h : AnnEq t t') : AnnEq (.and x t u) (.and x t' u) := by
  obtain ⟨e, he⟩ := h
  exact ⟨Equiv.sumCongr e (Equiv.refl _), fun ι f => congrArg (fun M =>
    andOp x (andNet x M (annotate u (f ∘ Sum.inr))) M (annotate u (f ∘ Sum.inr)))
    (he ι (f ∘ Sum.inl))⟩

lemma AnnEq.andR {x : Addr} (h : AnnEq t t') : AnnEq (.and x u t) (.and x u t') := by
  obtain ⟨e, he⟩ := h
  exact ⟨Equiv.sumCongr (Equiv.refl _) e, fun ι f => congrArg (fun M =>
    andOp x (andNet x (annotate u (f ∘ Sum.inl)) M) (annotate u (f ∘ Sum.inl)) M)
    (he ι (f ∘ Sum.inr))⟩

lemma AnnEq.mixL (h : AnnEq t t') : AnnEq (.mix t u) (.mix t' u) := by
  obtain ⟨e, he⟩ := h
  exact ⟨Equiv.sumCongr e (Equiv.refl _), fun ι f =>
    congrArg (fun M => mixOp M (annotate u (f ∘ Sum.inr))) (he ι (f ∘ Sum.inl))⟩

lemma AnnEq.mixR (h : AnnEq t t') : AnnEq (.mix u t) (.mix u t') := by
  obtain ⟨e, he⟩ := h
  exact ⟨Equiv.sumCongr (Equiv.refl _) e, fun ι f =>
    congrArg (fun M => mixOp (annotate u (f ∘ Sum.inl)) M) (he ι (f ∘ Sum.inr))⟩

/-- Isomorphic nets from equal annotations. -/
lemma AnnEq.netIso (h : AnnEq t t') : NetIso (EN t) (EN t') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun z => ?_⟩
  rw [EN, EN, he, ← annotate_comp]
  rfl

end AnnEqLemmas

/-- A step keeps well-formedness, the conclusion and the net. -/
theorem Step.sound {t t' : PT} (h : Step t t') :
    (t.WF ↔ t'.WF) ∧ t'.concl = t.concl ∧ AnnEq t t' := by
  induction h with
  | root h =>
    obtain ⟨hg, hw, ha⟩ := h.sound
    exact ⟨iff_of_true hg.1 hw, ha.concl, ha⟩
  | un _ ih =>
    obtain ⟨hw, hc, ha⟩ := ih
    exact ⟨by simp only [PT.WF, hw, hc], by simp only [PT.concl, hc], ha.un⟩
  | andL _ ih =>
    obtain ⟨hw, hc, ha⟩ := ih
    exact ⟨by simp only [PT.WF, hw, hc], by simp only [PT.concl, hc], ha.andL⟩
  | andR _ ih =>
    obtain ⟨hw, hc, ha⟩ := ih
    exact ⟨by simp only [PT.WF, hw, hc], by simp only [PT.concl, hc], ha.andR⟩
  | mixL _ ih =>
    obtain ⟨hw, hc, ha⟩ := ih
    exact ⟨by simp only [PT.WF, hw, hc], by simp only [PT.concl, hc], ha.mixL⟩
  | mixR _ ih =>
    obtain ⟨hw, hc, ha⟩ := ih
    exact ⟨by simp only [PT.WF, hw, hc], by simp only [PT.concl, hc], ha.mixR⟩

/-- **Every step preserves derivability, in both directions.** -/
theorem Step.proves_iff {t t' : PT} (h : Step t t') {Γ : ASeq} : Proves t Γ ↔ Proves t' Γ := by
  obtain ⟨hw, hc, -⟩ := h.sound
  simp only [Proves, hw, hc]

/-- **Every step gives isomorphic nets.** -/
theorem Step.netIso {t t' : PT} (h : Step t t') : NetIso (EN t) (EN t') :=
  h.sound.2.2.netIso

theorem PermEq.sound {t t' : PT} (h : PermEq t t') :
    (t.WF ↔ t'.WF) ∧ t'.concl = t.concl ∧ AnnEq t t' := by
  induction h with
  | rel _ _ h => exact h.sound
  | refl t => exact ⟨Iff.rfl, rfl, AnnEq.refl t⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, ih₂.2.1.trans ih₁.2.1, ih₁.2.2.trans ih₂.2.2⟩

theorem PermEq.proves_iff {t t' : PT} (h : PermEq t t') {Γ : ASeq} :
    Proves t Γ ↔ Proves t' Γ := by
  obtain ⟨hw, hc, -⟩ := h.sound
  simp only [Proves, hw, hc]

/-- **Soundness (G4a).** Permutation-equivalent derivations have isomorphic expansion nets. -/
theorem permEq_netIso {t t' : PT} (h : PermEq t t') : NetIso (EN t) (EN t') :=
  h.sound.2.2.netIso


/-! ## The combinatorial proof `I` and the transfer of G3 -/

section Direct

variable {ι κ : Type}

/-- The graph a unary rule writes at `x`, by tracing tokens (Hughes 2006, §1.2). -/
def URule.graph (x : Addr) (G : Addr → Option (Graph ι)) : URule → Option (Graph ι)
  | .or₀ _ => (G (0 :: x)).map (fun g => Graph.fork false g .empty)
  | .or₁ _ => (G (1 :: x)).map (fun g => Graph.fork false .empty g)
  | .or₂ => match G (0 :: x), G (1 :: x) with
    | some g, some h => some (Graph.fork false g h)
    | _, _ => none
  | .ctr => match G (2 :: x), G (3 :: x) with
    | some g, some h => some (Graph.merge g h)
    | _, _ => none

/-- Trace one token per truth axiom and a signed pair per literal axiom.
Only conjunction adds edges, between its two operands. -/
def direct : (t : PT) → (t.Wire → ι) → Addr → Option (Graph ι)
  | .one p, f => oneOp p (Graph.point (f ()) false)
  | .ax p q _, f => axOp p q (Graph.point (f ()) false) (Graph.point (f ()) true)
  | .un r x t, f => unOp r x (r.graph x (direct t f)) (direct t f)
  | .and x t₁ t₂, f => andOp x (andV (Graph.fork true) x (direct t₁ (f ∘ Sum.inl))
      (direct t₂ (f ∘ Sum.inr))) (direct t₁ (f ∘ Sum.inl)) (direct t₂ (f ∘ Sum.inr))
  | .mix t₁ t₂, f => mixOp (direct t₁ (f ∘ Sum.inl)) (direct t₂ (f ∘ Sum.inr))

/-- The combinatorial proof of a proof tree. -/
def I (t : PT) : Addr → Option (Graph t.Wire) := direct t id

/-- Extraction (McKinley §5.1.2), at every address. -/
def E (N : Addr → Option (Val ι)) : Addr → Option (Graph ι) :=
  fun z => (N z).map (fun v => extract v.1 v.2)

/-- Isomorphism of combinatorial proofs over the same addresses: one bijection of wires. -/
def CPIso (G : Addr → Option (Graph ι)) (H : Addr → Option (Graph κ)) : Prop :=
  ∃ e : ι ≃ κ, ∀ z, (G z).map (Graph.rename e) = H z

lemma extract_plusTree (A : Formula) (s s' : Tree ι A) (g : Tree ι A)
    (h : plusTree A s s' = some g) : extract A g = (extract A s).merge (extract A s') := by
  cases A with
  | lit a b =>
    have := Option.some.inj h; subst this; exact Graph.collect_add _ _ _
  | conj A B =>
    have := Option.some.inj h; subst this; exact Graph.collect_add _ _ _
  | top =>
    simp only [plusTree] at h
    split at h
    · have := Option.some.inj h; subst this; exact Graph.collect_add _ _ _
    · contradiction
  | bot => simp [plusTree] at h
  | disj A B => simp [plusTree] at h

lemma graph_net (r : URule) (x : Addr) (N : Addr → Option (Val ι))
    (h : r.seq x (fun z => (N z).map Sigma.fst) ≠ none) :
    (r.net x N).map (fun v => extract v.1 v.2) = r.graph x (E N) := by
  cases r with
  | or₀ B => simp only [URule.net, URule.graph, E, Option.map_map]; rfl
  | or₁ A => simp only [URule.net, URule.graph, E, Option.map_map]; rfl
  | or₂ =>
    simp only [URule.net, URule.graph, E]
    cases N (0 :: x) <;> cases N (1 :: x) <;> rfl
  | ctr =>
    simp only [URule.seq] at h
    simp only [URule.net, URule.graph, E]
    rcases h2 : N (2 :: x) with _ | ⟨A, s⟩ <;> rcases h3 : N (3 :: x) with _ | ⟨B, s'⟩ <;>
      simp only [h2, h3, Option.map_none, Option.map_some] at h ⊢
    split_ifs at h with hc
    · obtain ⟨rfl, hA⟩ := hc
      rw [ctrVal_same]
      rcases hp : plusTree B s s' with _ | g
      · cases B <;> first | exact Empty.elim s | cases w : pol.wide <;> simp [plusTree, contractible, w] at hp hA
      · simp only [Option.map_some]
        exact congrArg some (extract_plusTree B s s' g hp)
    · exact absurd rfl h

lemma graph_andNet (x : Addr) (L R : Addr → Option (Val ι)) :
    (andNet x L R).map (fun v => extract v.1 v.2) = andV (Graph.fork true) x (E L) (E R) := by
  simp only [andNet, andV, E]
  cases L (0 :: x) <;> cases R (1 :: x) <;> try rfl
  simp only [Option.map_some, andVal]
  exact congrArg some (Graph.collect_one _ _)

/-- **The direct translation is extraction from the net** (`I = E ∘ EN`). -/
theorem direct_eq_E {t : PT} (hw : t.WF) (f : t.Wire → ι) : direct t f = E (annotate t f) := by
  induction t with
  | one p =>
    funext z
    simp only [direct,annotate,E,oneOp]; split <;> rfl
  | ax p q a =>
    funext z
    simp only [direct, annotate, E, map_axOp]
    congr 1
  | un r x t ih =>
    have e := ih hw.1 f
    have hs : r.seq x (fun z => (annotate t f z).map Sigma.fst) ≠ none := by
      have hfun : (fun z => (annotate t f z).map Sigma.fst) = t.concl := funext (fst_annotate t f)
      rw [hfun]; exact hw.2.1
    funext z
    simp only [direct, annotate, E] at e ⊢
    rw [map_unOp, graph_net r x _ hs, e]
    rfl
  | and x t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ hw.1 (f ∘ Sum.inl)
    have e₂ := ih₂ hw.2.1 (f ∘ Sum.inr)
    funext z
    simp only [direct, annotate]
    rw [e₁, e₂, E, map_andOp, graph_andNet]
    rfl
  | mix t₁ t₂ ih₁ ih₂ =>
    have e₁ := ih₁ hw.1 (f ∘ Sum.inl)
    have e₂ := ih₂ hw.2.1 (f ∘ Sum.inr)
    funext z
    simp only [direct, annotate]
    rw [e₁, e₂, E, map_mixOp]
    rfl

theorem I_eq_E_EN {t : PT} (hw : t.WF) : I t = E (EN t) := direct_eq_E hw id

end Direct


/-! ### Distinct tokens -/

section Tokens

variable {ι : Type}

/-- The signed wires of a typed tree. -/
def Val.toks (v : Val ι) : Multiset (Token ι) := (extract v.1 v.2).support

/-- The signed wires at an address. -/
def toksAt (N : Addr → Option (Val ι)) (z : Addr) : Multiset (Token ι) :=
  ((N z).map Val.toks).getD 0

/-- Distinct tokens: no repetition within a tree or across addresses, all labelled in `S`. -/
structure Distinct (N : Addr → Option (Val ι)) (S : Set ι) : Prop where
  nodup : ∀ z, (toksAt N z).Nodup
  disj : ∀ z z', z ≠ z' → Disjoint (toksAt N z) (toksAt N z')
  range : ∀ z w, w ∈ toksAt N z → w.1 ∈ S

lemma toksAt_of_none {N : Addr → Option (Val ι)} {z : Addr} (h : N z = none) : toksAt N z = 0 := by
  simp [toksAt, h]

lemma toksAt_of_some {N : Addr → Option (Val ι)} {z : Addr} {v : Val ι} (h : N z = some v) :
    toksAt N z = v.toks := by
  simp [toksAt, h]

lemma toksAt_or_disj {N M : Addr → Option (Val ι)} {z : Addr} (h : N z = none ∨ M z = none) :
    toksAt (fun z => (N z).or (M z)) z = toksAt N z + toksAt M z := by
  rcases h with h | h
  · simp [toksAt, h]
  · cases hN : N z <;> simp [toksAt, h, hN]

lemma Val.toks_net (r : URule) {x : Addr} {N : Addr → Option (Val ι)} {v : Val ι}
    (h : r.net x N = some v) : v.toks = (r.digits.map (fun d => toksAt N (d :: x))).sum := by
  cases r with
  | or₀ B =>
    simp only [URule.net, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    simp [Val.toks, toksAt, hw, URule.digits, extract, Graph.support_fork]
  | or₁ A =>
    simp only [URule.net, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    simp [Val.toks, toksAt, hw, URule.digits, extract, Graph.support_fork]
  | or₂ =>
    simp only [URule.net] at h
    rcases h0 : N (0 :: x) with _ | w₀ <;> rcases h1 : N (1 :: x) with _ | w₁ <;>
      simp only [h0, h1, reduceCtorEq, Option.some.injEq] at h
    subst h
    simp [Val.toks, toksAt, h0, h1, URule.digits, extract, Graph.support_fork]
  | ctr =>
    simp only [URule.net] at h
    rcases h2 : N (2 :: x) with _ | ⟨A, s⟩ <;> rcases h3 : N (3 :: x) with _ | ⟨B, s'⟩ <;>
      simp only [h2, h3, reduceCtorEq] at h
    by_cases hBA : B = A
    · subst hBA
      rw [ctrVal_same] at h
      rcases hp : plusTree B s s' with _ | g
      · simp [hp] at h
      · rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp [Val.toks, toksAt, h2, h3, URule.digits, extract_plusTree B s s' g hp]
    · simp [ctrVal_ne _ _ hBA] at h

lemma Val.toks_andNet {x : Addr} {L R : Addr → Option (Val ι)} {v : Val ι}
    (h : andNet x L R = some v) : v.toks = toksAt L (0 :: x) + toksAt R (1 :: x) := by
  simp only [andNet, andV] at h
  rcases h0 : L (0 :: x) with _ | w₀ <;> rcases h1 : R (1 :: x) with _ | w₁ <;>
    simp only [h0, h1, reduceCtorEq, Option.some.injEq] at h
  subst h
  simp only [Val.toks, andVal, toksAt, h0, h1, Option.map_some, Option.getD_some]
  rw [show extract (conj w₀.1 w₁.1) (Expansion.one (w₀.2, w₁.2)) =
    Graph.fork true (extract w₀.1 w₀.2) (extract w₁.1 w₁.2) from Graph.collect_one _ _,
    Graph.support_fork]

end Tokens


section Tokens2

variable {ι : Type}

lemma distinct_bin {L R M : Addr → Option (Val ι)} {SL SR S : Set ι} (hL : Distinct L SL)
    (hR : Distinct R SR) (hS : Disjoint SL SR) (hSS : SL ∪ SR ⊆ S) (α β : Addr → Addr)
    (hM : ∀ z, toksAt M z = toksAt L (α z) + toksAt R (β z) ∨ toksAt M z = 0)
    (hα : ∀ z z', z ≠ z' → toksAt M z ≠ 0 → toksAt M z' ≠ 0 → α z ≠ α z' ∧ β z ≠ β z') :
    Distinct M S := by
  have cross : ∀ z z', Disjoint (toksAt L z) (toksAt R z') := by
    intro z z'
    rw [Multiset.disjoint_left]
    intro w h₁ h₂
    exact Set.disjoint_left.mp hS (hL.range z w h₁) (hR.range z' w h₂)
  refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw => ?_⟩
  · rcases hM z with h | h
    · rw [h, Multiset.nodup_add]
      exact ⟨hL.nodup _, hR.nodup _, cross _ _⟩
    · rw [h]; exact Multiset.nodup_zero
  · by_cases h0 : toksAt M z = 0
    · rw [h0]; exact Multiset.zero_disjoint _
    by_cases h0' : toksAt M z' = 0
    · rw [h0']; exact (Multiset.zero_disjoint _).symm
    obtain ⟨ha, hb⟩ := hα z z' hzz h0 h0'
    rw [(hM z).resolve_right h0, (hM z').resolve_right h0', Multiset.disjoint_add_left,
      Multiset.disjoint_add_right, Multiset.disjoint_add_right]
    exact ⟨⟨hL.disj _ _ ha, cross _ _⟩, ⟨(cross _ _).symm, hR.disj _ _ hb⟩⟩
  · rcases hM z with h | h
    · rw [h, Multiset.mem_add] at hw
      rcases hw with hw | hw
      · exact hSS (.inl (hL.range _ _ hw))
      · exact hSS (.inr (hR.range _ _ hw))
    · rw [h] at hw; simp at hw

lemma toks_point (x : ι) (b : Bool) :
    Val.toks (⟨.lit 0 b, (Expansion.one x : Expansion ι)⟩ : Val ι) = {(x, b)} := by
  simp [Val.toks, extract, Graph.collect, Expansion.one, Graph.support, Graph.point]

lemma Val.toks_lit (a : ℕ) (x : ι) (b : Bool) :
    Val.toks (⟨.lit a b, (Expansion.one x : Expansion ι)⟩ : Val ι) = {(x, b)} := by
  simp [Val.toks, extract, Graph.collect, Expansion.one, Graph.support, Graph.point]

/-- **Distinct tokens** in the net of a well-formed tree with an injective labelling. -/
theorem distinct_annotate {t : PT} (hw : t.WF) {f : t.Wire → ι} (hf : Function.Injective f) :
    Distinct (annotate t f) (Set.range f) := by
  induction t with
  | one p =>
    have tz : ∀ z, toksAt (annotate (.one p) f) z =
        if z = p then {(f (), false)} else 0 := by
      intro z
      simp only [annotate,toksAt,oneOp]
      split <;> rfl
    refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw => ?_⟩
    · rw [tz]; split <;> simp
    · rw [tz,tz]; split_ifs <;> simp_all
    · rw [tz] at hw
      split at hw <;> simp_all
      exact ⟨(),rfl⟩
  | ax p q a =>
    have hpq : p ≠ q := hw
    have tz : ∀ z, toksAt (annotate (.ax p q a) f) z =
        if z = p then {(f (), false)} else if z = q then {(f (), true)} else 0 := by
      intro z
      simp only [annotate, toksAt, axOp]
      split_ifs <;> simp [Val.toks_lit]
    refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw => ?_⟩
    · rw [tz]; split_ifs <;> simp
    · rw [tz, tz]
      split_ifs <;> simp_all
    · rw [tz] at hw
      split_ifs at hw <;> simp_all <;> exact ⟨(), rfl⟩
  | un r x t ih =>
    change t.Wire → ι at f
    obtain ⟨wt, hs, hx⟩ := hw
    have D := ih wt hf
    have hsN : (r.net x (annotate t f)).map Sigma.fst ≠ none := by
      rw [fst_net]
      have hfun : (fun z => (annotate t f z).map Sigma.fst) = t.concl := funext (fst_annotate t f)
      rw [hfun]; exact hs
    obtain ⟨v, hv⟩ : ∃ v, r.net x (annotate t f) = some v :=
      Option.ne_none_iff_exists'.mp (fun h => hsN (by rw [h]; rfl))
    have hvt := Val.toks_net r hv
    have tz : ∀ z, toksAt (annotate (.un r x t) f) z =
        if z = x then (r.digits.map (fun d => toksAt (annotate t f) (d :: x))).sum
        else if z ∈ r.digits.map (· :: x) then 0 else toksAt (annotate t f) z := by
      intro z
      simp only [annotate, toksAt, unOp]
      split_ifs <;> simp_all [toksAt]
    -- the inputs are distinct and disjoint from the other addresses
    have hdig : ∀ z, z ∉ r.digits.map (· :: x) → z ≠ x →
        Disjoint ((r.digits.map (fun d => toksAt (annotate t f) (d :: x))).sum)
          (toksAt (annotate t f) z) := by
      intro z hz hzx
      cases r <;> simp only [URule.digits, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Multiset.disjoint_add_left] <;>
        simp only [URule.digits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at hz
      · exact D.disj _ _ (Ne.symm hz)
      · exact D.disj _ _ (Ne.symm hz)
      · exact ⟨D.disj _ _ (Ne.symm hz.1), D.disj _ _ (Ne.symm hz.2)⟩
      · exact ⟨D.disj _ _ (Ne.symm hz.1), D.disj _ _ (Ne.symm hz.2)⟩
    have hnd : ((r.digits.map (fun d => toksAt (annotate t f) (d :: x))).sum).Nodup := by
      cases r <;> simp only [URule.digits, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      · exact D.nodup _
      · exact D.nodup _
      · rw [Multiset.nodup_add]; exact ⟨D.nodup _, D.nodup _, D.disj _ _ (by simp)⟩
      · rw [Multiset.nodup_add]; exact ⟨D.nodup _, D.nodup _, D.disj _ _ (by simp)⟩
    have hmem : ∀ w, w ∈ (r.digits.map (fun d => toksAt (annotate t f) (d :: x))).sum →
        w.1 ∈ Set.range f := by
      intro w hw'
      cases r <;> simp only [URule.digits, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Multiset.mem_add] at hw' <;>
        first | exact D.range _ _ hw' | (rcases hw' with hw' | hw' <;> exact D.range _ _ hw')
    refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw' => ?_⟩
    · rw [tz]; split_ifs
      · exact hnd
      · exact Multiset.nodup_zero
      · exact D.nodup _
    · rw [tz, tz]
      by_cases h1 : z = x
      · subst h1
        simp only [ite_true, Ne.symm hzz, ite_false]
        split_ifs with h3
        · exact (Multiset.zero_disjoint _).symm
        · exact hdig _ h3 (Ne.symm hzz)
      simp only [h1, ite_false]
      by_cases h2 : z' = x
      · subst h2
        simp only [ite_true]
        split_ifs with h3
        · exact Multiset.zero_disjoint _
        · exact (hdig _ h3 h1).symm
      simp only [h2, ite_false]
      split_ifs <;> first
        | exact Multiset.zero_disjoint _
        | exact (Multiset.zero_disjoint _).symm
        | exact D.disj _ _ hzz
    · rw [tz] at hw'
      split_ifs at hw'
      · exact hmem _ hw'
      · simp at hw'
      · exact D.range _ _ hw'
  | and x t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, h0, h1, hx₁, hx₂, hd⟩ := hw
    have D₁ := ih₁ w₁ (hf.comp Sum.inl_injective)
    have D₂ := ih₂ w₂ (hf.comp Sum.inr_injective)
    have hL0 : annotate t₁ (f ∘ Sum.inl) (0 :: x) ≠ none := fun h => h0 (annotate_eq_none.mp h)
    have hR1 : annotate t₂ (f ∘ Sum.inr) (1 :: x) ≠ none := fun h => h1 (annotate_eq_none.mp h)
    obtain ⟨v₀, hv₀⟩ := Option.ne_none_iff_exists'.mp hL0
    obtain ⟨v₁, hv₁⟩ := Option.ne_none_iff_exists'.mp hR1
    have hv : andNet x (annotate t₁ (f ∘ Sum.inl)) (annotate t₂ (f ∘ Sum.inr)) =
        some (andVal v₀ v₁) := by simp [andNet, andV, hv₀, hv₁]
    have hdis : ∀ z, annotate t₁ (f ∘ Sum.inl) z = none ∨ annotate t₂ (f ∘ Sum.inr) z = none :=
      fun z => (hd z).imp annotate_eq_none.mpr annotate_eq_none.mpr
    refine distinct_bin D₁ D₂ ?_ ?_ (fun z => if z = x then 0 :: x else z)
      (fun z => if z = x then 1 :: x else z) (fun z => ?_) (fun z z' hzz hz hz' => ?_)
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (hf hj.symm)
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    · by_cases hzx : z = x
      · subst hzx
        left
        simp only [annotate, toksAt, andOp_self, hv, Option.map_some, Option.getD_some, ite_true]
        exact Val.toks_andNet hv
      by_cases hz0 : z = 0 :: x
      · subst hz0; right; simp [annotate, toksAt]
      by_cases hz1 : z = 1 :: x
      · subst hz1; right; simp [annotate, toksAt]
      left
      simp only [hzx, ite_false]
      have : annotate (.and x t₁ t₂) f z =
          (annotate t₁ (f ∘ Sum.inl) z).or (annotate t₂ (f ∘ Sum.inr) z) := by
        simp only [annotate]; exact andOp_of_ne _ _ _ hzx hz0 hz1
      rw [show toksAt (annotate (.and x t₁ t₂) f) z = toksAt (fun z =>
        (annotate t₁ (f ∘ Sum.inl) z).or (annotate t₂ (f ∘ Sum.inr) z)) z from by
          simp only [toksAt, this], toksAt_or_disj (hdis z)]
    · have spec : ∀ w, toksAt (annotate (.and x t₁ t₂) f) w ≠ 0 → w ≠ 0 :: x ∧ w ≠ 1 :: x := by
        intro w hw'
        constructor <;> rintro rfl <;> exact hw' (by simp [annotate, toksAt])
      obtain ⟨a0, a1⟩ := spec z hz
      obtain ⟨b0, b1⟩ := spec z' hz'
      by_cases hzx : z = x
      · subst hzx
        have : z' ≠ z := Ne.symm hzz
        simp only [ite_true, this, ite_false]
        exact ⟨Ne.symm b0, Ne.symm b1⟩
      by_cases hz'x : z' = x
      · subst hz'x
        simp only [hzx, ite_false, ite_true]
        exact ⟨a0, a1⟩
      simp only [hzx, hz'x, ite_false]
      exact ⟨hzz, hzz⟩
  | mix t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, hd⟩ := hw
    have D₁ := ih₁ w₁ (hf.comp Sum.inl_injective)
    have D₂ := ih₂ w₂ (hf.comp Sum.inr_injective)
    have hdis : ∀ z, annotate t₁ (f ∘ Sum.inl) z = none ∨ annotate t₂ (f ∘ Sum.inr) z = none :=
      fun z => (hd z).imp annotate_eq_none.mpr annotate_eq_none.mpr
    refine distinct_bin D₁ D₂ ?_ ?_ id id (fun z => .inl ?_) (fun z z' hzz _ _ => ⟨hzz, hzz⟩)
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (hf hj.symm)
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    · exact toksAt_or_disj (hdis z)

end Tokens2


/-- **G3 for derivations without exchange steps.** Two derivations of the same sequent have
isomorphic combinatorial proofs iff they have isomorphic expansion nets. -/
theorem cpIso_iff_netIso {t t' : PT} {Γ : ASeq} (h : Proves t Γ) (h' : Proves t' Γ) :
    CPIso (I t) (I t') ↔ NetIso (EN t) (EN t') := by
  rw [I_eq_E_EN h.1, I_eq_E_EN h'.1]
  have ft : ∀ z, (EN t z).map Sigma.fst = Γ z := fun z =>
    (fst_annotate t id z).trans (congrFun h.2.1 z)
  have ft' : ∀ z, (EN t' z).map Sigma.fst = Γ z := fun z =>
    (fst_annotate t' id z).trans (congrFun h'.2.1 z)
  have D' := distinct_annotate h'.1 (f := id) Function.injective_id
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun z => ?_⟩
    have hz := he z
    rcases h₂ : EN t' z with _ | ⟨A, s'⟩
    · have : Γ z = none := by rw [← ft' z, h₂]; rfl
      have : EN t z = none := by rw [← Option.map_eq_none_iff (f := Sigma.fst), ft z, this]
      rw [this]; rfl
    · have hA : Γ z = some A := by rw [← ft' z, h₂]; rfl
      rcases h₁ : EN t z with _ | ⟨B, s⟩
      · have := ft z; rw [h₁, hA] at this; exact absurd this (by simp)
      have hBA : B = A := by have := ft z; rw [h₁, hA] at this; simpa using this
      subst hBA
      simp only [E, h₁, h₂, Option.map_some, Option.some.injEq, extract_rename] at hz
      have nd : (extract B s').support.Nodup := by
        have := D'.nodup z
        rwa [show toksAt (annotate t' id) z = (extract B s').support from toksAt_of_some h₂] at this
      have := extract_injective B nd hz.symm
      rw [this]; rfl
  · rintro ⟨e, he⟩
    refine ⟨e, fun z => ?_⟩
    rw [E, E, ← he z]
    cases EN t z with
    | none => rfl
    | some v => exact congrArg some (extract_rename e v.1 v.2)


/-! ## Facts (B) and (C) of `G4_PROOF.md` -/

section Facts

variable {ι κ : Type} {x : Addr} {t₁ t₂ u₁ u₂ : PT}

/-- **Fact (B), restriction.** At an address of the left premise of Mix, the net is that
premise's net. -/
lemma annotate_mix_left {f : (PT.mix t₁ t₂).Wire → ι} {z : Addr} (hz : t₁.concl z ≠ none) :
    annotate (.mix t₁ t₂) f z = annotate t₁ (f ∘ Sum.inl) z := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hz (annotate_eq_none.mp h))
  show (annotate t₁ (f ∘ Sum.inl) z).or _ = _
  rw [hv]; rfl

lemma annotate_mix_right (hw : (PT.mix t₁ t₂).WF) {f : (PT.mix t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₂.concl z ≠ none) : annotate (.mix t₁ t₂) f z = annotate t₂ (f ∘ Sum.inr) z := by
  show (annotate t₁ (f ∘ Sum.inl) z).or _ = _
  rw [annotate_eq_none.mpr ((hw.2.2 z).resolve_right hz)]; rfl

lemma annotate_and_left (hw : (PT.and x t₁ t₂).WF) {f : (PT.and x t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₁.concl z ≠ none) (h0 : z ≠ 0 :: x) :
    annotate (.and x t₁ t₂) f z = annotate t₁ (f ∘ Sum.inl) z := by
  obtain ⟨-, -, -, h1, hx, -, hd⟩ := hw
  have hzx : z ≠ x := by rintro rfl; exact hz hx
  have hz1 : z ≠ 1 :: x := by rintro rfl; exact ((hd _).resolve_left hz) |> fun h => h1 h
  show andOp x _ _ _ z = _
  rw [andOp_of_ne _ _ _ hzx h0 hz1]
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hz (annotate_eq_none.mp h))
  rw [hv]; rfl

lemma annotate_and_right (hw : (PT.and x t₁ t₂).WF) {f : (PT.and x t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₂.concl z ≠ none) (h1 : z ≠ 1 :: x) :
    annotate (.and x t₁ t₂) f z = annotate t₂ (f ∘ Sum.inr) z := by
  obtain ⟨-, -, h0, -, -, hx, hd⟩ := hw
  have hzx : z ≠ x := by rintro rfl; exact hz hx
  have hz0 : z ≠ 0 :: x := by rintro rfl; exact ((hd _).resolve_right hz) |> fun h => h0 h
  show andOp x _ _ _ z = _
  rw [andOp_of_ne _ _ _ hzx hz0 h1, annotate_eq_none.mpr ((hd z).resolve_right hz)]; rfl

/-- **Fact (B), disjoint wires.** With an injective labelling, no wire has an end in both
premises of a binary rule. -/
theorem premise_wires_disjoint (hw₁ : t₁.WF) (hw₂ : t₂.WF)
    {f : t₁.Wire ⊕ t₂.Wire → ι} (hf : Function.Injective f) {z z' : Addr} {w w' : Token ι}
    (h : w ∈ toksAt (annotate t₁ (f ∘ Sum.inl)) z)
    (h' : w' ∈ toksAt (annotate t₂ (f ∘ Sum.inr)) z') : w.1 ≠ w'.1 := by
  obtain ⟨i, hi⟩ := (distinct_annotate hw₁ (hf.comp Sum.inl_injective)).range z w h
  obtain ⟨j, hj⟩ := (distinct_annotate hw₂ (hf.comp Sum.inr_injective)).range z' w' h'
  intro e
  exact Sum.inl_ne_inr (hf (hi.trans (e.trans hj.symm)))

/-- **Fact (C), unary rules.** The conclusion's net and the values at the inputs determine
the premise's net. For a disjunction the inputs are determined by the conclusion
(`URule.or_inputs`); for a contraction they are the two summands, which `G4c` prescribes. -/
theorem premise_un {r : URule} {t u : PT} (hw : (PT.un r x t).WF) (hw' : (PT.un r x u).WF)
    {f : t.Wire → ι} {g : u.Wire → ι}
    (he : annotate (.un r x t) f = annotate (.un r x u) g)
    (hin : ∀ d ∈ r.digits, annotate t f (d :: x) = annotate u g (d :: x)) :
    annotate t f = annotate u g := by
  funext z
  by_cases hzx : z = x
  · subst hzx; rw [annotate_eq_none.mpr hw.2.2, annotate_eq_none.mpr hw'.2.2]
  by_cases hz : z ∈ r.digits.map (· :: x)
  · obtain ⟨d, hd, rfl⟩ := mem_inputs.mp hz; exact hin d hd
  have := congrFun he z
  simp only [annotate] at this
  rwa [unOp_of_ne _ _ hzx hz, unOp_of_ne _ _ hzx hz] at this

lemma sigma_disj_left {A A' B : Formula} {s : Tree ι A} {s' : Tree ι A'}
    (h : (⟨disj A B, (OrTree.left s : OrTree (Tree ι A) (Tree ι B))⟩ : Val ι) =
      ⟨disj A' B, (OrTree.left s' : OrTree (Tree ι A') (Tree ι B))⟩) :
    (⟨A, s⟩ : Val ι) = ⟨A', s'⟩ := by
  have h1 : A = A' := (Formula.disj.inj (congrArg Sigma.fst h)).1
  subst h1
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  cases h2; rfl

lemma sigma_disj_right {A B B' : Formula} {s : Tree ι B} {s' : Tree ι B'}
    (h : (⟨disj A B, (OrTree.right s : OrTree (Tree ι A) (Tree ι B))⟩ : Val ι) =
      ⟨disj A B', (OrTree.right s' : OrTree (Tree ι A) (Tree ι B'))⟩) :
    (⟨B, s⟩ : Val ι) = ⟨B', s'⟩ := by
  have h1 : B = B' := (Formula.disj.inj (congrArg Sigma.fst h)).2
  subst h1
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  cases h2; rfl

lemma sigma_disj_both {A A' B B' : Formula} {s : Tree ι A} {s' : Tree ι A'} {u : Tree ι B}
    {u' : Tree ι B'}
    (h : (⟨disj A B, (OrTree.both s u : OrTree (Tree ι A) (Tree ι B))⟩ : Val ι) =
      ⟨disj A' B', (OrTree.both s' u' : OrTree (Tree ι A') (Tree ι B'))⟩) :
    (⟨A, s⟩ : Val ι) = ⟨A', s'⟩ ∧ (⟨B, u⟩ : Val ι) = ⟨B', u'⟩ := by
  obtain ⟨h1, h1'⟩ := Formula.disj.inj (congrArg Sigma.fst h)
  subst h1; subst h1'
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  cases h2; exact ⟨rfl, rfl⟩

/-- The value written by a disjunction determines its inputs. -/
theorem URule.or_inputs {r : URule} (hr : r ≠ .ctr) {N M : Addr → Option (Val ι)}
    (hN : r.net x N ≠ none) (h : r.net x N = r.net x M) :
    ∀ d ∈ r.digits, N (d :: x) = M (d :: x) := by
  cases r with
  | or₀ B =>
    simp only [URule.digits, List.mem_singleton, forall_eq]
    simp only [URule.net] at h hN
    rcases h0 : N (0 :: x) with _ | ⟨A, s⟩
    · simp [h0] at hN
    rcases h0' : M (0 :: x) with _ | ⟨A', s'⟩
    · simp [h0, h0'] at h
    simp only [h0, h0', Option.map_some, Option.some.injEq] at h
    exact congrArg some (sigma_disj_left h)
  | or₁ A =>
    simp only [URule.digits, List.mem_singleton, forall_eq]
    simp only [URule.net] at h hN
    rcases h0 : N (1 :: x) with _ | ⟨B, s⟩
    · simp [h0] at hN
    rcases h0' : M (1 :: x) with _ | ⟨B', s'⟩
    · simp [h0, h0'] at h
    simp only [h0, h0', Option.map_some, Option.some.injEq] at h
    exact congrArg some (sigma_disj_right h)
  | or₂ =>
    simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    simp only [URule.net] at h hN
    rcases h0 : N (0 :: x) with _ | ⟨A, s⟩ <;> rcases h1 : N (1 :: x) with _ | ⟨B, u⟩ <;>
      simp only [h0, h1] at hN <;> try exact absurd rfl hN
    rcases h0' : M (0 :: x) with _ | ⟨A', s'⟩ <;> rcases h1' : M (1 :: x) with _ | ⟨B', u'⟩ <;>
      simp only [h0, h1, h0', h1', reduceCtorEq, Option.some.injEq] at h
    obtain ⟨e₀, e₁⟩ := sigma_disj_both h
    exact ⟨congrArg some e₀, congrArg some e₁⟩
  | ctr => exact absurd rfl hr

lemma andVal_inj {v₀ v₁ w₀ w₁ : Val ι} (h : andVal v₀ v₁ = andVal w₀ w₁) :
    v₀ = w₀ ∧ v₁ = w₁ := by
  obtain ⟨A, s⟩ := v₀
  obtain ⟨B, u⟩ := v₁
  obtain ⟨A', s'⟩ := w₀
  obtain ⟨B', u'⟩ := w₁
  unfold andVal at h
  obtain ⟨h1, h1'⟩ := Formula.conj.inj (congrArg Sigma.fst h)
  subst h1; subst h1'
  have e : (Expansion.one (s, u) : Expansion (Tree ι A × Tree ι B)) = Expansion.one (s', u') :=
    eq_of_heq (Sigma.mk.inj h).2
  have h3 : ((s, u) : Tree ι A × Tree ι B) = (s', u') :=
    Multiset.singleton_inj.mp (congrArg Expansion.terms e)
  cases h3
  exact ⟨rfl, rfl⟩

/-- **Fact (C), Mix.** The conclusion's net and the split of the context determine the
premise nets. -/
theorem premise_mix (hw : (PT.mix t₁ t₂).WF) (hw' : (PT.mix u₁ u₂).WF)
    {f : (PT.mix t₁ t₂).Wire → ι} {g : (PT.mix u₁ u₂).Wire → ι}
    (he : annotate (.mix t₁ t₂) f = annotate (.mix u₁ u₂) g)
    (hs : ∀ z, t₁.concl z = none ↔ u₁.concl z = none) :
    annotate t₁ (f ∘ Sum.inl) = annotate u₁ (g ∘ Sum.inl) ∧
      annotate t₂ (f ∘ Sum.inr) = annotate u₂ (g ∘ Sum.inr) := by
  constructor
  · funext z
    by_cases h : t₁.concl z = none
    · rw [annotate_eq_none.mpr h, annotate_eq_none.mpr ((hs z).mp h)]
    rw [← annotate_mix_left h, he, annotate_mix_left ((hs z).not.mp h)]
  · funext z
    by_cases h : t₂.concl z = none
    · rw [annotate_eq_none.mpr h]
      by_contra h'
      have hu₂ : u₂.concl z ≠ none := fun e => h' (annotate_eq_none.mpr e).symm
      have hu₁ := (hw'.2.2 z).resolve_right hu₂
      have ht₁ := (hs z).mpr hu₁
      have : annotate (.mix t₁ t₂) f z = none := by
        show (annotate t₁ (f ∘ Sum.inl) z).or _ = none
        rw [annotate_eq_none.mpr ht₁, annotate_eq_none.mpr h]; rfl
      rw [he, annotate_mix_right hw' hu₂] at this
      exact hu₂ (annotate_eq_none.mp this)
    have ht₁ := (hw.2.2 z).resolve_right h
    have hu₁ := (hs z).mp ht₁
    have hu₂ : u₂.concl z ≠ none := by
      intro e
      have : annotate (.mix u₁ u₂) g z = none := by
        show (annotate u₁ (g ∘ Sum.inl) z).or _ = none
        rw [annotate_eq_none.mpr hu₁, annotate_eq_none.mpr e]; rfl
      rw [← he, annotate_mix_right hw h] at this
      exact h (annotate_eq_none.mp this)
    rw [← annotate_mix_right hw h, he, annotate_mix_right hw' hu₂]

/-- **Fact (C), conjunction.** The conclusion's net and the split of the side context
determine the premise nets; the single witness at `x` gives the two conjuncts. -/
theorem premise_and (hw : (PT.and x t₁ t₂).WF) (hw' : (PT.and x u₁ u₂).WF)
    {f : (PT.and x t₁ t₂).Wire → ι} {g : (PT.and x u₁ u₂).Wire → ι}
    (he : annotate (.and x t₁ t₂) f = annotate (.and x u₁ u₂) g)
    (hs : ∀ z, z ≠ 0 :: x → (t₁.concl z = none ↔ u₁.concl z = none)) :
    annotate t₁ (f ∘ Sum.inl) = annotate u₁ (g ∘ Sum.inl) ∧
      annotate t₂ (f ∘ Sum.inr) = annotate u₂ (g ∘ Sum.inr) := by
  obtain ⟨-, -, h0, h1, hx₁, hx₂, hd⟩ := id hw
  obtain ⟨-, -, h0', h1', hx₁', hx₂', hd'⟩ := id hw'
  obtain ⟨v₀, hv₀⟩ := Option.ne_none_iff_exists'.mp (fun h => h0 (annotate_eq_none.mp h) :
    annotate t₁ (f ∘ Sum.inl) (0 :: x) ≠ none)
  obtain ⟨v₁, hv₁⟩ := Option.ne_none_iff_exists'.mp (fun h => h1 (annotate_eq_none.mp h) :
    annotate t₂ (f ∘ Sum.inr) (1 :: x) ≠ none)
  obtain ⟨w₀, hw₀⟩ := Option.ne_none_iff_exists'.mp (fun h => h0' (annotate_eq_none.mp h) :
    annotate u₁ (g ∘ Sum.inl) (0 :: x) ≠ none)
  obtain ⟨w₁, hw₁⟩ := Option.ne_none_iff_exists'.mp (fun h => h1' (annotate_eq_none.mp h) :
    annotate u₂ (g ∘ Sum.inr) (1 :: x) ≠ none)
  have hx := congrFun he x
  simp only [annotate, andOp_self, andNet, andV, hv₀, hv₁, hw₀, hw₁, Option.some.injEq] at hx
  obtain ⟨e₀, e₁⟩ := andVal_inj hx
  have sideL : ∀ z, z ≠ 0 :: x → z ≠ 1 :: x → z ≠ x →
      annotate (.and x t₁ t₂) f z = (annotate t₁ (f ∘ Sum.inl) z).or (annotate t₂ (f ∘ Sum.inr) z) :=
    fun z a b c => andOp_of_ne _ _ _ c a b
  have sideU : ∀ z, z ≠ 0 :: x → z ≠ 1 :: x → z ≠ x →
      annotate (.and x u₁ u₂) g z = (annotate u₁ (g ∘ Sum.inl) z).or (annotate u₂ (g ∘ Sum.inr) z) :=
    fun z a b c => andOp_of_ne _ _ _ c a b
  constructor
  · funext z
    by_cases hz0 : z = 0 :: x
    · subst hz0; rw [hv₀, hw₀, e₀]
    by_cases h : t₁.concl z = none
    · rw [annotate_eq_none.mpr h, annotate_eq_none.mpr ((hs z hz0).mp h)]
    rw [← annotate_and_left hw h hz0, he, annotate_and_left hw' ((hs z hz0).not.mp h) hz0]
  · funext z
    by_cases hz1 : z = 1 :: x
    · subst hz1; rw [hv₁, hw₁, e₁]
    by_cases h : t₂.concl z = none
    · rw [annotate_eq_none.mpr h]
      by_contra h'
      have hu₂ : u₂.concl z ≠ none := fun e => h' (annotate_eq_none.mpr e).symm
      have hzx : z ≠ x := by rintro rfl; exact hu₂ hx₂'
      have hz0 : z ≠ 0 :: x := by rintro rfl; exact hu₂ ((hd' _).resolve_left h0')
      have ht₁ := (hs z hz0).mpr ((hd' z).resolve_right hu₂)
      have := congrFun he z
      rw [sideL z hz0 hz1 hzx, sideU z hz0 hz1 hzx, annotate_eq_none.mpr ht₁,
        annotate_eq_none.mpr h, annotate_eq_none.mpr ((hd' z).resolve_right hu₂)] at this
      simp only [Option.none_or] at this
      exact h' this
    have hzx : z ≠ x := by rintro rfl; exact h hx₂
    have hz0 : z ≠ 0 :: x := by rintro rfl; exact h ((hd _).resolve_left h0)
    have hu₁ := (hs z hz0).mp ((hd z).resolve_right h)
    have := congrFun he z
    rw [sideL z hz0 hz1 hzx, sideU z hz0 hz1 hzx,
      annotate_eq_none.mpr ((hd z).resolve_right h), annotate_eq_none.mpr hu₁] at this
    simpa using this

end Facts


/-! ## From derivations with exchanges (`Deriv`) to proof trees -/

section Erase



/-- The addresses of the premise slots of an exchange, given those of its conclusion. -/
def swapAddrs : {Γ Δ : Seq} → Swap Γ Δ → List Addr → List Addr
  | _, _, .here, as => as.tail.headD [] :: as.headD [] :: as.tail.tail
  | _, _, .keep s, as => as.headD [] :: swapAddrs s as.tail

/-- Read the addresses of the slots off a derivation: the premise slots of a rule at `x`
are the children of `x`, and exchanges only move addresses between slots. -/
def toPT : {Γ : Seq} → Deriv Γ → List Addr → PT
  | _, .one, as => .one (as.headD [])
  | _, .ax a, as => .ax (as.headD []) (as.tail.headD []) a
  | _, .ex s p, as => toPT p (swapAddrs s as)
  | _, .or₀ B p, as => .un (.or₀ B) (as.headD []) (toPT p ((0 :: as.headD []) :: as.tail))
  | _, .or₁ A p, as => .un (.or₁ A) (as.headD []) (toPT p ((1 :: as.headD []) :: as.tail))
  | _, .or₂ p, as =>
      .un .or₂ (as.headD []) (toPT p ((0 :: as.headD []) :: (1 :: as.headD []) :: as.tail))
  | _, @Deriv.and _ Γ _ _ _ p q, as =>
      .and (as.headD []) (toPT p ((0 :: as.headD []) :: as.tail.take Γ.length))
        (toPT q ((1 :: as.headD []) :: as.tail.drop Γ.length))
  | _, @Deriv.mix _ Γ _ p q, as => .mix (toPT p (as.take Γ.length)) (toPT q (as.drop Γ.length))
  | _, .ctr _ p, as =>
      .un .ctr (as.headD []) (toPT p ((2 :: as.headD []) :: (3 :: as.headD []) :: as.tail))

/-- The wires do not change. -/
def toPTWire : {Γ : Seq} → (p : Deriv Γ) → (as : List Addr) → (toPT p as).Wire ≃ p.Wire
  | _, .one, _ => Equiv.refl Unit
  | _, .ax _, _ => Equiv.refl Unit
  | _, .ex s p, as => toPTWire p (swapAddrs s as)
  | _, .or₀ _ p, _ => toPTWire p _
  | _, .or₁ _ p, _ => toPTWire p _
  | _, .or₂ p, _ => toPTWire p _
  | _, .and p q, _ => Equiv.sumCongr (toPTWire p _) (toPTWire q _)
  | _, .mix p q, _ => Equiv.sumCongr (toPTWire p _) (toPTWire q _)
  | _, .ctr _ p, _ => toPTWire p _

/-- The root addresses `[0], [1], …`. -/
def roots (n : ℕ) : List Addr := (List.range n).map (fun i => [i])

/-- **`erase`**: a derivation with exchanges, as a proof tree on the root addresses. -/
def erase {Γ : Seq} (p : Deriv Γ) : PT := toPT p (roots Γ.length)

/-- Place a list-indexed forest at a list of addresses. -/
def forestAt {T : Formula → Type} {V : Type} (mk : (A : Formula) → T A → V) :
    (Γ : Seq) → List Addr → Forest T Γ → Addr → Option V
  | [], _, _, _ => none
  | A :: Γ, as, n, z =>
      if z = as.headD [] then some (mk A n.1) else forestAt mk Γ as.tail n.2 z

variable {T : Formula → Type} {V : Type} (mk : (A : Formula) → T A → V)

lemma forestAt_none {Γ : Seq} {as : List Addr} (hl : as.length = Γ.length) (n : Forest T Γ)
    {z : Addr} (hz : z ∉ as) : forestAt mk Γ as n z = none := by
  induction Γ generalizing as with
  | nil => rfl
  | cons A Γ ih =>
    obtain ⟨a, as⟩ := as
    · simp at hl
    simp only [List.mem_cons, not_or] at hz
    simp only [forestAt, List.headD_cons, List.tail_cons, hz.1, ite_false]
    exact ih (by simpa using hl) n.2 hz.2

lemma forestAt_ne_none {Γ : Seq} {as : List Addr} (hl : as.length = Γ.length) (n : Forest T Γ)
    {z : Addr} (hz : z ∈ as) : forestAt mk Γ as n z ≠ none := by
  induction Γ generalizing as with
  | nil => simp at hl; subst hl; simp at hz
  | cons A Γ ih =>
    cases as with
    | nil => simp at hl
    | cons a as =>
    simp only [forestAt, List.headD_cons, List.tail_cons]
    by_cases h : z = a
    · simp [h]
    · simp only [h, ite_false]
      exact ih (by simpa using hl) n.2 ((List.mem_cons.mp hz).resolve_left h)

lemma forestAt_append {Γ Δ : Seq} (as : List Addr) (n : Forest T Γ) (m : Forest T Δ) (z : Addr) :
    forestAt mk (Γ ++ Δ) as (Forest.append n m) z =
      (forestAt mk Γ (as.take Γ.length) n z).or (forestAt mk Δ (as.drop Γ.length) m z) := by
  induction Γ generalizing as with
  | nil => simp [forestAt, Forest.append]
  | cons A Γ ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, forestAt, List.headD_nil, List.tail_nil, List.take_nil,
        List.drop_nil]
      split_ifs <;> simp_all [Forest.append]
    | cons a as =>
      simp only [List.cons_append, forestAt, List.headD_cons, List.tail_cons, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons]
      by_cases h : z = a
      · simp only [h, ite_true]; rfl
      · simp only [h, ite_false]; exact ih as n.2

/-- Pairwise incomparable addresses. -/
def Nice (as : List Addr) : Prop := as.Pairwise (fun a b => ¬ a <:+ b ∧ ¬ b <:+ a)

lemma Nice.child {x : Addr} {rest : List Addr} (h : Nice (x :: rest)) (d : ℕ) :
    Nice ((d :: x) :: rest) := by
  unfold Nice at *
  rw [List.pairwise_cons] at *
  refine ⟨fun r hr => ⟨fun h' => (h.1 r hr).1 (suffix_of_cons_suffix h'), fun h' => ?_⟩, h.2⟩
  rcases List.suffix_cons_iff.mp h' with rfl | h''
  · exact (h.1 _ hr).1 (List.suffix_cons d x)
  · exact (h.1 r hr).2 h''

lemma Nice.child2 {x : Addr} {rest : List Addr} (h : Nice (x :: rest)) {d e : ℕ} (hde : d ≠ e) :
    Nice ((d :: x) :: (e :: x) :: rest) := by
  have h₁ := h.child d
  have h₂ := h.child e
  unfold Nice at h₁ h₂ ⊢
  refine List.pairwise_cons.mpr ⟨fun r hr => ?_, h₂⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨fun h' => hde ?_, fun h' => hde ?_⟩
    · exact (List.cons.inj (h'.eq_of_length (by simp))).1
    · exact (List.cons.inj (h'.eq_of_length (by simp))).1.symm
  · exact (List.pairwise_cons.mp h₁).1 r hr

lemma Nice.not_mem {x : Addr} {rest : List Addr} (h : Nice (x :: rest)) (d : ℕ) :
    x ∉ rest ∧ d :: x ∉ rest := by
  unfold Nice at h
  rw [List.pairwise_cons] at h
  exact ⟨fun hx => (h.1 x hx).1 (List.suffix_refl x),
    fun hx => (h.1 _ hx).1 (List.suffix_cons d x)⟩

lemma Nice.sublist {as bs : List Addr} (h : Nice as) (hs : bs.Sublist as) : Nice bs :=
  List.Pairwise.sublist hs h

lemma swapAddrs_perm {Γ Δ : Seq} (s : Swap Γ Δ) {as : List Addr} (hl : as.length = Δ.length) :
    (swapAddrs s as).Perm as := by
  induction s generalizing as with
  | here =>
    obtain _ | ⟨a, _ | ⟨b, rest⟩⟩ := as <;> simp at hl
    exact List.Perm.swap a b rest
  | keep s ih =>
    obtain _ | ⟨a, rest⟩ := as
    · simp at hl
    exact (ih (by simpa using hl)).cons a

lemma Nice.swap {Γ Δ : Seq} (s : Swap Γ Δ) {as : List Addr} (h : Nice as)
    (hl : as.length = Δ.length) : Nice (swapAddrs s as) :=
  ((swapAddrs_perm s hl).symm.pairwise h fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩)

lemma swap_length_eq {Γ Δ : Seq} (s : Swap Γ Δ) : Γ.length = Δ.length := by
  induction s with
  | here => rfl
  | keep _ ih => simp [ih]

lemma swapAddrs_length {Γ Δ : Seq} (s : Swap Γ Δ) {as : List Addr} (hl : as.length = Δ.length) :
    (swapAddrs s as).length = Γ.length := by
  rw [(swapAddrs_perm s hl).length_eq, hl, swap_length_eq s]

lemma forestAt_exchange {Γ Δ : Seq} (s : Swap Γ Δ) {as : List Addr} (hl : as.length = Δ.length)
    (hn : as.Nodup) (n : Forest T Γ) :
    forestAt mk Δ as (Forest.exchange s n) = forestAt mk Γ (swapAddrs s as) n := by
  induction s generalizing as with
  | here =>
    obtain _ | ⟨a, _ | ⟨b, rest⟩⟩ := as <;> simp at hl
    have hab : a ≠ b := by simp at hn; exact hn.1.1
    funext z
    simp only [forestAt, Forest.exchange, swapAddrs, List.headD_cons, List.tail_cons]
    by_cases hza : z = a
    · subst hza; simp [hab]
    · by_cases hzb : z = b
      · subst hzb; simp [hza]
      · simp [hza, hzb]
  | keep s ih =>
    obtain _ | ⟨a, rest⟩ := as
    · simp at hl
    funext z
    simp only [forestAt, Forest.exchange, swapAddrs, List.headD_cons, List.tail_cons]
    rw [ih (by simpa using hl) (List.nodup_cons.mp hn).2]
    by_cases hza : z = a <;> simp [hza]

end Erase


section Erase2



lemma Nice.nodup {as : List Addr} (h : Nice as) : as.Nodup :=
  List.Pairwise.imp (fun {a b} (h' : ¬ a <:+ b ∧ ¬ b <:+ a) (e : a = b) =>
    h'.1 (e ▸ List.suffix_refl a)) h

lemma Nice.and_left {x : Addr} {rest : List Addr} (h : Nice (x :: rest)) (k : ℕ) :
    Nice ((0 :: x) :: rest.take k) :=
  (h.child 0).sublist ((List.take_sublist k rest).cons_cons _)

lemma Nice.and_right {x : Addr} {rest : List Addr} (h : Nice (x :: rest)) (k : ℕ) :
    Nice ((1 :: x) :: rest.drop k) :=
  (h.child 1).sublist ((List.drop_sublist k rest).cons_cons _)

lemma nice_roots (n : ℕ) : Nice (roots n) := by
  unfold Nice roots
  refine List.Pairwise.map _ (fun a b hab => ⟨fun h => hab ?_, fun h => hab ?_⟩)
    (List.nodup_range)
  · exact (List.cons.inj (h.eq_of_length (by simp))).1
  · exact (List.cons.inj (h.eq_of_length (by simp))).1.symm

lemma plusTree_contract {ι : Type} {A : Formula} (h : Contractible A) (x y : Tree ι A) :
    plusTree A x y = some (PWS.LKStar.Units.Structural.contract h x y) := by
  cases h with
  | truth e => simp [plusTree,e,contract]
  | _ => rfl

variable {ι : Type}

/-- **`erase` keeps the net.** The net of `toPT p as` is the net of `p`, placed at `as`. -/
theorem annotate_toPT {Γ : Seq} (p : Deriv Γ) {as : List Addr} (hl : as.length = Γ.length)
    (hn : Nice as) (f : p.Wire → ι) :
    annotate (toPT p as) (f ∘ toPTWire p as) =
      forestAt (fun A s => (⟨A, s⟩ : Val ι)) Γ as (PWS.LKStar.Units.Structural.annotate p f) := by
  induction p generalizing as with
  | one =>
    obtain _ | ⟨P, _ | ⟨Q, rest⟩⟩ := as <;> simp at hl
    funext z
    rfl
  | ax a =>
    obtain _ | ⟨P, _ | ⟨Q, _ | ⟨R, rest⟩⟩⟩ := as <;> simp at hl
    funext z
    rfl
  | ex s p ih =>
    exact (ih (swapAddrs_length s hl) (hn.swap s hl) f).trans
      (forestAt_exchange _ s hl hn.nodup _).symm
  | or₀ B p ih =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    refine (congrArg (fun N => unOp (.or₀ B) x ((URule.or₀ B).net x N) N)
      (ih (as := (0 :: x) :: rest) (by simpa using hl) (hn.child 0) f)).trans ?_
    funext z
    have nm := hn.not_mem 0
    by_cases hzx : z = x
    · subst hzx; simp [URule.net, forestAt, PWS.LKStar.Units.Structural.annotate]
    by_cases hz0 : z = 0 :: x
    · subst hz0
      rw [unOp_input _ _ (by simp [URule.digits])]
      simp only [forestAt, List.headD_cons, List.tail_cons, cons_ne_self' 0 x, ite_false]
      exact (forestAt_none _ (by simpa using hl) _ nm.2).symm
    rw [unOp_of_ne _ _ hzx (by simpa [URule.digits] using hz0)]
    simp [forestAt, hzx, hz0, PWS.LKStar.Units.Structural.annotate]
  | or₁ A p ih =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    refine (congrArg (fun N => unOp (.or₁ A) x ((URule.or₁ A).net x N) N)
      (ih (as := (1 :: x) :: rest) (by simpa using hl) (hn.child 1) f)).trans ?_
    funext z
    have nm := hn.not_mem 1
    by_cases hzx : z = x
    · subst hzx; simp [URule.net, forestAt, PWS.LKStar.Units.Structural.annotate]
    by_cases hz1 : z = 1 :: x
    · subst hz1
      rw [unOp_input _ _ (by simp [URule.digits])]
      simp only [forestAt, List.headD_cons, List.tail_cons, cons_ne_self' 1 x, ite_false]
      exact (forestAt_none _ (by simpa using hl) _ nm.2).symm
    rw [unOp_of_ne _ _ hzx (by simpa [URule.digits] using hz1)]
    simp [forestAt, hzx, hz1, PWS.LKStar.Units.Structural.annotate]
  | or₂ p ih =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    refine (congrArg (fun N => unOp .or₂ x (URule.or₂.net x N) N)
      (ih (as := (0 :: x) :: (1 :: x) :: rest) (by simpa using hl)
        (hn.child2 (by decide)) f)).trans ?_
    funext z
    have n0 := hn.not_mem 0
    have n1 := hn.not_mem 1
    have h01 : (0 :: x : Addr) ≠ 1 :: x := by simp
    by_cases hzx : z = x
    · subst hzx; simp [URule.net, forestAt, PWS.LKStar.Units.Structural.annotate]
    by_cases hz0 : z = 0 :: x
    · subst hz0
      rw [unOp_input _ _ (by simp [URule.digits])]
      simp only [forestAt, List.headD_cons, List.tail_cons, cons_ne_self' 0 x, ite_false]
      exact (forestAt_none _ (by simpa using hl) _ n0.2).symm
    by_cases hz1 : z = 1 :: x
    · subst hz1
      rw [unOp_input _ _ (by simp [URule.digits])]
      simp only [forestAt, List.headD_cons, List.tail_cons, cons_ne_self' 1 x, ite_false]
      exact (forestAt_none _ (by simpa using hl) _ n1.2).symm
    rw [unOp_of_ne _ _ hzx (by simp [URule.digits]; exact ⟨hz0, hz1⟩)]
    simp [forestAt, hzx, hz0, hz1, PWS.LKStar.Units.Structural.annotate]
  | ctr h p ih =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    refine (congrArg (fun N => unOp .ctr x (URule.ctr.net x N) N)
      (ih (as := (2 :: x) :: (3 :: x) :: rest) (by simpa using hl)
        (hn.child2 (by decide)) f)).trans ?_
    funext z
    have n2 := hn.not_mem 2
    have n3 := hn.not_mem 3
    have h23 : (2 :: x : Addr) ≠ 3 :: x := by simp
    by_cases hzx : z = x
    · subst hzx
      simp only [unOp_self, net_ctr, forestAt, List.headD_cons, List.tail_cons, ite_true,
        h23.symm, ite_false, ctrOpt_mk, plusTree_contract h, Option.map_some]
      rfl
    by_cases hz2 : z = 2 :: x
    · subst hz2
      rw [unOp_input _ _ (by simp [URule.digits])]
      simp only [forestAt, List.headD_cons, List.tail_cons, cons_ne_self' 2 x, ite_false]
      exact (forestAt_none _ (by simpa using hl) _ n2.2).symm
    by_cases hz3 : z = 3 :: x
    · subst hz3
      rw [unOp_input _ _ (by simp [URule.digits])]
      simp only [forestAt, List.headD_cons, List.tail_cons, cons_ne_self' 3 x, ite_false]
      exact (forestAt_none _ (by simpa using hl) _ n3.2).symm
    rw [unOp_of_ne _ _ hzx (by simp [URule.digits]; exact ⟨hz2, hz3⟩)]
    simp [forestAt, hzx, hz2, hz3, PWS.LKStar.Units.Structural.annotate]
  | @and Γ Δ A B p q ihp ihq =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    have hrl : rest.length = Γ.length + Δ.length := by simpa using hl
    have eL := ihp (as := (0 :: x) :: rest.take Γ.length) (by simp; omega) (hn.and_left _)
      (f ∘ Sum.inl)
    have eR := ihq (as := (1 :: x) :: rest.drop Γ.length) (by simp; omega) (hn.and_right _)
      (f ∘ Sum.inr)
    refine (congrArg₂ (fun L R => andOp x (andNet x L R) L R) eL eR).trans ?_
    funext z
    have n0 := hn.not_mem 0
    have n1 := hn.not_mem 1
    by_cases hzx : z = x
    · subst hzx
      simp [andOp_self, andNet, andV, forestAt, andVal, PWS.LKStar.Units.Structural.annotate]
    by_cases hz0 : z = 0 :: x
    · subst hz0
      rw [andOp_zero]
      simp only [forestAt, List.headD_cons, List.tail_cons, cons_ne_self' 0 x, ite_false]
      exact (forestAt_none _ (by simpa using hrl) _ n0.2).symm
    by_cases hz1 : z = 1 :: x
    · subst hz1
      rw [andOp_one]
      simp only [forestAt, List.headD_cons, List.tail_cons, cons_ne_self' 1 x, ite_false]
      exact (forestAt_none _ (by simpa using hrl) _ n1.2).symm
    rw [andOp_of_ne _ _ _ hzx hz0 hz1]
    simp only [forestAt, List.headD_cons, List.tail_cons, hzx, hz0, hz1, ite_false]
    exact (forestAt_append _ rest _ _ z).symm
  | @mix Γ Δ p q ihp ihq =>
    have eL := ihp (as := as.take Γ.length) (by simp [hl]) ((hn.sublist (List.take_sublist _ _)))
      (f ∘ Sum.inl)
    have eR := ihq (as := as.drop Γ.length) (by simp [hl]) ((hn.sublist (List.drop_sublist _ _)))
      (f ∘ Sum.inr)
    refine (congrArg₂ (fun L R => mixOp L R) eL eR).trans ?_
    funext z
    exact (forestAt_append _ as _ _ z).symm

end Erase2


section Erase3



lemma forestAt_map {T : Formula → Type} {V W : Type} (mk : (A : Formula) → T A → V) (g : V → W)
    {Γ : Seq} (as : List Addr) (n : Forest T Γ) (z : Addr) :
    (forestAt mk Γ as n z).map g = forestAt (fun A t => g (mk A t)) Γ as n z := by
  induction Γ generalizing as with
  | nil => rfl
  | cons A Γ ih =>
    simp only [forestAt]
    split_ifs
    · rfl
    · exact ih _ n.2

/-- The conclusion of `toPT p as`: the formulas of the slots, at `as`. -/
lemma concl_toPT {Γ : Seq} (p : Deriv Γ) {as : List Addr} (hl : as.length = Γ.length)
    (hn : Nice as) (z : Addr) :
    (toPT p as).concl z =
      forestAt (fun A _ => A) Γ as (PWS.LKStar.Units.Structural.annotate p (fun _ => ())) z := by
  rw [← fst_annotate (toPT p as) ((fun _ => ()) ∘ toPTWire p as) z, annotate_toPT p hl hn,
    forestAt_map]

lemma concl_toPT_ne {Γ : Seq} (p : Deriv Γ) {as : List Addr} (hl : as.length = Γ.length)
    (hn : Nice as) {z : Addr} : (toPT p as).concl z ≠ none ↔ z ∈ as := by
  rw [concl_toPT p hl hn]
  exact ⟨fun h => by by_contra h'; exact h (forestAt_none _ hl _ h'), forestAt_ne_none _ hl _⟩

lemma contractible_of {A : Formula} (h : Contractible A) : contractible A = true := by
  cases h with
  | truth e => exact e
  | _ => rfl

/-- `toPT` gives well-formed trees on pairwise incomparable addresses. -/
theorem wf_toPT {Γ : Seq} (p : Deriv Γ) {as : List Addr} (hl : as.length = Γ.length)
    (hn : Nice as) : (toPT p as).WF := by
  induction p generalizing as with
  | one => trivial
  | ax a =>
    obtain _ | ⟨P, _ | ⟨Q, _ | ⟨R, rest⟩⟩⟩ := as <;> simp at hl
    show P ≠ Q
    exact fun e => ((List.pairwise_cons.mp hn).1 Q (by simp)).1 (e ▸ List.suffix_refl P)
  | ex s p ih => exact ih (swapAddrs_length s hl) (hn.swap s hl)
  | @or₀ Γ' A B p ih =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    have hl' : ((0 :: x) :: rest).length = (A :: Γ').length := by simpa using hl
    have hn' := hn.child 0
    refine ⟨ih hl' hn', ?_, ?_⟩
    · simp only [List.headD_cons, List.tail_cons]
      rw [show (toPT p ((0 :: x) :: rest)).concl = _ from funext (concl_toPT p hl' hn')]
      simp [URule.seq, forestAt]
    · simp only [List.headD_cons, List.tail_cons]
      rw [concl_toPT p hl' hn']
      exact forestAt_none _ hl' _ (by simp; exact (hn.not_mem 0).1)
  | @or₁ Γ' B A p ih =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    have hl' : ((1 :: x) :: rest).length = (B :: Γ').length := by simpa using hl
    have hn' := hn.child 1
    refine ⟨ih hl' hn', ?_, ?_⟩
    · simp only [List.headD_cons, List.tail_cons]
      rw [show (toPT p ((1 :: x) :: rest)).concl = _ from funext (concl_toPT p hl' hn')]
      simp [URule.seq, forestAt]
    · simp only [List.headD_cons, List.tail_cons]
      rw [concl_toPT p hl' hn']
      exact forestAt_none _ hl' _ (by simp; exact (hn.not_mem 1).1)
  | @or₂ Γ' A B p ih =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    have hl' : ((0 :: x) :: (1 :: x) :: rest).length = (A :: B :: Γ').length := by simpa using hl
    have hn' := hn.child2 (d := 0) (e := 1) (by decide)
    refine ⟨ih hl' hn', ?_, ?_⟩
    · simp only [List.headD_cons, List.tail_cons]
      rw [show (toPT p _).concl = _ from funext (concl_toPT p hl' hn')]
      simp [URule.seq, forestAt]
    · simp only [List.headD_cons, List.tail_cons]
      rw [concl_toPT p hl' hn']
      exact forestAt_none _ hl' _ (by simp; exact (hn.not_mem 0).1)
  | @ctr Γ' A h p ih =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    have hl' : ((2 :: x) :: (3 :: x) :: rest).length = (A :: A :: Γ').length := by simpa using hl
    have hn' := hn.child2 (d := 2) (e := 3) (by decide)
    refine ⟨ih hl' hn', ?_, ?_⟩
    · simp only [List.headD_cons, List.tail_cons]
      rw [show (toPT p _).concl = _ from funext (concl_toPT p hl' hn')]
      simp [URule.seq, forestAt, contractible_of h]
    · simp only [List.headD_cons, List.tail_cons]
      rw [concl_toPT p hl' hn']
      exact forestAt_none _ hl' _ (by simp; exact (hn.not_mem 2).1)
  | @and Γ Δ A B p q ihp ihq =>
    obtain _ | ⟨x, rest⟩ := as
    · simp at hl
    have hrl : rest.length = Γ.length + Δ.length := by simpa using hl
    have hlL : ((0 :: x) :: rest.take Γ.length).length = (A :: Γ).length := by simp; omega
    have hlR : ((1 :: x) :: rest.drop Γ.length).length = (B :: Δ).length := by simp; omega
    have hnL := hn.and_left Γ.length
    have hnR := hn.and_right Γ.length
    have nx := (hn.not_mem 0).1
    have nd : rest.Nodup := (List.nodup_cons.mp hn.nodup).2
    refine ⟨ihp hlL hnL, ihq hlR hnR, (concl_toPT_ne p hlL hnL).mpr (by simp),
      (concl_toPT_ne q hlR hnR).mpr (by simp), ?_, ?_, fun z => ?_⟩
    · by_contra h
      rcases List.mem_cons.mp ((concl_toPT_ne p hlL hnL).mp h) with h | h
      · exact cons_ne_self 0 x h.symm
      · exact nx (List.mem_of_mem_take h)
    · by_contra h
      rcases List.mem_cons.mp ((concl_toPT_ne q hlR hnR).mp h) with h | h
      · exact cons_ne_self 1 x h.symm
      · exact nx (List.mem_of_mem_drop h)
    · by_contra h
      push Not at h
      have h₁ := (concl_toPT_ne p hlL hnL).mp h.1
      have h₂ := (concl_toPT_ne q hlR hnR).mp h.2
      rcases List.mem_cons.mp h₁ with h₁ | h₁ <;> rcases List.mem_cons.mp h₂ with h₂ | h₂
      · rw [h₁] at h₂; simp at h₂
      · rw [h₁] at h₂; exact (hn.not_mem 0).2 (List.mem_of_mem_drop h₂)
      · rw [h₂] at h₁; exact (hn.not_mem 1).2 (List.mem_of_mem_take h₁)
      · exact List.disjoint_take_drop nd le_rfl h₁ h₂
  | @mix Γ Δ p q ihp ihq =>
    have hlL : (as.take Γ.length).length = Γ.length := by simp [hl]
    have hlR : (as.drop Γ.length).length = Δ.length := by simp [hl]
    have hnL := hn.sublist (List.take_sublist Γ.length as)
    have hnR := hn.sublist (List.drop_sublist Γ.length as)
    refine ⟨ihp hlL hnL, ihq hlR hnR, fun z => ?_⟩
    by_contra h
    push Not at h
    exact List.disjoint_take_drop hn.nodup le_rfl ((concl_toPT_ne p hlL hnL).mp h.1)
      ((concl_toPT_ne q hlR hnR).mp h.2)

end Erase3


section Erase4



lemma roots_length (n : ℕ) : (roots n).length = n := by simp [roots]

lemma forestAt_forestMap {T U : Formula → Type} {V : Type} (mk : (A : Formula) → U A → V)
    (g : (A : Formula) → T A → U A) {Γ : Seq} (as : List Addr) (n : Forest T Γ) (z : Addr) :
    forestAt mk Γ as (Forest.map g n) z = forestAt (fun A t => mk A (g A t)) Γ as n z := by
  induction Γ generalizing as with
  | nil => rfl
  | cons A Γ ih =>
    simp only [forestAt]
    split_ifs
    · rfl
    · exact ih _ n.2

lemma incomp_forestAt {T : Formula → Type} {V : Type} (mk : (A : Formula) → T A → V) {Γ : Seq}
    {as : List Addr} (hl : as.length = Γ.length) (hn : Nice as) (n : Forest T Γ) :
    Incomp (forestAt mk Γ as n) := by
  intro y z hy hz hyz
  have hy' : y ∈ as := by by_contra h; exact hy (forestAt_none _ hl _ h)
  have hz' : z ∈ as := by by_contra h; exact hz (forestAt_none _ hl _ h)
  by_contra hne
  have : Std.Symm (fun a b : Addr => ¬ a <:+ b ∧ ¬ b <:+ a) := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  exact (List.Pairwise.forall (R := fun a b : Addr => ¬ a <:+ b ∧ ¬ b <:+ a) hn hy' hz' hne).1 hyz

/-- **`erase` gives a derivation** of the conclusion of `p`, placed at the roots. -/
theorem proves_erase {Γ : Seq} (p : Deriv Γ) :
    Proves (erase p) (forestAt (fun A _ => A) Γ (roots Γ.length)
      (PWS.LKStar.Units.Structural.annotate p (fun _ => ()))) := by
  unfold erase Proves
  exact And.intro (wf_toPT p (roots_length _) (nice_roots _))
    (And.intro (funext (concl_toPT p (roots_length _) (nice_roots _)))
      (incomp_forestAt _ (roots_length _) (nice_roots _) _))

/-- **`erase` keeps the expansion net**, up to the wire bijection `toPTWire`. -/
theorem EN_erase {Γ : Seq} (p : Deriv Γ) :
    EN (erase p) = forestAt (fun A s => (⟨A, s⟩ : Val (erase p).Wire)) Γ (roots Γ.length)
      (PWS.LKStar.Units.Structural.annotate p (toPTWire p (roots Γ.length)).symm) := by
  unfold erase EN
  exact (annotate_congr (fun w => ((toPTWire p _).symm_apply_apply w).symm)).trans
    (annotate_toPT p (roots_length _) (nice_roots _) _)

/-- **`erase` keeps the combinatorial proof**, up to the wire bijection `toPTWire`. -/
theorem I_erase {Γ : Seq} (p : Deriv Γ) :
    I (erase p) = forestAt (fun _ g => g) Γ (roots Γ.length)
      (PWS.LKStar.Units.Structural.direct p (toPTWire p (roots Γ.length)).symm) := by
  have h1 : I (erase p) = E (EN (erase p)) := I_eq_E_EN (wf_toPT p (roots_length _) (nice_roots _))
  rw [h1, EN_erase, PWS.LKStar.Units.Structural.direct_eq_extract]
  funext z
  simp only [E, forestAt_map, PWS.LKStar.Units.Structural.E, forestAt_forestMap]
  rfl

end Erase4

end PWS.LKStar.Units.Structural.Perm
