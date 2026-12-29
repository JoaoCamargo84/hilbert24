module

public import ProofsWithoutSyntax.LKStarRecovery

/-! G7a. List LK* with units, named expansion forests and two independent graph translations. -/

@[expose] public section

namespace PWS.LKStar.Units

inductive Formula where
  | lit (name : ℕ) (neg : Bool)
  | top
  | bot
  | conj (A B : Formula)
  | disj (A B : Formula)
  deriving DecidableEq, Repr

open PWS.LKStar.Units.Formula

def Formula.dual : Formula → Formula
  | lit a s => lit a (!s)
  | top => bot
  | bot => top
  | conj A B => disj A.dual B.dual
  | disj A B => conj A.dual B.dual

@[simp] theorem Formula.dual_dual (A : Formula) : A.dual.dual = A := by
  induction A <;> simp_all [dual]

abbrev Seq := List Formula

/-- Contraction is restricted to literals of either polarity and conjunctions. -/
inductive Contractible : Formula → Type where
  | atom {a s} : Contractible (.lit a s)
  | tensor {A B} : Contractible (.conj A B)

/-- A swap at a specified depth. This is data, even when the two formulas coincide. -/
inductive Swap : Seq → Seq → Type where
  | here {A B Γ} : Swap (A :: B :: Γ) (B :: A :: Γ)
  | keep {A Γ Δ} : Swap Γ Δ → Swap (A :: Γ) (A :: Δ)

inductive Deriv : Seq → Type where
  | one : Deriv [top]
  | ax (a : ℕ) : Deriv [lit a false, lit a true]
  | ex {Γ Δ} (s : Swap Γ Δ) (p : Deriv Γ) : Deriv Δ
  | or₀ {Γ A} (B : Formula) (p : Deriv (A :: Γ)) : Deriv (disj A B :: Γ)
  | or₁ {Γ B} (A : Formula) (p : Deriv (B :: Γ)) : Deriv (disj A B :: Γ)
  | or₂ {Γ A B} (p : Deriv (A :: B :: Γ)) : Deriv (disj A B :: Γ)
  | and {Γ Δ A B} (p : Deriv (A :: Γ)) (q : Deriv (B :: Δ)) :
      Deriv (conj A B :: (Γ ++ Δ))
  | mix {Γ Δ} (p : Deriv Γ) (q : Deriv Δ) : Deriv (Γ ++ Δ)
  | ctr {Γ A} (h : Contractible A) (p : Deriv (A :: A :: Γ)) : Deriv (A :: Γ)

variable {Γ Δ : Seq} {A B : Formula} {ι κ : Type}

/-- One name per axiom. Binary rules tag names with the premise of origin, so disjointness
and freshness need no hypothesis on the input. Only literal names have two ends. -/
def Deriv.Wire : {Γ : Seq} → Deriv Γ → Type
  | _, .ax _ | _, .one => Unit
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => p.Wire
  | _, .and p q | _, .mix p q => p.Wire ⊕ q.Wire

/-- The variable of an axiom, independent of the choice of endpoint. -/
def Deriv.varOf : {Γ : Seq} → (p : Deriv Γ) → p.Wire → Option ℕ
  | _, .ax a => fun _ => some a
  | _, .one => fun _ => none
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => p.varOf
  | _, .and p q | _, .mix p q => Sum.elim p.varOf q.varOf

/-- The false endpoint represents every axiom. Only a literal has a true endpoint. -/
def hasEnd (a : Option ℕ) (s : Bool) : Bool := !s || a.isSome

abbrev Ends (name : ι → Option ℕ) := {u : Token ι // hasEnd (name u.1) u.2}
abbrev Vertex (p : Deriv Γ) := Ends p.varOf

/-- A tuple with one entry per root, each of the appropriate type. -/
def Forest (T : Formula → Type) : Seq → Type
  | [] => Unit
  | A :: Γ => T A × Forest T Γ

namespace Forest

variable {T U : Formula → Type}

def append : {Γ : Seq} → Forest T Γ → Forest T Δ → Forest T (Γ ++ Δ)
  | [], _, y => y
  | _ :: _, x, y => (x.1, append x.2 y)

def exchange : {Γ Δ : Seq} → Swap Γ Δ → Forest T Γ → Forest T Δ
  | _, _, .here, x => (x.2.1, x.1, x.2.2)
  | _, _, .keep s, x => (x.1, exchange s x.2)

def map (f : ∀ A, T A → U A) : {Γ : Seq} → Forest T Γ → Forest U Γ
  | [], _ => ()
  | A :: _, x => (f A x.1, map f x.2)

lemma map_append (f : ∀ A, T A → U A) (x : Forest T Γ) (y : Forest T Δ) :
    map f (append x y) = append (map f x) (map f y) := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg (Prod.mk _) (ih x.2)

lemma map_exchange (f : ∀ A, T A → U A) (s : Swap Γ Δ) (x : Forest T Γ) :
    map f (exchange s x) = exchange s (map f x) := by
  induction s with
  | here => rfl
  | keep _ ih => exact congrArg (Prod.mk _) (ih x.2)

end Forest

abbrev CP (ι : Type) := Forest (fun _ => Graph ι)

open PWS.LKStar.Units.Forest

/-- Trace an arbitrary labelling of the axioms through the inference rules. -/
def direct : {Γ : Seq} → (p : Deriv Γ) → (p.Wire → ι) → CP ι Γ
  | _, .one, f => (Graph.point (f ()) false, ())
  | _, .ax _, f => (Graph.point (f ()) false, Graph.point (f ()) true, ())
  | _, .ex s p, f => exchange s (direct p f)
  | _, .or₀ _ p, f =>
      let x := direct p f
      (Graph.fork false x.1 .empty, x.2)
  | _, .or₁ _ p, f =>
      let x := direct p f
      (Graph.fork false .empty x.1, x.2)
  | _, .or₂ p, f =>
      let x := direct p f
      (Graph.fork false x.1 x.2.1, x.2.2)
  | _, .and p q, f =>
      let x := direct p (f ∘ Sum.inl)
      let y := direct q (f ∘ Sum.inr)
      (Graph.fork true x.1 y.1, append x.2 y.2)
  | _, .mix p q, f => append (direct p (f ∘ Sum.inl)) (direct q (f ∘ Sum.inr))
  | _, .ctr _ p, f =>
      let x := direct p f
      (Graph.merge x.1 x.2.1, x.2.2)

def I (p : Deriv Γ) : CP p.Wire Γ := direct p id

/-- A top term stores its fresh name. The anonymous interpretation forgets exactly
these names. There is no term of type bottom, even in an all-unit sequent. -/
def Tree (ι : Type) : Formula → Type
  | .top => ι
  | .bot => Empty
  | .lit _ _ => Expansion ι
  | .conj A B => Expansion (Tree ι A × Tree ι B)
  | .disj A B => OrTree (Tree ι A) (Tree ι B)

abbrev Net (ι : Type) := Forest (Tree ι)

def contract : {A : Formula} → Contractible A → Tree ι A → Tree ι A → Tree ι A
  | _, .atom, x, y => Expansion.plus x y
  | _, .tensor, x, y => Expansion.plus x y

def annotate : {Γ : Seq} → (p : Deriv Γ) → (p.Wire → ι) → Net ι Γ
  | _, .one, f => (f (), ())
  | _, .ax _, f => (Expansion.one (f ()), Expansion.one (f ()), ())
  | _, .ex s p, f => exchange s (annotate p f)
  | _, .or₀ _ p, f =>
      let x := annotate p f
      (OrTree.left x.1, x.2)
  | _, .or₁ _ p, f =>
      let x := annotate p f
      (OrTree.right x.1, x.2)
  | _, .or₂ p, f =>
      let x := annotate p f
      (OrTree.both x.1 x.2.1, x.2.2)
  | _, .and p q, f =>
      let x := annotate p (f ∘ Sum.inl)
      let y := annotate q (f ∘ Sum.inr)
      (Expansion.one (x.1, y.1), append x.2 y.2)
  | _, .mix p q, f => append (annotate p (f ∘ Sum.inl)) (annotate q (f ∘ Sum.inr))
  | _, .ctr h p, f =>
      let x := annotate p f
      (contract h x.1 x.2.1, x.2.2)

/-- Expansion nets are the annotated sequents obtained this way, up to wire renaming. -/
def EN (p : Deriv Γ) : Net p.Wire Γ := annotate p id

/-- Derivability in Fig. 8. A raw typed forest need not be an expansion net:
the labelling here must biject the axioms with the available wire symbols. -/
def IsExpansionNet (n : Net ι Γ) : Prop :=
  ∃ p : Deriv Γ, ∃ f : p.Wire ≃ ι, annotate p f = n

theorem EN_isExpansionNet (p : Deriv Γ) : IsExpansionNet (EN p) :=
  ⟨p, Equiv.refl _, rfl⟩

def extract : (A : Formula) → Tree ι A → Graph ι
  | .top, x => Graph.point x false
  | .bot, x => nomatch x
  | .lit _ s, xs => Graph.collect xs.terms (fun x => Graph.point x s)
  | .conj A B, xs => Graph.collect xs.terms
      (fun w => Graph.fork true (extract A w.1) (extract B w.2))
  | .disj A _, .left x => Graph.fork false (extract A x) .empty
  | .disj _ B, .right y => Graph.fork false .empty (extract B y)
  | .disj A B, .both x y => Graph.fork false (extract A x) (extract B y)

def E (n : Net ι Γ) : CP ι Γ := Forest.map extract n

lemma extract_contract (c : Contractible A) (x y : Tree ι A) :
    extract A (contract c x y) = (extract A x).merge (extract A y) := by
  cases c <;> exact Graph.collect_add _ _ _

lemma direct_eq_extract (p : Deriv Γ) (f : p.Wire → ι) :
    direct p f = E (annotate p f) := by
  unfold E
  induction p with
  | ax | one => rfl
  | ex s p ih =>
    change p.Wire → ι at f
    exact (congrArg (exchange s) (ih f)).trans (map_exchange extract s (annotate p f)).symm
  | or₀ _ p ih | or₁ _ p ih | or₂ p ih =>
    change p.Wire → ι at f
    simp only [direct, annotate, ih, Forest.map, extract]
    rfl
  | and p q ih ik =>
    simp only [direct, annotate, ih, ik, Forest.map, extract, map_append, Expansion.one,
      Graph.collect_one]
    rfl
  | mix p q ih ik => rw [direct, annotate, ih, ik, map_append]
  | ctr c p ih =>
    change p.Wire → ι at f
    simp only [direct, annotate, ih, Forest.map, extract_contract]
    rfl

/-- The direct translation agrees with extraction, even before passing to isomorphism. -/
theorem I_eq_E_EN (p : Deriv Γ) : I p = E (EN p) := direct_eq_extract p id

/-! ## Wire discipline (Def. 20)

Forgetting paths in either translation leaves exactly one copy of each live endpoint.
In particular the vertex records give a total, single-valued map to leaves.
-/

def tokens : {Γ : Seq} → CP ι Γ → Multiset (Token ι)
  | [], _ => 0
  | _ :: _, g => g.1.vertices.map Prod.fst + tokens g.2

lemma tokens_append (g : CP ι Γ) (h : CP ι Δ) :
    tokens (append g h) = tokens g + tokens h := by
  induction Γ with
  | nil => simp [append, tokens]
  | cons _ _ ih =>
    change g.1.vertices.map Prod.fst + tokens (append g.2 h) =
      (g.1.vertices.map Prod.fst + tokens g.2) + tokens h
    rw [ih, add_assoc]

lemma tokens_exchange (s : Swap Γ Δ) (g : CP ι Γ) :
    tokens (exchange s g) = tokens g := by
  induction s with
  | here => simp only [tokens, exchange, add_left_comm]
  | keep _ ih => exact congrArg (_ + ·) (ih g.2)

section
variable [DecidableEq ι]

private def AccountsFor {α : Type} (name : α → Option ℕ) (f : α → ι) (ts : Multiset (Token ι)) : Prop :=
  (∀ a s, ts.count (f a, s) = if hasEnd (name a) s then 1 else 0) ∧
  (∀ x s, (∀ a, f a ≠ x) → ts.count (x, s) = 0)

private lemma accountsFor_add {α β : Type} {f : α ⊕ β → ι} (hf : Function.Injective f)
    {n : α → Option ℕ} {m : β → Option ℕ} {u v : Multiset (Token ι)}
    (hu : AccountsFor n (f ∘ Sum.inl) u) (hv : AccountsFor m (f ∘ Sum.inr) v) :
    AccountsFor (Sum.elim n m) f (u + v) := by
  constructor
  · rintro (a | b) s
    · rw [Multiset.count_add, hv.2 (f (.inl a)) s (fun _ h => by cases hf h), add_zero]
      exact hu.1 a s
    · rw [Multiset.count_add, hu.2 (f (.inr b)) s (fun _ h => by cases hf h), zero_add]
      exact hv.1 b s
  · intro x s h
    rw [Multiset.count_add, hu.2 _ s (fun a => h (.inl a)), hv.2 _ s (fun b => h (.inr b)),
      add_zero]

private lemma direct_accountsFor (p : Deriv Γ) (f : p.Wire → ι) (hf : Function.Injective f) :
    AccountsFor p.varOf f (tokens (direct p f)) := by
  induction p with
  | ax | one =>
    change Unit → ι at f
    constructor
    · rintro ⟨⟩ s
      cases s <;> simp [tokens, direct, Graph.point, hasEnd, Deriv.varOf]
    · intro x s h
      simp [tokens, direct, Graph.point, (h ()).symm]
  | ex s p ih =>
    rw [direct, tokens_exchange]
    exact ih f hf
  | or₀ _ p ih | or₁ _ p ih | or₂ p ih | ctr _ p ih =>
    simp only [direct, tokens, Graph.tokens_fork, Graph.empty, Graph.merge, Multiset.map_add,
      Multiset.map_zero, add_zero, zero_add, add_assoc]
    exact ih f hf
  | and p q ih ik | mix p q ih ik =>
    have h := accountsFor_add hf (ih (f ∘ Sum.inl) (hf.comp Sum.inl_injective))
      (ik (f ∘ Sum.inr) (hf.comp Sum.inr_injective))
    simp only [direct, tokens, Graph.tokens_fork, tokens_append, add_assoc, add_left_comm,
      add_comm] at h ⊢
    exact h

end

theorem I_count_token (p : Deriv Γ) [DecidableEq p.Wire] (x : p.Wire) (s : Bool) :
    (tokens (I p)).count (x, s) = (if hasEnd (p.varOf x) s then 1 else 0) :=
  (direct_accountsFor p id Function.injective_id).1 x s

theorem EN_count_token (p : Deriv Γ) [DecidableEq p.Wire] (x : p.Wire) (s : Bool) :
    (tokens (E (EN p))).count (x, s) = (if hasEnd (p.varOf x) s then 1 else 0) := by
  rw [← I_eq_E_EN]
  exact I_count_token p x s

/-! ## Isomorphism

Root slots and paths are fixed, even between equal formulas.
-/

def Tree.rename (f : ι → κ) : (A : Formula) → Tree ι A → Tree κ A
  | .top, x => f x
  | .bot, x => nomatch x
  | .lit _ _, s => Expansion.map f s
  | .conj A B, s => Expansion.map (Prod.map (rename f A) (rename f B)) s
  | .disj A _, .left x => OrTree.left (rename f A x)
  | .disj _ B, .right y => OrTree.right (rename f B y)
  | .disj A B, .both x y => OrTree.both (rename f A x) (rename f B y)

def NetIso (m : Net ι Γ) (n : Net κ Γ) : Prop :=
  ∃ e : ι ≃ κ, Forest.map (Tree.rename e) m = n

def CPIso (g : CP ι Γ) (h : CP κ Γ) : Prop :=
  ∃ e : ι ≃ κ, Forest.map (fun _ => Graph.rename e) g = h

lemma extract_rename (f : ι → κ) (A : Formula) (x : Tree ι A) :
    (extract A x).rename f = extract A (Tree.rename f A x) := by
  induction A with
  | top => rfl
  | bot => cases x
  | lit =>
    apply Graph.rename_collect
    intro a
    rfl
  | conj A B ih ik =>
    apply Graph.rename_collect
    intro a
    simp only [Graph.rename_fork, ih, ik, Prod.map]
  | disj A B ih ik =>
    cases x <;> simp only [Tree.rename, extract, Graph.rename_fork, ih, ik] <;> rfl

lemma E_rename (f : ι → κ) (n : Net ι Γ) :
    Forest.map (fun _ => Graph.rename f) (E n) = E (Forest.map (Tree.rename f) n) := by
  unfold E
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg₂ Prod.mk (extract_rename f A n.1) (ih n.2)

theorem E_respects_iso {m : Net ι Γ} {n : Net κ Γ} (h : NetIso m n) :
    CPIso (E m) (E n) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, E_rename e m⟩

/-- The proved implication in §5.1.2. No reconstruction of the net is assumed. -/
theorem cpIso_of_netIso {p q : Deriv Γ} (h : NetIso (EN p) (EN q)) :
    CPIso (I p) (I q) := by
  rw [I_eq_E_EN, I_eq_E_EN q]
  exact E_respects_iso h

end PWS.LKStar.Units
