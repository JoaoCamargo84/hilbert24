module

public import ProofsWithoutSyntax.LKStarUnitSyntax

/-! G7d. The strong core for both contraction policies, sharing the G7
formula, occurrence, wire and target types. Truth now stores a nonempty
multiset of names. A narrow proof can only produce singleton sums there. -/

@[expose] public section

namespace PWS.LKStar.Units.Structural

open PWS.LKStar.Units.Formula

/-- Only the wide policy admits explicit contraction of constants. -/
class Policy where
  wide : Bool

@[instance_reducible] def narrow : Policy := ⟨false⟩
@[instance_reducible] def wide : Policy := ⟨true⟩

-- Both policies are used. There is deliberately no global instance.
set_option linter.concreteInstances false
variable [pol : Policy]

inductive Contractible : Formula → Type where
  | atom {a s} : Contractible (.lit a s)
  | truth (allowed : pol.wide = true) : Contractible .top
  | tensor {A B} : Contractible (.conj A B)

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

/-- Truth is a nonempty sum, with one occurrence per colour. -/
def Tree (ι : Type) : Formula → Type
  | .top => Expansion ι
  | .bot => Empty
  | .lit _ _ => Expansion ι
  | .conj A B => Expansion (Tree ι A × Tree ι B)
  | .disj A B => OrTree (Tree ι A) (Tree ι B)

abbrev Net (ι : Type) := Forest (Tree ι)

def contract : {A : Formula} → Contractible A → Tree ι A → Tree ι A → Tree ι A
  | _, .truth _, x, y | _, .atom, x, y => Expansion.plus x y
  | _, .tensor, x, y => Expansion.plus x y

def annotate : {Γ : Seq} → (p : Deriv Γ) → (p.Wire → ι) → Net ι Γ
  | _, .one, f => (Expansion.one (f ()), ())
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
  | .top, xs => Graph.collect xs.terms (fun x => Graph.point x false)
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

/-! ## Isomorphism

Root slots and paths are fixed, even between equal formulas.
-/

def Tree.rename (f : ι → κ) : (A : Formula) → Tree ι A → Tree κ A
  | .top, x => Expansion.map f x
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

omit pol in
lemma extract_rename (f : ι → κ) (A : Formula) (x : Tree ι A) :
    (extract A x).rename f = extract A (Tree.rename f A x) := by
  induction A with
  | bot => cases x
  | top | lit =>
    apply Graph.rename_collect
    intro a
    rfl
  | conj A B ih ik =>
    apply Graph.rename_collect
    intro a
    simp only [Graph.rename_fork, ih, ik, Prod.map]
  | disj A B ih ik =>
    cases x <;> simp only [Tree.rename, extract, Graph.rename_fork, ih, ik] <;> rfl

omit pol in
lemma E_rename (f : ι → κ) (n : Net ι Γ) :
    Forest.map (fun _ => Graph.rename f) (E n) = E (Forest.map (Tree.rename f) n) := by
  unfold E
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg₂ Prod.mk (extract_rename f A n.1) (ih n.2)

omit pol in
theorem E_respects_iso {m : Net ι Γ} {n : Net κ Γ} (h : NetIso m n) :
    CPIso (E m) (E n) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, E_rename e m⟩

/-- The proved implication in §5.1.2. No reconstruction of the net is assumed. -/
theorem cpIso_of_netIso {p q : Deriv Γ} (h : NetIso (EN p) (EN q)) :
    CPIso (I p) (I q) := by
  rw [I_eq_E_EN, I_eq_E_EN q]
  exact E_respects_iso h

end PWS.LKStar.Units.Structural
