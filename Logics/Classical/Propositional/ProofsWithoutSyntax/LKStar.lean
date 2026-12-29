module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.Logic.Equiv.Sum

/-!
# Unit-free LK*, expansion nets and combinatorial proofs

McKinley, *Canonical Proof Nets for Classical Logic* (2012), Figs. 1 and 8, §5.1.
The two translations are independent recursions on a derivation. `I` traces tokens and
adds edges at multiplicative conjunctions. `EN` builds a typed forest of expansion trees.
`E` reads just such a forest. `I_eq_E_EN` proves equality with the same choice of wire
names, and `cpIso_of_netIso` allows a change of names.

A sequent is a list of occurrences. Rules work at the front, with explicit adjacent
exchanges as bookkeeping. The two inputs of contraction remain separate slots until
that very inference, even if their paths in the final conclusion will be identical.
-/

@[expose] public section

namespace PWS.LKStar

inductive Formula where
  | lit (name : ℕ) (neg : Bool)
  | conj (A B : Formula)
  | disj (A B : Formula)
  deriving DecidableEq, Repr

open Formula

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
and freshness need no hypothesis on the input. The two ends have opposite polarities. -/
def Deriv.Wire : {Γ : Seq} → Deriv Γ → Type
  | _, .ax _ => Unit
  | _, .ex _ p | _, .or₀ _ p | _, .or₁ _ p | _, .or₂ p | _, .ctr _ p => p.Wire
  | _, .and p q | _, .mix p q => p.Wire ⊕ q.Wire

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

/-! ## The direct translation

An entry stores the graph over *one* formula. A token is a wire and a polarity. A vertex
record gives its token and its path inside this root (false for left). On the image of the
translation every signed token occurs once in the forest. Couples have the same wire name.
An undirected edge is stored once, oriented by the left and right branches at its creation.
Those branches stay in that order in the conclusion. There are no edges across roots.
-/

abbrev Token (ι : Type) := ι × Bool
abbrev Path := List Bool

structure Graph (ι : Type) where
  vertices : Multiset (Token ι × Path)
  edges : Multiset (Token ι × Token ι)

abbrev CP (ι : Type) := Forest (fun _ => Graph ι)

namespace Graph

def empty : Graph ι := ⟨0, 0⟩

def point (x : ι) (s : Bool) : Graph ι := ⟨{((x, s), [])}, 0⟩

/-- Merge two copies of a formula, retaining the path within the common type. -/
def merge (g h : Graph ι) : Graph ι := ⟨g.vertices + h.vertices, g.edges + h.edges⟩

/-- Trace both principal occurrences. Only an ∧-rule creates the cross product of tokens.
The side contexts are handled separately in `direct`. -/
def fork (tensor : Bool) (g h : Graph ι) : Graph ι :=
  ⟨g.vertices.map (fun (x, p) => (x, false :: p)) +
     h.vertices.map (fun (x, p) => (x, true :: p)),
   g.edges + h.edges +
     (if tensor then Multiset.product (g.vertices.map Prod.fst) (h.vertices.map Prod.fst)
      else 0)⟩

def rename (f : ι → κ) (g : Graph ι) : Graph κ :=
  let t : Token ι → Token κ := Prod.map f id
  ⟨g.vertices.map (Prod.map t id), g.edges.map (Prod.map t t)⟩

end Graph

open Forest

/-- Trace an arbitrary labelling of the axioms through the inference rules. -/
def direct : {Γ : Seq} → (p : Deriv Γ) → (p.Wire → ι) → CP ι Γ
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

/-! ## Typed expansion trees (Defs. 15, 19–20) and the annotated calculus (Def. 24)

An atom's type supplies the polarity of its witnesses. At a conjunction each witness is
an ordered pair of subtrees. At a disjunction exactly one or both subtrees are present.
-/

structure Expansion (α : Type) where
  terms : Multiset α
  nonempty : terms ≠ 0

namespace Expansion

variable {α β : Type}

def one (a : α) : Expansion α := ⟨{a}, by simp⟩

def plus (s t : Expansion α) : Expansion α :=
  ⟨s.terms + t.terms, Multiset.card_pos.mp (by
    rw [Multiset.card_add]
    exact Nat.add_pos_left (Multiset.card_pos.mpr s.nonempty) _)⟩

def map (f : α → β) (s : Expansion α) : Expansion β :=
  ⟨s.terms.map f, by simp [s.nonempty]⟩

end Expansion

inductive OrTree (α β : Type) where
  | left (l : α)
  | right (r : β)
  | both (l : α) (r : β)

def Tree (ι : Type) : Formula → Type
  | .lit _ _ => Expansion ι
  | .conj A B => Expansion (Tree ι A × Tree ι B)
  | .disj A B => OrTree (Tree ι A) (Tree ι B)

abbrev Net (ι : Type) := Forest (Tree ι)

def contract : {A : Formula} → Contractible A → Tree ι A → Tree ι A → Tree ι A
  | _, .atom, x, y => Expansion.plus x y
  | _, .tensor, x, y => Expansion.plus x y

def annotate : {Γ : Seq} → (p : Deriv Γ) → (p.Wire → ι) → Net ι Γ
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

/-! ## Extraction (§5.1.2)

At a sum, take disjoint union, without adding edges across summands. Within each
conjunction witness, join its two children. Thus a pair is joined precisely when its
least common ancestor is a tensor witness.
-/

def Graph.collect {α : Type} (s : Multiset α) (f : α → Graph ι) : Graph ι :=
  ⟨s.bind (fun a => (f a).vertices), s.bind (fun a => (f a).edges)⟩

@[simp] lemma Graph.collect_one {α : Type} (a : α) (f : α → Graph ι) :
    collect {a} f = f a := by simp [collect]

lemma Graph.collect_add {α : Type} (s t : Multiset α) (f : α → Graph ι) :
    collect (s + t) f = (collect s f).merge (collect t f) := by
  simp [collect, merge]

def extract : (A : Formula) → Tree ι A → Graph ι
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
  | ax => rfl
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

Forgetting paths in either translation leaves exactly one copy of each signed wire.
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

lemma Graph.tokens_fork (b : Bool) (g h : Graph ι) :
    (fork b g h).vertices.map Prod.fst =
      g.vertices.map Prod.fst + h.vertices.map Prod.fst := by
  simp [fork, Multiset.map_map]

section
variable [DecidableEq ι]

private def AccountsFor {α : Type} (f : α → ι) (ts : Multiset (Token ι)) : Prop :=
  (∀ a s, ts.count (f a, s) = 1) ∧
  (∀ x s, (∀ a, f a ≠ x) → ts.count (x, s) = 0)

private lemma accountsFor_add {α β : Type} {f : α ⊕ β → ι} (hf : Function.Injective f)
    {u v : Multiset (Token ι)}
    (hu : AccountsFor (f ∘ Sum.inl) u) (hv : AccountsFor (f ∘ Sum.inr) v) :
    AccountsFor f (u + v) := by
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
    AccountsFor f (tokens (direct p f)) := by
  induction p with
  | ax =>
    change Unit → ι at f
    constructor
    · rintro ⟨⟩ s
      cases s <;> simp [tokens, direct, Graph.point]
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
    (tokens (I p)).count (x, s) = 1 :=
  (direct_accountsFor p id Function.injective_id).1 x s

theorem EN_count_token (p : Deriv Γ) [DecidableEq p.Wire] (x : p.Wire) (s : Bool) :
    (tokens (E (EN p))).count (x, s) = 1 := by
  rw [← I_eq_E_EN]
  exact I_count_token p x s

/-! ## Isomorphism

Renaming a wire renames both ends together. Root slots and paths are fixed, including
between equal formulas. In `LKStarAnnals.lean`, `cpDataIso_iff_cpIso` proves that on
the image of `I` this is exactly isomorphism of the graph, colouring and vertex map
of Hughes's Definition 4.1. The arbitrary vertex bijection there need only preserve
undirected adjacency, the colour relation and the map to the proposition.
-/

def Tree.rename (f : ι → κ) : (A : Formula) → Tree ι A → Tree κ A
  | .lit _ _, s => Expansion.map f s
  | .conj A B, s => Expansion.map (Prod.map (rename f A) (rename f B)) s
  | .disj A _, .left x => OrTree.left (rename f A x)
  | .disj _ B, .right y => OrTree.right (rename f B y)
  | .disj A B, .both x y => OrTree.both (rename f A x) (rename f B y)

def NetIso (m : Net ι Γ) (n : Net κ Γ) : Prop :=
  ∃ e : ι ≃ κ, Forest.map (Tree.rename e) m = n

def CPIso (g : CP ι Γ) (h : CP κ Γ) : Prop :=
  ∃ e : ι ≃ κ, Forest.map (fun _ => Graph.rename e) g = h

lemma Graph.rename_fork (f : ι → κ) (b : Bool) (g h : Graph ι) :
    (fork b g h).rename f = fork b (g.rename f) (h.rename f) := by
  cases b <;>
    simp [fork, rename, Multiset.product, Multiset.map_bind, Multiset.bind_map, Prod.map]

lemma Graph.rename_collect {α β : Type} (f : ι → κ) (s : Multiset α)
    (m : α → β) (g : α → Graph ι) (h : β → Graph κ)
    (eq : ∀ a, (g a).rename f = h (m a)) :
    (collect s g).rename f = collect (s.map m) h := by
  simp only [collect, rename, Multiset.map_bind, Multiset.bind_map]
  exact congrArg₂ Graph.mk
    (Multiset.bind_congr fun a _ => congrArg Graph.vertices (eq a))
    (Multiset.bind_congr fun a _ => congrArg Graph.edges (eq a))

lemma extract_rename (f : ι → κ) (A : Formula) (x : Tree ι A) :
    (extract A x).rename f = extract A (Tree.rename f A x) := by
  induction A with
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

lemma CPIso.refl (g : CP ι Γ) : CPIso g g := by
  refine ⟨Equiv.refl ι, ?_⟩
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    refine congrArg₂ Prod.mk ?_ (ih g.2)
    change Graph.rename id g.1 = g.1
    simp [Graph.rename, Prod.map]

theorem I_iso_E_EN (p : Deriv Γ) : CPIso (I p) (E (EN p)) := by
  rw [I_eq_E_EN]
  exact CPIso.refl _

/-- The N-net keeps the two endpoints of each named link and forgets the graph edges.
Comparing up to one common renaming retains the multiplicity of parallel links. -/
def NNet (g : CP ι Γ) := Forest.map (fun _ => Graph.vertices) g

def SameNNet (g : CP ι Γ) (h : CP κ Γ) : Prop :=
  ∃ e : ι ≃ κ, NNet (Forest.map (fun _ => Graph.rename e) g) = NNet h

/-! ## Examples -/

namespace Examples

open Deriv

abbrev pos (a : ℕ) := lit a false
abbrev neg (a : ℕ) := lit a true

/-- Move the first occurrence to the third slot. -/
def firstToThird {C : Formula} (p : Deriv (A :: B :: C :: Γ)) : Deriv (B :: C :: A :: Γ) :=
  ex (.keep .here) (ex .here p)

/-- Remark 4, pp. 21–22. The three negative occurrences in `three` are x, y, z. -/
abbrev triple := conj (conj (pos 0) (pos 0)) (pos 0)

def three : Deriv [neg 0, neg 0, neg 0, triple] :=
  ex (.keep (.keep .here)) (firstToThird (and (and (ax 0) (ax 0)) (ax 0)))

def yzFirst : Deriv [neg 0, triple] :=
  ctr .atom (ex .here (ctr .atom (firstToThird three)))

def xzFirst : Deriv [neg 0, triple] :=
  ctr .atom (ctr .atom (ex (.keep .here) three))

/-- Compare x + (y + z) with (x + z) + y. The two derivations have the very same
three axiom names, so even the identity renaming suffices. -/
theorem remark4_net : NetIso (EN yzFirst) (EN xzFirst) := by
  refine ⟨Equiv.refl _, ?_⟩
  refine congrArg₂ Prod.mk ?_ rfl
  apply Expansion.mk.injEq _ _ _ _ |>.mpr
  change ({Sum.inl (Sum.inl ())} + ({Sum.inl (Sum.inr ())} + {Sum.inr ()}) :
    Multiset ((Unit ⊕ Unit) ⊕ Unit)) =
    ({Sum.inl (Sum.inl ())} + {Sum.inr ()}) + {Sum.inl (Sum.inr ())}
  rw [add_comm ({Sum.inl (Sum.inr ())} : Multiset ((Unit ⊕ Unit) ⊕ Unit)), add_assoc]

theorem remark4 : NetIso (EN yzFirst) (EN xzFirst) ∧ CPIso (I yzFirst) (I xzFirst) :=
  ⟨remark4_net, cpIso_of_netIso remark4_net⟩

/-! ### §5.1.1, pp. 26–27. The names a, b, c, d are 0, 1, 2, 3. -/

abbrev leftSide := conj (disj (neg 0) (neg 1)) (disj (neg 2) (neg 3))
abbrev rightSide := conj (disj (pos 0) (pos 2)) (disj (pos 1) (pos 3))

/-- Join the leading formulas and disjoin the two remaining occurrences. -/
def andOr {C D : Formula} (p : Deriv [A, C]) (q : Deriv [B, D]) :
    Deriv [disj C D, conj A B] :=
  or₂ (firstToThird (and p q))

/-- Axioms in order a,c,b,d. Two witnesses on the negative side. -/
def contractLeft : Deriv [leftSide, rightSide] :=
  let ac := andOr (or₀ (neg 1) (ex .here (ax 0))) (or₀ (neg 3) (ex .here (ax 2)))
  let bd := andOr (or₁ (neg 0) (ex .here (ax 1))) (or₁ (neg 2) (ex .here (ax 3)))
  ctr .tensor (firstToThird (and ac bd))

/-- Axioms in order a,b,c,d. Two witnesses on the positive side. -/
def contractRight : Deriv [leftSide, rightSide] :=
  let ab := andOr (or₀ (pos 2) (ax 0)) (or₀ (pos 3) (ax 1))
  let cd := andOr (or₁ (pos 0) (ax 2)) (or₁ (pos 1) (ax 3))
  ex .here (ctr .tensor (firstToThird (and ab cd)))

theorem same_links : SameNNet (I contractLeft) (I contractRight) := by
  refine ⟨Equiv.sumSumSumComm Unit Unit Unit Unit, ?_⟩
  let a : contractRight.Wire := Sum.inl (Sum.inl ())
  let b : contractRight.Wire := Sum.inl (Sum.inr ())
  let c : contractRight.Wire := Sum.inr (Sum.inl ())
  let d : contractRight.Wire := Sum.inr (Sum.inr ())
  refine congrArg₂ Prod.mk ?_ (congrArg₂ Prod.mk ?_ rfl)
  · exact (Multiset.cons_inj_right ((a, true), [false, false])).mpr
      (Multiset.cons_swap ((c, true), [true, false]) ((b, true), [false, true])
        {((d, true), [true, true])})
  · exact (Multiset.cons_inj_right ((a, false), [false, false])).mpr
      (Multiset.cons_swap ((c, false), [false, true]) ((b, false), [true, false])
        {((d, false), [true, true])})

/-- Two single edges on the left in the first proof, a complete 2-by-2 join in the second. -/
theorem different_edges : ¬ CPIso (I contractLeft) (I contractRight) := by
  rintro ⟨e, h⟩
  have count := congrArg (fun g : CP contractRight.Wire [leftSide, rightSide] =>
    g.1.edges.card) h
  change (Multiset.map _ (I contractLeft).1.edges).card = (I contractRight).1.edges.card at count
  rw [Multiset.card_map] at count
  exact (by decide : (2 : ℕ) ≠ 4) count

theorem section511 :
    SameNNet (I contractLeft) (I contractRight) ∧
    ¬ NetIso (EN contractLeft) (EN contractRight) ∧
    ¬ CPIso (I contractLeft) (I contractRight) :=
  ⟨same_links, fun h => different_edges (cpIso_of_netIso h), different_edges⟩

/-! ### Example 9 and Peirce's law -/

abbrev antecedent := conj (disj (neg 0) (pos 1)) (neg 0)

/-- The sequent in (21), with the two positive p's contracted. -/
def example9 : Deriv [antecedent, pos 0] :=
  let x := or₀ (pos 1) (ex .here (ax 0))
  let y := ex .here (ax 0)
  ex .here (ctr .atom (firstToThird (and x y)))

def peirce : Deriv [disj antecedent (pos 0)] := or₂ example9

theorem peirce_net : EN example9 =
    (Expansion.one (OrTree.left (Expansion.one (Sum.inl ())), Expansion.one (Sum.inr ())),
     Expansion.plus (Expansion.one (Sum.inl ())) (Expansion.one (Sum.inr ())), ()) := rfl

end Examples
end PWS.LKStar
