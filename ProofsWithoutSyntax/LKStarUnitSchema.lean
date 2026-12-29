import ProofsWithoutSyntax.LKStarUnitMFCanon
import ProofsWithoutSyntax.LKStarMixFree

/-! # Finite schemes with units, as syntax

`Schema` of `LKStarG9Syntax` for the marked calculus with ⊤ and ⊥. A frame may also contain a truth
axiom, and a formula term may contain the constants. The hole disciplines are the same.
`Presents` and `FreePresents` ask for paths without `∗`, the second also without Mix.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Syn

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Marked (MPT MGood MProves)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

/-- The empty proof does not occur. -/
def _root_.PWS.LKStar.Units.Structural.Weak.Marked.MPT.StarFree : MPT → Prop
  | .one _ | .ax .. => True
  | .star => False
  | .un _ _ t | .wk _ _ t | .mark _ t => t.StarFree
  | .and _ t u | .mix t u => t.StarFree ∧ u.StarFree

@[simp] lemma starFree_readdress (σ : Addr → Addr) (t : MPT) :
    (t.readdress σ).StarFree ↔ t.StarFree := by
  induction t <;> simp_all [Weak.Marked.MPT.readdress, Weak.Marked.MPT.StarFree]

/-- An address term: digits on top of an address variable. -/
structure ATm where
  digits : List ℕ
  var : ℕ

inductive FTm where
  | var (i : ℕ)
  | top
  | bot
  | lit (n : ℕ) (β : Bool)
  | conj (A B : FTm)
  | disj (A B : FTm)

inductive RTm where
  | or₀ (B : FTm)
  | or₁ (A : FTm)
  | or₂
  | ctr

inductive Clause where
  | cone (s t : ATm)
  | point (s t : ATm)

inductive Frame where
  | hole (i : ℕ) (σ : List Clause)
  | one (a : ATm)
  | ax (a b : ATm) (n : ℕ)
  | star
  | un (r : RTm) (a : ATm) (t : Frame)
  | and (a : ATm) (t u : Frame)
  | mix (t u : Frame)
  | wk (a : ATm) (A : FTm) (t : Frame)
  | mark (a : ATm) (t : Frame)

/-- Side conditions: `ne a b` and `above a b` (`b` is `a` or an address above it). -/
inductive Cond where
  | ne (a b : ATm)
  | above (a b : ATm)

/-- The sequent of a hole: explicit occurrences and a possible context variable. -/
structure HoleSeq where
  explicit : List (ATm × FTm)
  ctx : Bool

structure Schema where
  lhs : Frame
  rhs : Frame
  conds : List Cond
  holes : ℕ → HoleSeq

/-- Values of the variables. -/
structure Val where
  addr : ℕ → Addr
  form : ℕ → Formula
  name : ℕ → ℕ

variable (V : Val)

def ATm.at (a : ATm) : Addr := a.digits ++ V.addr a.var

def FTm.at : FTm → Formula
  | .var i => V.form i
  | .top => .top
  | .bot => .bot
  | .lit n β => .lit (V.name n) β
  | .conj A B => .conj A.at B.at
  | .disj A B => .disj A.at B.at

def RTm.at : RTm → URule
  | .or₀ B => .or₀ (B.at V)
  | .or₁ A => .or₁ (A.at V)
  | .or₂ => .or₂
  | .ctr => .ctr

/-- The substitution of a clause list. The first clause that applies is used. -/
def subst : List Clause → Addr → Addr
  | [], z => z
  | .cone s t :: l, z =>
    if s.at V <:+ z then z.take (z.length - (s.at V).length) ++ t.at V else subst l z
  | .point s t :: l, z => if z = s.at V then t.at V else subst l z

def Cond.Holds : Cond → Prop
  | .ne a b => a.at V ≠ b.at V
  | .above a b => a.at V <:+ b.at V

namespace Frame

/-- The value of a frame in the marked calculus LK*W. -/
def fill (θ : ℕ → MPT) : Frame → MPT
  | .hole i [] => θ i
  | .hole i (c :: l) => (θ i).readdress (subst V (c :: l))
  | .one a => .one (a.at V)
  | .ax a b n => .ax (a.at V) (b.at V) (V.name n)
  | .star => .star
  | .un r a t => .un (r.at V) (a.at V) (t.fill θ)
  | .and a t u => .and (a.at V) (t.fill θ) (u.fill θ)
  | .mix t u => .mix (t.fill θ) (u.fill θ)
  | .wk a A t => .wk (a.at V) (A.at V) (t.fill θ)
  | .mark a t => .mark (a.at V) (t.fill θ)

/-- The hole occurrences. -/
def holes : Frame → List (ℕ × List Clause)
  | .hole i σ => [(i, σ)]
  | .one _ | .ax .. | .star => []
  | .un _ _ t | .wk _ _ t | .mark _ t => t.holes
  | .and _ t u | .mix t u => t.holes ++ u.holes

def uses (t : Frame) : List ℕ := t.holes.map Prod.fst

/-- Rule instances, marks included. -/
def size : Frame → ℕ
  | .hole .. | .star => 0
  | .one _ | .ax .. => 1
  | .un _ _ t | .wk _ _ t | .mark _ t => t.size + 1
  | .and _ t u | .mix t u => t.size + u.size + 1

def StarFree : Frame → Prop
  | .star => False
  | .hole .. | .one _ | .ax .. => True
  | .un _ _ t | .wk _ _ t | .mark _ t => t.StarFree
  | .and _ t u | .mix t u => t.StarFree ∧ u.StarFree

def MarkFree : Frame → Prop
  | .mark .. => False
  | .star | .hole .. | .one _ | .ax .. => True
  | .un _ _ t | .wk _ _ t => t.MarkFree
  | .and _ t u | .mix t u => t.MarkFree ∧ u.MarkFree

/-- Only cones are moved. -/
def Transport (t : Frame) : Prop :=
  ∀ h ∈ t.holes, ∀ c ∈ h.2, ∃ s t, c = Clause.cone s t

lemma uses_append {t u : Frame} {i : ℕ} :
    i ∈ (t.holes ++ u.holes).map Prod.fst ↔ i ∈ t.uses ∨ i ∈ u.uses := by
  simp only [uses, List.map_append, List.mem_append]

lemma fill_starFree {V : Val} {θ : ℕ → MPT} : ∀ {t : Frame}, t.StarFree →
    (∀ i ∈ t.uses, (θ i).StarFree) → (t.fill V θ).StarFree
  | .hole i [], _, h => h i (by simp [uses, holes])
  | .hole i (c :: l), _, h => by
    simpa only [fill, starFree_readdress] using h i (by simp [uses, holes])
  | .one _, _, _ | .ax .., _, _ => trivial
  | .star, h, _ => h.elim
  | .un _ _ t, k, h | .wk _ _ t, k, h | .mark _ t, k, h => fill_starFree (t := t) k h
  | .and _ t u, k, h | .mix t u, k, h =>
    ⟨fill_starFree k.1 fun i m => h i (uses_append.mpr (.inl m)),
      fill_starFree k.2 fun i m => h i (uses_append.mpr (.inr m))⟩

end Frame

/-- A sequent matches the explicit occurrences; without a context variable it has no
other. -/
def HoleSeq.Fits (H : HoleSeq) (Γ : ASeq) : Prop :=
  (∀ e ∈ H.explicit, Γ (e.1.at V) = some (e.2.at V)) ∧
    (H.ctx = false → ∀ z, Γ z ≠ none → ∃ e ∈ H.explicit, z = e.1.at V)

/-- Legal values: the side conditions hold and the holes prove their sequents. -/
def Schema.Legal (S : Schema) (θ : ℕ → MPT) : Prop :=
  (∀ c ∈ S.conds, c.Holds V) ∧ ∀ i ∈ S.lhs.uses, (S.holes i).Fits V (θ i).concl

variable {V}

/-- An application at the root. -/
def Schema.Root (S : Schema) (p q : MPT) : Prop :=
  ∃ (V : Val) (θ : ℕ → MPT), S.Legal V θ ∧ p = S.lhs.fill V θ ∧ q = S.rhs.fill V θ ∧
    MGood p ∧ MGood q ∧ p.concl = q.concl

/-- An application in a context. -/
def Schema.Step (S : Schema) (p q : MPT) : Prop :=
  ∃ (C : Weak.Marked.Context) (l r : MPT), S.Root l r ∧ p = C.plug l ∧ q = C.plug r

/-- Soundness for every application at the root. -/
def Schema.Sound (S : Schema) : Prop := ∀ p q, S.Root p q → Weak.Marked.Iso p q

/-- Soundness at the root gives soundness in every context. -/
theorem Schema.Sound.context {S : Schema} (h : S.Sound) {p q : MPT} (m : S.Step p q)
    (g : MGood p) (g' : MGood q) : Weak.Marked.Iso p q := by
  obtain ⟨C, l, r, m, rfl, rfl⟩ := m
  obtain ⟨V, θ, -, -, -, -, -, c⟩ := id m
  exact (h l r m).context C c g g'

/-- Both frames have at most `s` rules and each hole at most `s` explicit occurrences. -/
def Schema.Bounded (S : Schema) (s : ℕ) : Prop :=
  S.lhs.size ≤ s ∧ S.rhs.size ≤ s ∧ ∀ i, (S.holes i).explicit.length ≤ s

def Schema.StarFree (S : Schema) : Prop := S.lhs.StarFree ∧ S.rhs.StarFree

/-- The part common to the three classes. The left side uses each hole once, in place;
the right side uses holes of the left side and moves whole cones. -/
def Schema.Basic (S : Schema) : Prop :=
  S.lhs.uses.Nodup ∧ (∀ h ∈ S.lhs.holes, h.2 = []) ∧ S.rhs.uses ⊆ S.lhs.uses ∧ S.rhs.Transport

/-- Every hole is used exactly once on each side. -/
def Schema.Linear (S : Schema) : Prop := S.Basic ∧ S.rhs.uses.Nodup ∧ S.lhs.uses ⊆ S.rhs.uses

/-- A hole without a context variable may be omitted. -/
def Schema.Deletion (S : Schema) : Prop :=
  S.Basic ∧ S.rhs.uses.Nodup ∧ ∀ i ∈ S.lhs.uses, (S.holes i).ctx = true → i ∈ S.rhs.uses

/-- Bounded excision: a hole without a context variable may be omitted or repeated. -/
def Schema.Excision (S : Schema) : Prop :=
  S.Basic ∧ ∀ i ∈ S.lhs.uses, (S.holes i).ctx = true → S.rhs.uses.count i = 1

theorem Schema.Linear.deletion {S : Schema} (h : S.Linear) : S.Deletion :=
  ⟨h.1, h.2.1, fun _ m _ => h.2.2 m⟩

theorem Schema.Deletion.excision {S : Schema} (h : S.Deletion) : S.Excision :=
  ⟨h.1, fun i m c => List.count_eq_one_of_mem h.2.1 (h.2.2 i m c)⟩

/-- The edges of a family: its applications and the 24 rotations, in every context. -/
inductive Edge (𝓜 : List Schema) : MPT → MPT → Prop where
  | scheme {p q : MPT} {S : Schema} : S ∈ 𝓜 → S.Step p q → Edge 𝓜 p q
  | perm {p q : MPT} (C : Weak.Marked.Context) : Weak.Marked.Rotation p q →
      Edge 𝓜 (C.plug p) (C.plug q)

/-- A vertex of a path: a marked proof of `Γ` without `∗`. -/
def FreeVertex (Γ : ASeq) (t : MPT) : Prop := MProves t Γ ∧ t.StarFree

/-- A family is a presentation without `∗` when its paths through `∗`-free marked proofs
give the equality of combinatorial proofs on the ordinary proofs of every sequent. -/
def Presents (𝓜 : List Schema) : Prop :=
  ∀ (Γ : ASeq) (p q : Weak.WPT), Weak.WProves p Γ → Weak.WProves q Γ →
    (Weak.HubIso p q ↔ LKStar.MixFree.PathIn (FreeVertex Γ) (Edge 𝓜)
      (Weak.Marked.embed p) (Weak.Marked.embed q))

/-- The same for Mix-free proofs, with paths of Mix-free proofs. -/
def FreePresents (𝓜 : List Schema) : Prop :=
  ∀ (Γ : ASeq) (p q : Weak.WPT), Weak.WProves p Γ → Weak.WProves q Γ →
    MixFree.wMixes p = 0 → MixFree.wMixes q = 0 →
    (Weak.HubIso p q ↔ LKStar.MixFree.PathIn (fun t => FreeVertex Γ t ∧ Weak.Marked.mMixes t = 0)
      (Edge 𝓜) (Weak.Marked.embed p) (Weak.Marked.embed q))

end PWS.LKStar.Units.Structural.Syn
