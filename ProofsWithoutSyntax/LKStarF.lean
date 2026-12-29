import ProofsWithoutSyntax.LKStarMFCanon

/-! # Full unit-free LK: contraction and identity on every formula (G5e, milestone A)

The full marked syntax `FPT` has the constructors of `Marked.MPT` and one more
leaf, the identity `ident p q A` on a compound formula `A`. Atomic identity keeps
the convention of `WPT.ax`: `ax p q a` proves `a` at `p` and `¬a` at `q`. A
compound identity proves `A` at `p` and `A.dual` at `q`. Contraction is typed
by `URule.fseq`, which accepts any formula. `URule.graph` already merges the
two copies leaf by leaf.

The direct lax drawing traces a compound identity by its recursive
η-expansion: `idPos A` and `idNeg A` are the graphs of `η_A(p,q)` at `p` and
at `q`. There is one wire for each literal leaf of `A`, so the drawing does
not depend on the addresses `p,q`. Marks and `∗` behave as in G5d.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar

/-- De Morgan duality. -/
def Formula.dual : Formula → Formula
  | .lit a b => .lit a (!b)
  | .conj A B => .disj A.dual B.dual
  | .disj A B => .conj A.dual B.dual

@[simp] lemma Formula.dual_dual (A : Formula) : A.dual.dual = A := by
  induction A <;> simp [Formula.dual, *]

end PWS.LKStar

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

/-! ## Compound identities -/

/-- The formulas of a compound identity. -/
def Compound : Formula → Prop
  | .lit .. => False
  | _ => True

/-- One wire for each literal leaf. -/
def Leaf : Formula → Type
  | .lit .. => Unit
  | .conj A B | .disj A B => Leaf A ⊕ Leaf B

@[instance_reducible] def Leaf.fintype : (A : Formula) → Fintype (Leaf A)
  | .lit .. => inferInstanceAs (Fintype Unit)
  | .conj A B | .disj A B =>
    letI := Leaf.fintype A
    letI := Leaf.fintype B
    inferInstanceAs (Fintype (Leaf A ⊕ Leaf B))

attribute [instance] Leaf.fintype

/-- The atom of a leaf. -/
def leafAtom : (A : Formula) → Leaf A → ℕ
  | .lit a _, _ => a
  | .conj A B, w | .disj A B, w => Sum.elim (leafAtom A) (leafAtom B) w

/-- The polarity of a leaf, as the token flag of `A` at `p`. -/
def leafSign : (A : Formula) → Leaf A → Bool
  | .lit _ b, _ => b
  | .conj A B, w | .disj A B, w => Sum.elim (leafSign A) (leafSign B) w

/-- The drawing of `η_A(p,q)` at `p`. -/
def idPos : (A : Formula) → (Leaf A → ι) → Graph ι
  | .lit _ b, f => point (f ()) b
  | .conj A B, f => fork true (idPos A (f ∘ Sum.inl)) (idPos B (f ∘ Sum.inr))
  | .disj A B, f => fork false (idPos A (f ∘ Sum.inl)) (idPos B (f ∘ Sum.inr))

/-- The drawing of `η_A(p,q)` at `q`, over `A.dual`. -/
def idNeg : (A : Formula) → (Leaf A → ι) → Graph ι
  | .lit _ b, f => point (f ()) (!b)
  | .conj A B, f => fork false (idNeg A (f ∘ Sum.inl)) (idNeg B (f ∘ Sum.inr))
  | .disj A B, f => fork true (idNeg A (f ∘ Sum.inl)) (idNeg B (f ∘ Sum.inr))

lemma mem_idPos {A : Formula} {f : Leaf A → ι} {u : Token ι} :
    u ∈ (idPos A f).support ↔ ∃ w, (f w, leafSign A w) = u := by
  induction A with
  | lit a b =>
    change u ∈ (point (f ()) b).support ↔ ∃ w : Unit, (f w, b) = u
    simp only [Graph.support, Graph.point, Multiset.map_singleton, Multiset.mem_singleton]
    exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | conj A B iA iB | disj A B iA iB =>
    change u ∈ (fork _ (idPos A (f ∘ Sum.inl)) (idPos B (f ∘ Sum.inr))).support ↔
      ∃ w : Leaf A ⊕ Leaf B, (f w, Sum.elim (leafSign A) (leafSign B) w) = u
    rw [support_fork, Multiset.mem_add, iA, iB, Sum.exists]
    rfl

lemma mem_idNeg {A : Formula} {f : Leaf A → ι} {u : Token ι} :
    u ∈ (idNeg A f).support ↔ ∃ w, (f w, !leafSign A w) = u := by
  induction A with
  | lit a b =>
    change u ∈ (point (f ()) (!b)).support ↔ ∃ w : Unit, (f w, !b) = u
    simp only [Graph.support, Graph.point, Multiset.map_singleton, Multiset.mem_singleton]
    exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | conj A B iA iB | disj A B iA iB =>
    change u ∈ (fork _ (idNeg A (f ∘ Sum.inl)) (idNeg B (f ∘ Sum.inr))).support ↔
      ∃ w : Leaf A ⊕ Leaf B, (f w, !Sum.elim (leafSign A) (leafSign B) w) = u
    rw [support_fork, Multiset.mem_add, iA, iB, Sum.exists]
    rfl

lemma nodup_idPos {A : Formula} {f : Leaf A → ι} (hf : Function.Injective f) :
    (idPos A f).support.Nodup := by
  induction A with
  | lit a b => simp [idPos, Graph.support, Graph.point]
  | conj A B iA iB | disj A B iA iB =>
    change (fork _ (idPos A (f ∘ Sum.inl)) (idPos B (f ∘ Sum.inr))).support.Nodup
    simp only [support_fork, Multiset.nodup_add]
    refine ⟨iA (hf.comp Sum.inl_injective), iB (hf.comp Sum.inr_injective), ?_⟩
    rw [Multiset.disjoint_left]
    intro u a b
    obtain ⟨v, rfl⟩ := mem_idPos.mp a
    obtain ⟨w, e⟩ := mem_idPos.mp b
    exact Sum.inr_ne_inl (hf (congrArg Prod.fst e))

lemma nodup_idNeg {A : Formula} {f : Leaf A → ι} (hf : Function.Injective f) :
    (idNeg A f).support.Nodup := by
  induction A with
  | lit a b => simp [idNeg, Graph.support, Graph.point]
  | conj A B iA iB | disj A B iA iB =>
    change (fork _ (idNeg A (f ∘ Sum.inl)) (idNeg B (f ∘ Sum.inr))).support.Nodup
    simp only [support_fork, Multiset.nodup_add]
    refine ⟨iA (hf.comp Sum.inl_injective), iB (hf.comp Sum.inr_injective), ?_⟩
    rw [Multiset.disjoint_left]
    intro u a b
    obtain ⟨v, rfl⟩ := mem_idNeg.mp a
    obtain ⟨w, e⟩ := mem_idNeg.mp b
    exact Sum.inr_ne_inl (hf (congrArg Prod.fst e))

lemma typed_idPos {A : Formula} {f : Leaf A → ι} {name : ι → ℕ} (hf : Function.Injective f)
    (hn : ∀ w, name (f w) = leafAtom A w) : Typed name A (idPos A f) := by
  induction A with
  | lit a b => exact shape_point a _ (hn ()) b
  | conj A B iA iB =>
    exact shape_and (iA (hf.comp Sum.inl_injective) (fun w => hn (.inl w)))
      (iB (hf.comp Sum.inr_injective) (fun w => hn (.inr w))) (nodup_idPos (A := .conj A B) hf)
  | disj A B iA iB =>
    exact shape_or (iA (hf.comp Sum.inl_injective) (fun w => hn (.inl w)))
      (iB (hf.comp Sum.inr_injective) (fun w => hn (.inr w))) (nodup_idPos (A := .disj A B) hf)

lemma typed_idNeg {A : Formula} {f : Leaf A → ι} {name : ι → ℕ} (hf : Function.Injective f)
    (hn : ∀ w, name (f w) = leafAtom A w) : Typed name A.dual (idNeg A f) := by
  induction A with
  | lit a b => exact shape_point a _ (hn ()) (!b)
  | conj A B iA iB =>
    exact shape_or (iA (hf.comp Sum.inl_injective) (fun w => hn (.inl w)))
      (iB (hf.comp Sum.inr_injective) (fun w => hn (.inr w))) (nodup_idNeg (A := .conj A B) hf)
  | disj A B iA iB =>
    exact shape_and (iA (hf.comp Sum.inl_injective) (fun w => hn (.inl w)))
      (iB (hf.comp Sum.inr_injective) (fun w => hn (.inr w))) (nodup_idNeg (A := .disj A B) hf)

lemma rename_idPos (A : Formula) (f : Leaf A → ι) (g : ι → κ) :
    (idPos A f).rename g = idPos A (g ∘ f) := by
  induction A with
  | lit a b =>
    change (point (f ()) b).rename g = point (g (f ())) b
    simp [Graph.rename, Graph.point]
  | conj A B iA iB | disj A B iA iB =>
    change (fork _ _ _).rename g = fork _ _ _
    rw [rename_fork, iA, iB]; rfl

lemma rename_idNeg (A : Formula) (f : Leaf A → ι) (g : ι → κ) :
    (idNeg A f).rename g = idNeg A (g ∘ f) := by
  induction A with
  | lit a b =>
    change (point (f ()) (!b)).rename g = point (g (f ())) (!b)
    simp [Graph.rename, Graph.point]
  | conj A B iA iB | disj A B iA iB =>
    change (fork _ _ _).rename g = fork _ _ _
    rw [rename_fork, iA, iB]; rfl

/-! ## Typing contraction on every formula -/

/-- The formula a unary rule writes at `x`. Contraction accepts any formula. -/
def _root_.PWS.LKStar.Perm.URule.fseq (x : Addr) (Γ : ASeq) : URule → Option Formula
  | .or₀ B => (Γ (0 :: x)).map (fun A => disj A B)
  | .or₁ A => (Γ (1 :: x)).map (fun B => disj A B)
  | .or₂ => match Γ (0 :: x), Γ (1 :: x) with
    | some A, some B => some (disj A B)
    | _, _ => none
  | .ctr => match Γ (2 :: x), Γ (3 :: x) with
    | some A, some B => if B = A then some A else none
    | _, _ => none

lemma _root_.PWS.LKStar.Perm.URule.fseq_congr (r : URule) {x : Addr} {Γ Γ' : ASeq}
    (h : ∀ d ∈ r.digits, Γ (d :: x) = Γ' (d :: x)) : r.fseq x Γ = r.fseq x Γ' := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.fseq, h]

lemma _root_.PWS.LKStar.Perm.URule.fseq_shift (r : URule) {x x' : Addr} {Γ Γ' : ASeq}
    (h : ∀ d ∈ r.digits, Γ' (d :: x') = Γ (d :: x)) : r.fseq x' Γ' = r.fseq x Γ := by
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [URule.fseq, h]

/-- The old typing is the restriction of the full one. -/
lemma _root_.PWS.LKStar.Perm.URule.fseq_of_seq {r : URule} {x : Addr} {Γ : ASeq}
    (h : r.seq x Γ ≠ none) : r.fseq x Γ = r.seq x Γ := by
  cases r with
  | or₀ | or₁ | or₂ => rfl
  | ctr =>
    obtain ⟨A, a, b, c⟩ := ctr_seq_ne_none h
    simp [URule.fseq, URule.seq, a, b, c]

lemma fctr_seq_ne_none {x : Addr} {Γ : ASeq} (h : URule.ctr.fseq x Γ ≠ none) :
    ∃ A, Γ (2 :: x) = some A ∧ Γ (3 :: x) = some A := by
  simp only [URule.fseq] at h
  split at h
  · rename_i A B h2 h3
    split_ifs at h with hc
    · exact ⟨A, h2, hc ▸ h3⟩
    · exact absurd rfl h
  · exact absurd rfl h

lemma fctr_seq_eq {x : Addr} {Γ : ASeq} {A : Formula} (h2 : Γ (2 :: x) = some A)
    (h3 : Γ (3 :: x) = some A) : URule.ctr.fseq x Γ = some A := by
  simp [URule.fseq, h2, h3]

/-- The inputs of a unary rule are present. -/
lemma _root_.PWS.LKStar.Perm.URule.finput_ne_none {r : URule} {x : Addr} {Γ : ASeq}
    (h : r.fseq x Γ ≠ none) {z : Addr} (hz : z ∈ r.digits.map (· :: x)) : Γ z ≠ none := by
  obtain ⟨d, hd, rfl⟩ := mem_inputs.mp hz
  revert h
  cases r <;> simp only [URule.digits, List.mem_cons, List.not_mem_nil, or_false] at hd <;>
    rcases hd with rfl | rfl <;> simp only [URule.fseq] <;> intro h e <;> simp [e] at h

/-! ## Proof trees -/

/-- Full marked proof trees. `ax p q a` proves `a` at `p` and `¬a` at `q`; `id p q A`
proves the compound formula `A` at `p` and `A.dual` at `q`. -/
inductive FPT where
  | ax (pos neg : Addr) (a : ℕ)
  | ident (p q : Addr) (A : Formula)
  | un (r : URule) (x : Addr) (t : FPT)
  | and (x : Addr) (l r : FPT)
  | mix (l r : FPT)
  | wk (x : Addr) (A : Formula) (t : FPT)
  | star
  | mark (x : Addr) (t : FPT)

def FPT.concl : FPT → ASeq
  | .ax p q a => axOp p q (lit a false) (lit a true)
  | .ident p q A => axOp p q A A.dual
  | .un r x t => unOp r x (r.fseq x t.concl) t.concl
  | .and x t₁ t₂ => andOp x (andSeq x t₁.concl t₂.concl) t₁.concl t₂.concl
  | .wk x A t => addRoot x A t.concl
  | .mix t₁ t₂ => mixOp t₁.concl t₂.concl
  | .star => fun _ => none
  | .mark _ t => t.concl

/-- Well-formedness: inputs present, new addresses fresh, binary contexts disjoint. -/
def FPT.WF : FPT → Prop
  | .ax p q _ => p ≠ q
  | .ident p q A => Compound A ∧ p ≠ q
  | .un r x t => t.WF ∧ r.fseq x t.concl ≠ none ∧ t.concl x = none
  | .and x t₁ t₂ => t₁.WF ∧ t₂.WF ∧ t₁.concl (0 :: x) ≠ none ∧ t₂.concl (1 :: x) ≠ none ∧
      t₁.concl x = none ∧ t₂.concl x = none ∧ Disj t₁.concl t₂.concl
  | .mix t₁ t₂ => t₁.WF ∧ t₂.WF ∧ Disj t₁.concl t₂.concl
  | .wk x _ t => t.WF ∧ t.concl x = none
  | .star => True
  | .mark x t => t.WF ∧ t.concl x ≠ none

/-- A derivation of `Γ`. -/
def FProves (t : FPT) (Γ : ASeq) : Prop := t.WF ∧ t.concl = Γ ∧ Incomp Γ

/-- Well-formed with incomparable conclusion. -/
def FGood (t : FPT) : Prop := t.WF ∧ Incomp t.concl

/-- One wire per atomic axiom and per literal leaf of a compound identity. -/
def FPT.Wire : FPT → Type
  | .ax .. => Unit
  | .ident _ _ A => Leaf A
  | .un _ _ t => t.Wire
  | .and _ t₁ t₂ => t₁.Wire ⊕ t₂.Wire
  | .mix t₁ t₂ => t₁.Wire ⊕ t₂.Wire
  | .wk _ _ t => t.Wire
  | .star => Empty
  | .mark _ t => t.Wire

/-- Ordinary trees: no marks and no empty proof. -/
def FPT.Ordinary : FPT → Prop
  | .ax .. | .ident .. => True
  | .un _ _ t | .wk _ _ t => t.Ordinary
  | .and _ t₁ t₂ | .mix t₁ t₂ => t₁.Ordinary ∧ t₂.Ordinary
  | .star | .mark .. => False

/-- The number of Mix inferences. -/
def fMixes : FPT → ℕ
  | .ax .. | .ident .. | .star => 0
  | .un _ _ p | .wk _ _ p | .mark _ p => fMixes p
  | .and _ p q => fMixes p + fMixes q
  | .mix p q => fMixes p + fMixes q + 1

lemma FGood.un {r : URule} {x : Addr} {t : FPT} (h : FGood (.un r x t)) : FGood t :=
  ⟨h.1.1, incomp_of_unOp h.2 h.1.2.1 h.1.2.2⟩

lemma andSeq_live {x : Addr} {t₁ t₂ : FPT} (h₁ : t₁.concl (0 :: x) ≠ none)
    (h₂ : t₂.concl (1 :: x) ≠ none) : andSeq x t₁.concl t₂.concl ≠ none := by
  unfold andSeq andV
  cases e₁ : t₁.concl (0 :: x) <;> cases e₂ : t₂.concl (1 :: x) <;> simp_all

lemma FGood.and {x : Addr} {t₁ t₂ : FPT} (h : FGood (.and x t₁ t₂)) : FGood t₁ ∧ FGood t₂ := by
  obtain ⟨⟨w₁, w₂, h₀, h₁, hx₁, hx₂, hd⟩, hi⟩ := h
  have := incomp_of_andOp hi (andSeq_live h₀ h₁) h₀ h₁ hx₁ hx₂ hd
  exact ⟨⟨w₁, this.1⟩, ⟨w₂, this.2⟩⟩

lemma FGood.mix {t₁ t₂ : FPT} (h : FGood (.mix t₁ t₂)) : FGood t₁ ∧ FGood t₂ := by
  have := incomp_of_mixOp h.2
  exact ⟨⟨h.1.1, this.1⟩, ⟨h.1.2.1, this.2⟩⟩

lemma FGood.wk {x : Addr} {A : Formula} {t : FPT} (h : FGood (.wk x A t)) : FGood t := by
  refine ⟨h.1.1,?_⟩
  have lift (z : Addr) (e : t.concl z ≠ none) : (FPT.wk x A t).concl z ≠ none := by
    by_cases eq : z = x <;> simp [FPT.concl, addRoot, eq,e]
  exact fun y z a b => h.2 y z (lift y a) (lift z b)

variable {x : Addr} {t : FPT} {Γ : ASeq}

lemma FGood.mark (h : FGood (.mark x t)) : FGood t := ⟨h.1.1,h.2⟩
lemma FProves.good (h : FProves t Γ) : FGood t := ⟨h.1,by rw [h.2.1]; exact h.2.2⟩

/-- Every address created in a tree: identity ends and rule outputs. -/
def FPT.Occurs : FPT → Addr → Prop
  | .ax p q _, z | .ident p q _, z => z = p ∨ z = q
  | .un _ x t, z => z = x ∨ t.Occurs z
  | .and x t₁ t₂, z => z = x ∨ t₁.Occurs z ∨ t₂.Occurs z
  | .mix t₁ t₂, z => t₁.Occurs z ∨ t₂.Occurs z
  | .wk x _ t, z => z = x ∨ t.Occurs z
  | .star, _ => False
  | .mark _ t,z => t.Occurs z

/-- The principal addresses of the unary rules and conjunctions of a tree. -/
def FPT.Principals : FPT → Addr → Prop
  | .ax .., _ | .ident .., _ => False
  | .un _ x t, z => z = x ∨ t.Principals z
  | .and x t₁ t₂, z => z = x ∨ t₁.Principals z ∨ t₂.Principals z
  | .mix t₁ t₂, z => t₁.Principals z ∨ t₂.Principals z
  | .wk _ _ t, z => t.Principals z
  | .star, _ => False
  | .mark _ t,z => t.Principals z

lemma FPT.occurs_of_principals {t : FPT} {z : Addr} (h : t.Principals z) : t.Occurs z := by
  induction t with
  | ax | ident => exact h.elim
  | un r x t ih => exact h.imp _root_.id ih
  | and x t₁ t₂ ih₁ ih₂ => exact h.imp _root_.id (Or.imp ih₁ ih₂)
  | mix t₁ t₂ ih₁ ih₂ => exact h.imp ih₁ ih₂
  | wk _ _ _ ih => exact .inr (ih h)
  | star => cases h
  | mark _ _ ih => exact ih h

lemma wconcl_un_ne_none_of {r : URule} {x z : Addr} {t : FPT} (h : t.concl z ≠ none)
    (hz : z ∉ r.digits.map (· :: x)) (hx : t.concl x = none) : (FPT.un r x t).concl z ≠ none := by
  have : z ≠ x := fun e => h (e ▸ hx)
  simpa [FPT.concl, unOp, this, hz] using h

/-- Every created address lies below some occurrence of the conclusion. -/
lemma FPT.exists_root {t : FPT} (hw : t.WF) {z : Addr} (hz : t.Occurs z) :
    ∃ y, t.concl y ≠ none ∧ y <:+ z := by
  induction t generalizing z with
  | ax p q a =>
    rcases hz with rfl | rfl
    · exact ⟨z, by simp [FPT.concl, axOp], List.suffix_refl _⟩
    · refine ⟨z, ?_, List.suffix_refl _⟩
      by_cases h : z = p <;> simp [FPT.concl, axOp, h]
  | ident p q A =>
    rcases hz with rfl | rfl
    · exact ⟨z, by simp [FPT.concl, axOp], List.suffix_refl _⟩
    · refine ⟨z, ?_, List.suffix_refl _⟩
      by_cases h : z = p <;> simp [FPT.concl, axOp, h]
  | un r x t ih =>
    obtain ⟨wt, hs, hx⟩ := hw
    have hxx : (FPT.un r x t).concl x ≠ none := by simpa [FPT.concl, unOp] using hs
    rcases hz with rfl | hz
    · exact ⟨z, hxx, List.suffix_refl _⟩
    obtain ⟨y, hy, hyz⟩ := ih wt hz
    by_cases hin : y ∈ r.digits.map (· :: x)
    · obtain ⟨d, -, rfl⟩ := mem_inputs.mp hin
      exact ⟨x, hxx, suffix_of_cons_suffix hyz⟩
    · exact ⟨y, wconcl_un_ne_none_of hy hin hx, hyz⟩
  | and x t₁ t₂ ih₁ ih₂ =>
    obtain ⟨w₁, w₂, h₀, h₁, hx₁, hx₂, hd⟩ := hw
    have hxx : (FPT.and x t₁ t₂).concl x ≠ none := by
      simpa [FPT.concl, andOp] using andSeq_live h₀ h₁
    have lift : ∀ y, (t₁.concl y ≠ none ∨ t₂.concl y ≠ none) → y <:+ z →
        ∃ y, (FPT.and x t₁ t₂).concl y ≠ none ∧ y <:+ z := by
      intro y hy hyz
      by_cases h0 : y = 0 :: x
      · exact ⟨x, hxx, suffix_of_cons_suffix (h0 ▸ hyz)⟩
      by_cases h1 : y = 1 :: x
      · exact ⟨x, hxx, suffix_of_cons_suffix (h1 ▸ hyz)⟩
      have hyx : y ≠ x := by rintro rfl; simp_all
      refine ⟨y, ?_, hyz⟩
      simp only [FPT.concl, andOp, hyx, h0, h1, ite_false, ne_eq,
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
    have lift : ∀ y, (t₁.concl y ≠ none ∨ t₂.concl y ≠ none) → (FPT.mix t₁ t₂).concl y ≠ none := by
      intro y hy
      simp only [FPT.concl, mixOp, ne_eq, Option.or_eq_none_iff, not_and]
      rcases hy with hy | hy
      · exact fun e => absurd e hy
      · exact fun _ => hy
    rcases hz with hz | hz
    · obtain ⟨y, hy, hyz⟩ := ih₁ w₁ hz; exact ⟨y, lift y (.inl hy), hyz⟩
    · obtain ⟨y, hy, hyz⟩ := ih₂ w₂ hz; exact ⟨y, lift y (.inr hy), hyz⟩
  | wk x A t ih =>
    rcases hz with rfl | hz
    · exact ⟨z,by simp [FPT.concl,addRoot],List.suffix_refl _⟩
    obtain ⟨w,hw,hwz⟩ := ih hw.1 hz
    exact ⟨w,by by_cases eq : w = x <;> simp [FPT.concl,addRoot,eq,hw],hwz⟩
  | star => cases hz
  | mark _ _ ih => exact ih hw.1 hz

/-- **Fact (A).** Every address of every sequent has exactly one root. -/
theorem wexists_unique_root {t : FPT} {Γ : ASeq} (h : FProves t Γ) {z : Addr} (hz : t.Occurs z) :
    ∃! y, Γ y ≠ none ∧ y <:+ z := by
  obtain ⟨hw, rfl, hi⟩ := h
  obtain ⟨y, hy, hyz⟩ := FPT.exists_root hw hz
  refine ⟨y, ⟨hy, hyz⟩, fun y' ⟨hy', hyz'⟩ => ?_⟩
  rcases List.suffix_or_suffix_of_suffix hyz' hyz with h' | h'
  · exact hi y' y hy' hy h'
  · exact (hi y y' hy hy' h').symm

lemma FGood.eq_of_occurs {t : FPT} (h : FGood t) {w y : Addr} (hw : t.concl w ≠ none)
    (hy : t.Occurs y) (hyw : y <:+ w) : y = w := by
  obtain ⟨c, hc, hcy⟩ := FPT.exists_root h.1 hy
  have := h.2 c w hc hw (hcy.trans hyw)
  subst this
  exact suffix_antisymm hyw hcy

/-- No rule of the premise of a unary rule at `x` acts at or above `x`. -/
lemma FGood.not_principal_above {r : URule} {x : Addr} {t : FPT} (h : FGood (.un r x t))
    {d : ℕ} (hd : d ∈ r.digits) {y : Addr} (hy : t.Principals y) : ¬ y <:+ x := by
  intro hyx
  have hg := h.un
  have hin : t.concl (d :: x) ≠ none :=
    URule.finput_ne_none h.1.2.1 (mem_inputs.mpr ⟨d, hd, rfl⟩)
  have := hg.eq_of_occurs hin (FPT.occurs_of_principals hy) (hyx.trans (List.suffix_cons d x))
  subst this
  exact not_cons_suffix_self d x hyx

lemma FGood.child_none {t : FPT} (h : FGood t) {y : Addr} (hy : t.concl y ≠ none) (d : ℕ) :
    t.concl (d :: y) = none :=
  h.2.eq_none_below hy (List.suffix_cons d y) (cons_ne_self d y)

lemma FGood.un_seq {r : URule} {x : Addr} {t : FPT} (h : FGood (.un r x t)) :
    (FPT.un r x t).concl x ≠ none := by
  simpa [FPT.concl] using h.1.2.1

lemma FGood.and_self {x : Addr} {t₁ t₂ : FPT} (h : FGood (.and x t₁ t₂)) :
    (FPT.and x t₁ t₂).concl x ≠ none := by
  simpa [FPT.concl] using andSeq_live h.1.2.2.1 h.1.2.2.2.1

/-! ## The direct lax drawing -/

/-- Label each wire. Weakening creates a slot containing the empty graph. A compound
identity is traced by its η-expansion. -/
def lax : (t : FPT) → (t.Wire → ι) → Addr → Option (Graph ι)
  | .ax p q _, f => axOp p q (Graph.point (f ()) false) (Graph.point (f ()) true)
  | .ident p q A, f => axOp p q (idPos A f) (idNeg A f)
  | .un r x t, f => unOp r x (r.graph x (lax t f)) (lax t f)
  | .and x t₁ t₂, f => andOp x (andV (Graph.fork true) x (lax t₁ (f ∘ Sum.inl))
      (lax t₂ (f ∘ Sum.inr))) (lax t₁ (f ∘ Sum.inl)) (lax t₂ (f ∘ Sum.inr))
  | .mix t₁ t₂, f => mixOp (lax t₁ (f ∘ Sum.inl)) (lax t₂ (f ∘ Sum.inr))
  | .wk x _ t, f => addRoot x .empty (lax t f)
  | .star, _ => fun _ => none
  | .mark _ t, f => lax t f

def Ilax (t : FPT) := lax t id

variable {t p q : FPT} {x y z : Addr} {r : URule} {A B : Formula} {f : t.Wire → ι}

lemma graph_inputs (h : r.fseq x t.concl ≠ none) {N : Drawing ι}
    (e : ∀ z, N z = none ↔ t.concl z = none) : r.graph x N ≠ none := by
  have hn (i) (hi : i ∈ r.digits) : N (i :: x) ≠ none :=
    fun k => URule.finput_ne_none h (mem_inputs.mpr ⟨i,hi,rfl⟩) ((e _).mp k)
  cases r with
  | or₀ B => simp [URule.graph, hn 0 (by simp [URule.digits])]
  | or₁ A => simp [URule.graph, hn 1 (by simp [URule.digits])]
  | or₂ =>
    obtain ⟨_,a⟩ := Option.ne_none_iff_exists'.mp (hn 0 (by simp [URule.digits]))
    obtain ⟨_,b⟩ := Option.ne_none_iff_exists'.mp (hn 1 (by simp [URule.digits]))
    simp [URule.graph,a,b]
  | ctr =>
    obtain ⟨_,a⟩ := Option.ne_none_iff_exists'.mp (hn 2 (by simp [URule.digits]))
    obtain ⟨_,b⟩ := Option.ne_none_iff_exists'.mp (hn 3 (by simp [URule.digits]))
    simp [URule.graph,a,b]

theorem lax_none (h : t.WF) : lax t f z = none ↔ t.concl z = none := by
  induction t generalizing z with
  | ax => simp only [lax,FPT.concl,axOp]; split_ifs <;> simp
  | ident => simp only [lax,FPT.concl,axOp]; split_ifs <;> simp
  | wk x A t ih =>
    change t.Wire → ι at f
    simp only [lax,FPT.concl,addRoot]; split_ifs
    · simp
    · exact ih h.1
  | un r x t ih =>
    change t.Wire → ι at f
    have hg := graph_inputs h.2.1 (N := lax t f) (fun z => ih h.1)
    simp only [lax,FPT.concl,unOp]; split_ifs <;> simp [hg,h.2.1,ih h.1]
  | mix p q ip iq =>
    simp [lax, FPT.concl,mixOp,Option.or_eq_none_iff,ip h.1,iq h.2.1]
  | and x p q ip iq =>
    obtain ⟨hp,hq,h0,h1,_⟩ := h
    have h₀ : lax p (f ∘ Sum.inl) (0 :: x) ≠ none := fun e => h0 ((ip hp).mp e)
    have h₁ : lax q (f ∘ Sum.inr) (1 :: x) ≠ none := fun e => h1 ((iq hq).mp e)
    obtain ⟨_,l⟩ := Option.ne_none_iff_exists'.mp h₀
    obtain ⟨_,r⟩ := Option.ne_none_iff_exists'.mp h₁
    simp only [lax,FPT.concl,andOp]; split_ifs
    · simp [andSeq_live h0 h1,andV,l,r]
    all_goals simp [Option.or_eq_none_iff,ip hp,iq hq]
  | star => simp [lax,FPT.concl]
  | mark _ _ ih => exact ih h.1

/-- **Distinct tokens** in the graph of a well-formed tree with an injective labelling. -/
theorem distinct_lax {t : FPT} (hw : t.WF) {f : t.Wire → ι} (hf : Function.Injective f) :
    UniqueEnds (lax t f) (Set.range f) := by
  induction t with
  | ax p q a =>
    have hpq : p ≠ q := hw
    have tz : ∀ z, endsAt (lax (.ax p q a) f) z =
        if z = p then {(f (), false)} else if z = q then {(f (), true)} else 0 := by
      intro z
      simp only [lax, endsAt, axOp]
      split_ifs <;> simp [Graph.support,Graph.point]
    refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw => ?_⟩
    · rw [tz]; split_ifs <;> simp
    · rw [tz, tz]
      split_ifs <;> simp_all
    · rw [tz] at hw
      split_ifs at hw <;> simp_all <;> exact ⟨(), rfl⟩
  | ident p q A =>
    change Leaf A → ι at f
    have hpq : p ≠ q := hw.2
    have tz : ∀ z, endsAt (lax (.ident p q A) f) z =
        if z = p then (idPos A f).support else if z = q then (idNeg A f).support else 0 := by
      intro z
      simp only [lax, endsAt, axOp]
      split_ifs <;> simp
    have cross : Disjoint (idPos A f).support (idNeg A f).support := by
      rw [Multiset.disjoint_left]
      intro u a b
      obtain ⟨v, rfl⟩ := mem_idPos.mp a
      obtain ⟨w, e⟩ := mem_idNeg.mp b
      obtain ⟨k, l⟩ := Prod.mk.inj e
      cases hf k
      simp at l
    refine ⟨fun z => ?_, fun z z' hzz => ?_, fun z w hw => ?_⟩
    · rw [tz]; split_ifs
      · exact nodup_idPos hf
      · exact nodup_idNeg hf
      · exact Multiset.nodup_zero
    · rw [tz, tz]
      split_ifs with a b c d e <;> subst_vars <;>
        first
        | exact absurd rfl hzz
        | exact cross
        | exact cross.symm
        | exact Multiset.zero_disjoint _
        | exact (Multiset.zero_disjoint _).symm
    · rw [tz] at hw
      split_ifs at hw
      · obtain ⟨v, rfl⟩ := mem_idPos.mp hw; exact ⟨v, rfl⟩
      · obtain ⟨v, rfl⟩ := mem_idNeg.mp hw; exact ⟨v, rfl⟩
      · simp at hw
  | un r x t ih =>
    change t.Wire → ι at f
    obtain ⟨wt, hs, hx⟩ := hw
    have D := ih wt hf
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp
      (graph_inputs hs (N := lax t f) (fun z => lax_none wt))
    have hvt := support_rule r hv
    have tz : ∀ z, endsAt (lax (.un r x t) f) z =
        if z = x then (r.digits.map (fun d => endsAt (lax t f) (d :: x))).sum
        else if z ∈ r.digits.map (· :: x) then 0 else endsAt (lax t f) z := by
      intro z
      simp only [lax, endsAt, unOp]
      split_ifs <;> simp_all [endsAt]
    have hdig : ∀ z, z ∉ r.digits.map (· :: x) → z ≠ x →
        Disjoint ((r.digits.map (fun d => endsAt (lax t f) (d :: x))).sum)
          (endsAt (lax t f) z) := by
      intro z hz hzx
      cases r <;> simp only [URule.digits, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Multiset.disjoint_add_left] <;>
        simp only [URule.digits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at hz
      · exact D.disj _ _ (Ne.symm hz)
      · exact D.disj _ _ (Ne.symm hz)
      · exact ⟨D.disj _ _ (Ne.symm hz.1), D.disj _ _ (Ne.symm hz.2)⟩
      · exact ⟨D.disj _ _ (Ne.symm hz.1), D.disj _ _ (Ne.symm hz.2)⟩
    have hnd : ((r.digits.map (fun d => endsAt (lax t f) (d :: x))).sum).Nodup := by
      cases r <;> simp only [URule.digits, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      · exact D.nodup _
      · exact D.nodup _
      · rw [Multiset.nodup_add]; exact ⟨D.nodup _, D.nodup _, D.disj _ _ (by simp)⟩
      · rw [Multiset.nodup_add]; exact ⟨D.nodup _, D.nodup _, D.disj _ _ (by simp)⟩
    have hmem : ∀ w, w ∈ (r.digits.map (fun d => endsAt (lax t f) (d :: x))).sum →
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
    have hL0 : lax t₁ (f ∘ Sum.inl) (0 :: x) ≠ none := fun h => h0 ((lax_none w₁).mp h)
    have hR1 : lax t₂ (f ∘ Sum.inr) (1 :: x) ≠ none := fun h => h1 ((lax_none w₂).mp h)
    obtain ⟨v₀, hv₀⟩ := Option.ne_none_iff_exists'.mp hL0
    obtain ⟨v₁, hv₁⟩ := Option.ne_none_iff_exists'.mp hR1
    have hv : andV (Graph.fork true) x (lax t₁ (f ∘ Sum.inl)) (lax t₂ (f ∘ Sum.inr)) =
        some (Graph.fork true v₀ v₁) := by simp [andV, hv₀, hv₁]
    have hdis : ∀ z, lax t₁ (f ∘ Sum.inl) z = none ∨ lax t₂ (f ∘ Sum.inr) z = none :=
      fun z => (hd z).imp (lax_none w₁).mpr (lax_none w₂).mpr
    refine lax_bin D₁ D₂ ?_ ?_ (fun z => if z = x then 0 :: x else z)
      (fun z => if z = x then 1 :: x else z) (fun z => ?_) (fun z z' hzz hz hz' => ?_)
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (hf hj.symm)
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    · by_cases hzx : z = x
      · subst hzx
        left
        simp only [lax, endsAt, andOp_self, hv, Option.map_some, Option.getD_some, ite_true]
        simp [hv₀,hv₁]
      by_cases hz0 : z = 0 :: x
      · subst hz0; right; simp [lax, endsAt]
      by_cases hz1 : z = 1 :: x
      · subst hz1; right; simp [lax, endsAt]
      left
      simp only [hzx, ite_false]
      have : lax (.and x t₁ t₂) f z =
          (lax t₁ (f ∘ Sum.inl) z).or (lax t₂ (f ∘ Sum.inr) z) := by
        simp only [lax]; exact andOp_of_ne _ _ _ hzx hz0 hz1
      rw [show endsAt (lax (.and x t₁ t₂) f) z = endsAt (fun z =>
        (lax t₁ (f ∘ Sum.inl) z).or (lax t₂ (f ∘ Sum.inr) z)) z from by
          simp only [endsAt, this], endsAt_or_disj (hdis z)]
    · have spec : ∀ w, endsAt (lax (.and x t₁ t₂) f) w ≠ 0 → w ≠ 0 :: x ∧ w ≠ 1 :: x := by
        intro w hw'
        constructor <;> rintro rfl <;> exact hw' (by simp [lax, endsAt])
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
    have hdis : ∀ z, lax t₁ (f ∘ Sum.inl) z = none ∨ lax t₂ (f ∘ Sum.inr) z = none :=
      fun z => (hd z).imp (lax_none w₁).mpr (lax_none w₂).mpr
    refine lax_bin D₁ D₂ ?_ ?_ id id (fun z => .inl ?_) (fun z z' hzz _ _ => ⟨hzz, hzz⟩)
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (hf hj.symm)
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    · exact endsAt_or_disj (hdis z)
  | wk x A t ih =>
    change t.Wire → ι at f
    have e : ∀ z, endsAt (lax (.wk x A t) f) z = endsAt (lax t f) z := by
      intro z
      by_cases hz : z = x
      · subst z
        simp [endsAt,lax,addRoot,(lax_none (f := f) hw.1).mpr hw.2]
      simp [endsAt,lax,addRoot,hz]
    have d := ih hw.1 hf
    exact ⟨fun z => (e z).symm ▸ d.nodup z,fun z w ne => by rw [e,e]; exact d.disj _ _ ne,
      fun z w hw => d.range z w (by rwa [← e])⟩
  | star =>
    constructor
    · intro z; exact Multiset.nodup_zero
    · intro z w _; simp [lax,endsAt]
    · intro z w; simp [lax,endsAt]
  | mark _ _ ih => exact ih hw.1 hf

section Routing
variable {t₁ t₂ : FPT}

lemma lax_mix_left (hw : (FPT.mix t₁ t₂).WF) {f : (FPT.mix t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₁.concl z ≠ none) : lax (.mix t₁ t₂) f z = lax t₁ (f ∘ Sum.inl) z := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hz ((lax_none hw.1).mp h))
  show (lax t₁ (f ∘ Sum.inl) z).or _ = _
  rw [hv]; rfl

lemma lax_mix_right (hw : (FPT.mix t₁ t₂).WF) {f : (FPT.mix t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₂.concl z ≠ none) : lax (.mix t₁ t₂) f z = lax t₂ (f ∘ Sum.inr) z := by
  show (lax t₁ (f ∘ Sum.inl) z).or _ = _
  rw [(lax_none hw.1).mpr ((hw.2.2 z).resolve_right hz)]; rfl

lemma lax_and_left (hw : (FPT.and x t₁ t₂).WF) {f : (FPT.and x t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₁.concl z ≠ none) (h0 : z ≠ 0 :: x) :
    lax (.and x t₁ t₂) f z = lax t₁ (f ∘ Sum.inl) z := by
  obtain ⟨w₁, -, -, h1, hx, -, hd⟩ := hw
  have hzx : z ≠ x := by rintro rfl; exact hz hx
  have hz1 : z ≠ 1 :: x := by rintro rfl; exact ((hd _).resolve_left hz) |> fun h => h1 h
  show andOp x _ _ _ z = _
  rw [andOp_of_ne _ _ _ hzx h0 hz1]
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hz ((lax_none w₁).mp h))
  rw [hv]; rfl

lemma lax_and_right (hw : (FPT.and x t₁ t₂).WF) {f : (FPT.and x t₁ t₂).Wire → ι} {z : Addr}
    (hz : t₂.concl z ≠ none) (h1 : z ≠ 1 :: x) :
    lax (.and x t₁ t₂) f z = lax t₂ (f ∘ Sum.inr) z := by
  obtain ⟨w₁, -, h0, -, -, hx, hd⟩ := hw
  have hzx : z ≠ x := by rintro rfl; exact hz hx
  have hz0 : z ≠ 0 :: x := by rintro rfl; exact ((hd _).resolve_right hz) |> fun h => h0 h
  show andOp x _ _ _ z = _
  rw [andOp_of_ne _ _ _ hzx hz0 h1, (lax_none w₁).mpr ((hd z).resolve_right hz)]; rfl

end Routing

lemma has_end_here (h : t.WF) {w : Token ι} (a : w ∈ endsAt (lax t f) z) : t.concl z ≠ none :=
  fun e => Multiset.notMem_zero w (by rwa [endsAt_of_none ((lax_none h).mpr e)] at a)

/-- No end of a wire can disappear during lax tracing. -/
theorem end_exists (h : t.WF) (f : t.Wire → ι) (i : t.Wire) (b : Bool) :
    ∃ z, (f i,b) ∈ endsAt (lax t f) z := by
  induction t with
  | ax p q a =>
    have ne : q ≠ p := Ne.symm h
    change Unit at i
    cases i; cases b
    · exact ⟨p,by simp [lax,axOp,endsAt,Graph.point,Graph.support]⟩
    · exact ⟨q,by simp [lax,axOp,ne,endsAt,Graph.point,Graph.support]⟩
  | ident p q A =>
    change Leaf A at i
    change Leaf A → ι at f
    have ne : q ≠ p := Ne.symm h.2
    by_cases s : b = leafSign A i
    · refine ⟨p, ?_⟩
      simp only [lax, axOp, endsAt, ite_true, Option.map_some, Option.getD_some]
      exact mem_idPos.mpr ⟨i, by rw [s]⟩
    · refine ⟨q, ?_⟩
      simp only [lax, axOp, endsAt, ne, ite_false, ite_true, Option.map_some, Option.getD_some]
      exact mem_idNeg.mpr ⟨i, by cases b <;> cases e : leafSign A i <;> simp_all⟩
  | wk x A t ih =>
    obtain ⟨z,hz⟩ := ih h.1 f i
    have ne : z ≠ x := by rintro rfl; exact has_end_here h.1 hz h.2
    exact ⟨z,by simpa only [lax,addRoot,endsAt,ite_eq_right ne] using! hz⟩
  | un r x t ih =>
    obtain ⟨z,hz⟩ := ih h.1 f i
    by_cases hi : z ∈ Inputs r x
    · obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp
        (graph_inputs h.2.1 (N := lax t f) (fun z => lax_none h.1))
      refine ⟨x,?_⟩
      have hx : lax (.un r x t) f x = some v := (unOp_self _ _).trans hv
      rw [endsAt_of_some hx,support_rule r hv]
      obtain ⟨d,hd,rfl⟩ := mem_inputs.mp hi
      cases r <;> simp [URule.digits] at hd ⊢ <;> rcases hd with rfl | rfl <;> simp [hz]
    have ne : z ≠ x := by rintro rfl; exact has_end_here h.1 hz h.2.2
    exact ⟨z,by simpa only [lax,endsAt,unOp_of_ne _ _ ne hi] using! hz⟩
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire at i
    cases i with
    | inl i =>
      obtain ⟨z,hz⟩ := ip h.1 (f ∘ Sum.inl) i
      exact ⟨z,by simpa only [endsAt,lax_mix_left h (has_end_here h.1 hz)] using! hz⟩
    | inr i =>
      obtain ⟨z,hz⟩ := iq h.2.1 (f ∘ Sum.inr) i
      exact ⟨z,by simpa only [endsAt,lax_mix_right h (has_end_here h.2.1 hz)] using! hz⟩
  | and x p q ip iq =>
    obtain ⟨hp,hq,h0,h1,_⟩ := id h
    have h₀ : lax p (f ∘ Sum.inl) (0 :: x) ≠ none := fun e => h0 ((lax_none hp).mp e)
    have h₁ : lax q (f ∘ Sum.inr) (1 :: x) ≠ none := fun e => h1 ((lax_none hq).mp e)
    obtain ⟨_,l⟩ := Option.ne_none_iff_exists'.mp h₀
    obtain ⟨_,r⟩ := Option.ne_none_iff_exists'.mp h₁
    have e : endsAt (lax (.and x p q) f) x = endsAt (lax p (f ∘ Sum.inl)) (0 :: x) +
        endsAt (lax q (f ∘ Sum.inr)) (1 :: x) := by simp [endsAt,lax,andV,l,r]
    change p.Wire ⊕ q.Wire at i
    cases i with
    | inl i =>
      obtain ⟨z,hz⟩ := ip hp (f ∘ Sum.inl) i
      by_cases n : z = 0 :: x
      · subst z; exact ⟨x,by rw [e]; exact Multiset.mem_add.mpr (.inl hz)⟩
      exact ⟨z,by simpa only [endsAt,lax_and_left h (has_end_here hp hz) n] using! hz⟩
    | inr i =>
      obtain ⟨z,hz⟩ := iq hq (f ∘ Sum.inr) i
      by_cases n : z = 1 :: x
      · subst z; exact ⟨x,by rw [e]; exact Multiset.mem_add.mpr (.inr hz)⟩
      exact ⟨z,by simpa only [endsAt,lax_and_right h (has_end_here hq hz) n] using! hz⟩
  | star => exact Empty.elim i
  | mark _ _ ih => exact ih h.1 f i

/-! ## Contexts, forced tokens and the old syntax -/

/-- Proof contexts, including weakening and both sides of each binary rule. -/
inductive Context where
  | hole
  | wk (x : Addr) (A : Formula) (C : Context)
  | un (r : URule) (x : Addr) (C : Context)
  | andL (x : Addr) (C : Context) (q : FPT)
  | andR (x : Addr) (p : FPT) (C : Context)
  | mixL (C : Context) (q : FPT)
  | mixR (p : FPT) (C : Context)
  | mark (x : Addr) (C : Context)

def Context.plug : Context → FPT → FPT
  | .hole,t => t
  | .wk x A C,t => .wk x A (C.plug t)
  | .un r x C,t => .un r x (C.plug t)
  | .andL x C q,t => .and x (C.plug t) q
  | .andR x p C,t => .and x p (C.plug t)
  | .mixL C q,t => .mix (C.plug t) q
  | .mixR p C,t => .mix p (C.plug t)
  | .mark x C,t => .mark x (C.plug t)

lemma Context.good {C : Context} (h : FGood (C.plug p)) : FGood p := by
  induction C with
  | hole => exact h
  | wk _ _ _ ih => exact ih h.wk
  | un _ _ _ ih => exact ih h.un
  | andL _ _ _ ih => exact ih h.and.1
  | andR _ _ _ ih => exact ih h.and.2
  | mixL _ _ ih => exact ih h.mix.1
  | mixR _ _ ih => exact ih h.mix.2
  | mark _ _ ih => exact ih h.mark

/-- A signed token is forced exactly when its trace crosses a mark. -/
def forced : (t : FPT) → (t.Wire → ι) → Set (Token ι)
  | .star, _ | .ax .., _ | .ident .., _ => ∅
  | .wk _ _ p, f | .un _ _ p, f => forced p f
  | .and _ p q, f | .mix p q, f => forced p (f ∘ Sum.inl) ∪ forced q (f ∘ Sum.inr)
  | .mark x p, f => forced p f ∪ {u | u ∈ endsAt (lax p f) x}

def F (t : FPT) := forced t id

/-- The old marked syntax is the fragment without compound identity. -/
def ofM : Marked.MPT → FPT
  | .ax x y n => .ax x y n
  | .un r x p => .un r x (ofM p)
  | .and x p q => .and x (ofM p) (ofM q)
  | .mix p q => .mix (ofM p) (ofM q)
  | .wk x A p => .wk x A (ofM p)
  | .star => .star
  | .mark x p => .mark x (ofM p)

/-- Ordinary LK*W derivations. -/
def ofW (w : WPT) : FPT := ofM (Marked.embed w)

def ofMWire : (t : Marked.MPT) → (ofM t).Wire ≃ t.Wire
  | .ax .. => Equiv.refl _
  | .un _ _ p | .wk _ _ p | .mark _ p => ofMWire p
  | .and _ p q | .mix p q => Equiv.sumCongr (ofMWire p) (ofMWire q)
  | .star => Equiv.refl _

lemma ofM_concl_wf {t : Marked.MPT} (h : t.WF) : (ofM t).concl = t.concl ∧ (ofM t).WF := by
  induction t with
  | ax => exact ⟨rfl, h⟩
  | star => exact ⟨rfl, trivial⟩
  | un r x p ih =>
    obtain ⟨c, w⟩ := ih h.1
    refine ⟨?_, w, ?_, ?_⟩
    · simp only [ofM, FPT.concl, Marked.MPT.concl, c, URule.fseq_of_seq h.2.1]
    · rw [c, URule.fseq_of_seq h.2.1]; exact h.2.1
    · rw [c]; exact h.2.2
  | and x p q ip iq =>
    obtain ⟨cp, wp⟩ := ip h.1
    obtain ⟨cq, wq⟩ := iq h.2.1
    refine ⟨by simp only [ofM, FPT.concl, Marked.MPT.concl, cp, cq], ?_⟩
    simp only [ofM, FPT.WF, cp, cq]
    exact ⟨wp, wq, h.2.2⟩
  | mix p q ip iq =>
    obtain ⟨cp, wp⟩ := ip h.1
    obtain ⟨cq, wq⟩ := iq h.2.1
    refine ⟨by simp only [ofM, FPT.concl, Marked.MPT.concl, cp, cq], ?_⟩
    simp only [ofM, FPT.WF, cp, cq]
    exact ⟨wp, wq, h.2.2⟩
  | wk x A p ih =>
    obtain ⟨c, w⟩ := ih h.1
    exact ⟨by simp only [ofM, FPT.concl, Marked.MPT.concl, c], w, by rw [c]; exact h.2⟩
  | mark x p ih =>
    obtain ⟨c, w⟩ := ih h.1
    exact ⟨by simp only [ofM, FPT.concl, Marked.MPT.concl, c], w, by rw [c]; exact h.2⟩

lemma ofM_concl {t : Marked.MPT} (h : t.WF) : (ofM t).concl = t.concl := (ofM_concl_wf h).1
lemma ofM_wf {t : Marked.MPT} (h : t.WF) : (ofM t).WF := (ofM_concl_wf h).2

lemma ofM_good {t : Marked.MPT} (h : Marked.MGood t) : FGood (ofM t) :=
  ⟨ofM_wf h.1, by rw [ofM_concl h.1]; exact h.2⟩

lemma ofM_proves {t : Marked.MPT} (h : Marked.MProves t Γ) : FProves (ofM t) Γ :=
  ⟨ofM_wf h.1, by rw [ofM_concl h.1]; exact h.2.1, h.2.2⟩

/-- The drawing of an old tree is unchanged. -/
lemma ofM_lax (t : Marked.MPT) (j : t.Wire → ι) :
    lax (ofM t) (j ∘ ofMWire t) = Marked.lax t j := by
  induction t with
  | ax => rfl
  | star => rfl
  | un r x u ih => exact congrArg (fun m => unOp r x (r.graph x m) m) (ih j)
  | wk x A u ih => exact congrArg (addRoot x empty) (ih j)
  | mark x u ih => exact ih j
  | and x u v l r =>
    exact congrArg₂ (fun m n => andOp x (andV (fork true) x m n) m n)
      (l (j ∘ Sum.inl)) (r (j ∘ Sum.inr))
  | mix u v l r => exact congrArg₂ mixOp (l (j ∘ Sum.inl)) (r (j ∘ Sum.inr))

lemma ofM_forced (t : Marked.MPT) (j : t.Wire → ι) :
    forced (ofM t) (j ∘ ofMWire t) = Marked.forced t j := by
  induction t with
  | ax => rfl
  | star => rfl
  | un _ _ u ih | wk _ _ u ih => exact ih j
  | and _ u v l r | mix u v l r =>
    exact congrArg₂ (· ∪ ·) (l (j ∘ Sum.inl)) (r (j ∘ Sum.inr))
  | mark x u ih =>
    change u.Wire → ι at j
    change forced (ofM u) (j ∘ ofMWire u) ∪ {w | w ∈ endsAt (lax (ofM u) (j ∘ ofMWire u)) x} = _
    rw [ih j, ofM_lax]
    rfl

lemma fMixes_ofM (t : Marked.MPT) : fMixes (ofM t) = Marked.mMixes t := by
  induction t <;> simp [ofM, fMixes, Marked.mMixes, *]

lemma fMixes_ofW (w : WPT) : fMixes (ofW w) = MixFree.wMixes w := by
  rw [ofW, fMixes_ofM, Marked.mMixes_embed]

lemma ofM_embed_ordinary (w : WPT) : (ofW w).Ordinary := by
  induction w <;> simp_all [ofW, ofM, Marked.embed, FPT.Ordinary]

lemma ofM_plug (C : Marked.Context) (t : Marked.MPT) :
    ∃ D : Context, ofM (C.plug t) = D.plug (ofM t) := by
  induction C with
  | hole => exact ⟨.hole, rfl⟩
  | wk x A C ih => obtain ⟨D, e⟩ := ih; exact ⟨.wk x A D, by simp [Marked.Context.plug, ofM, e,
      Context.plug]⟩
  | un r x C ih => obtain ⟨D, e⟩ := ih; exact ⟨.un r x D, by simp [Marked.Context.plug, ofM, e,
      Context.plug]⟩
  | andL x C q ih => obtain ⟨D, e⟩ := ih; exact ⟨.andL x D (ofM q), by
      simp [Marked.Context.plug, ofM, e, Context.plug]⟩
  | andR x p C ih => obtain ⟨D, e⟩ := ih; exact ⟨.andR x (ofM p) D, by
      simp [Marked.Context.plug, ofM, e, Context.plug]⟩
  | mixL C q ih => obtain ⟨D, e⟩ := ih; exact ⟨.mixL D (ofM q), by
      simp [Marked.Context.plug, ofM, e, Context.plug]⟩
  | mixR p C ih => obtain ⟨D, e⟩ := ih; exact ⟨.mixR (ofM p) D, by
      simp [Marked.Context.plug, ofM, e, Context.plug]⟩
  | mark x C ih => obtain ⟨D, e⟩ := ih; exact ⟨.mark x D, by simp [Marked.Context.plug, ofM, e,
      Context.plug]⟩

end PWS.LKStar.Weak.Full
