import ProofsWithoutSyntax.LKStarUnitZip
import ProofsWithoutSyntax.LKStarUnitAnnals

/-! The ordinary constant 1. Anonymous trees are represented using none at every top and some x at each literal name. -/

namespace PWS.LKStar.Units

variable {Γ : Seq} {ι κ α : Type}

/-- Forget the singleton names, retaining every occurrence and every default. -/
def Tree.forget (f : ι → κ) : (A : Formula) → Tree ι A → Tree (Option κ) A
  | .top, _ => none
  | .bot, x => nomatch x
  | .lit _ _, x => Expansion.map (some ∘ f) x
  | .conj A B, s => Expansion.map (Prod.map (forget f A) (forget f B)) s
  | .disj A _, .left x => OrTree.left (forget f A x)
  | .disj _ B, .right y => OrTree.right (forget f B y)
  | .disj A B, .both x y => OrTree.both (forget f A x) (forget f B y)

def anonymous (f : ι → κ) (m : Net ι Γ) := Forest.map (Tree.forget f) m

/-- Compare in a common alphabet by injective relabellings of variables.
Neither map is inspected on singleton names. -/
def OrdinaryIso (m : Net ι Γ) (n : Net κ Γ) : Prop :=
  ∃ (α : Type) (f : ι ↪ α) (g : κ ↪ α), anonymous f m = anonymous g n

private lemma forget_rename (f : ι → κ) (g : κ → α) (A : Formula) (x : Tree ι A) :
    Tree.forget g A (Tree.rename f A x) = Tree.forget (g ∘ f) A x := by
  induction A with
  | top => rfl
  | bot => cases x
  | lit =>
    simp only [Tree.rename, Tree.forget, Expansion.map, Multiset.map_map]
    rfl
  | conj A B ih ik =>
    simp only [Tree.rename, Tree.forget, Expansion.map, Multiset.map_map,
      Function.comp_def, Prod.map, ih, ik]
    rfl
  | disj A B ih ik =>
    cases x <;> simp only [Tree.rename,Tree.forget,ih,ik] <;> rfl

theorem ordinary_of_netIso {m : Net ι Γ} {n : Net κ Γ} (h : NetIso m n) :
    OrdinaryIso m n := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨κ,e.toEmbedding,Function.Embedding.refl _,?_⟩
  change anonymous (id ∘ e) m = anonymous id (relabel e m)
  suffices ∀ (Δ : Seq) (u : Net ι Δ), anonymous (id ∘ e) u = anonymous id (relabel e u) from this Γ m
  intro Δ m
  induction Δ with
  | nil => rfl
  | cons A Γ ih => exact congrArg₂ Prod.mk (forget_rename e id A m.1).symm (ih m.2)

def hide (p : Deriv Γ) (f : p.Wire → ι) (x : p.Wire) :=
  (p.varOf x).map (fun _ => f x)

lemma annotate_relabel (p : Deriv Γ) (x : p.Wire → κ) (y : κ → ι) :
    relabel y (annotate p x) = annotate p (y ∘ x) := by
  unfold relabel
  induction p with
  | one | ax => rfl
  | ex s p ih =>
    rw [annotate,annotate,Forest.map_exchange]
    exact congrArg _ (ih x)
  | or₀ _ p ih | or₁ _ p ih | or₂ p ih =>
    change p.Wire → κ at x
    simp only [annotate,Forest.map,Tree.rename]
    erw [← ih x]
    rfl
  | ctr c p ih =>
    change p.Wire → κ at x
    simp only [annotate,Forest.map]
    erw [← ih x]
    cases c <;> simp only [Forest.map,contract,Tree.rename,Expansion.plus,Expansion.map,
      Multiset.map_add] <;> rfl
  | mix p q ih ik | and p q ih ik =>
    change p.Wire ⊕ q.Wire → κ at x
    simp only [annotate]
    erw [← ih (x ∘ Sum.inl),← ik (x ∘ Sum.inr)]
    simp only [Forest.map, Forest.map_append,Tree.rename,
      Expansion.one, Expansion.map, Multiset.map_singleton]
    rfl

/-- On annotations the syntactic erasure is just a non-injective relabelling. -/
theorem anonymous_EN (p : Deriv Γ) (f : p.Wire → ι) :
    anonymous f (EN p) = relabel (hide p f) (EN p) := by
  suffices ∀ (κ : Type) (x : p.Wire → κ) (y : κ → ι) (z : p.Wire → Option ι),
      (∀ a, z a = hide p (y ∘ x) a) →
      anonymous y (annotate p x) = annotate p z from by
    unfold EN
    rw [this p.Wire id f (hide p f) (fun _ => rfl)]
    exact (annotate_relabel p id (hide p f)).symm
  clear f
  intro κ x y z hz
  unfold anonymous
  induction p with
  | one => exact congrArg (fun a => (a,())) (hz ()).symm
  | ax =>
    rw [show z = _ from funext hz]
    rfl
  | ex s p ih =>
    rw [annotate,annotate,Forest.map_exchange]
    exact congrArg _ (ih x z hz)
  | or₀ _ p ih | or₁ _ p ih | or₂ p ih =>
    simp only [annotate,Forest.map,Tree.forget]
    erw [← ih x z hz]
    rfl
  | ctr c p ih =>
    change p.Wire → κ at x
    simp only [annotate,Forest.map]
    erw [← ih x z hz]
    cases c <;> simp only [Forest.map,contract,Tree.forget,Expansion.plus,Expansion.map,
      Multiset.map_add] <;> rfl
  | mix p q ih ik | and p q ih ik =>
    change p.Wire ⊕ q.Wire → κ at x
    change p.Wire ⊕ q.Wire → Option ι at z
    have hl := ih (x ∘ Sum.inl) (z ∘ Sum.inl) (fun a => hz (.inl a))
    have hr := ik (x ∘ Sum.inr) (z ∘ Sum.inr) (fun a => hz (.inr a))
    simp only [annotate]
    erw [← hl, ← hr]
    simp only [Forest.map, Forest.map_append, Tree.forget,
      Expansion.one, Expansion.map, Multiset.map_singleton]
    rfl

end PWS.LKStar.Units
