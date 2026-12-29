import ProofsWithoutSyntax.LKStarNClique
noncomputable section
open scoped Classical
namespace PWS.LKStar.Weak.Full
open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type} {t p q : FPT} {Γ : ASeq} {x y z : Addr} {A B F : Formula} {r : URule}

/-!
## Literal wire names in contexts and in subderivations

A subderivation always receives the restriction of the ambient wire
labelling. In the identity labelling this is its actual inclusion into
the tree's wires. We keep this condition in every origin witness.
-/

theorem Context.holeLab_injective (C : Context) {f : (C.plug p).Wire → ι}
    (i : Function.Injective f) : Function.Injective (C.holeLab f) := by
  induction C with
  | hole => exact i
  | wk _ _ _ ih | un _ _ _ ih | mark _ _ ih => exact ih i
  | andL _ _ _ ih | mixL _ _ ih => exact ih (i.comp Sum.inl_injective)
  | andR _ _ _ ih | mixR _ _ ih => exact ih (i.comp Sum.inr_injective)

/-- B5 with the identity labelling on both trees. -/
theorem ilax_plug (C : Context) (p : FPT) :
    Ilax (C.plug p) = C.act (C.sideLab (p := p) _root_.id)
      (fun z => (Ilax p z).map (Graph.rename (C.holeLab (p := p) _root_.id))) := by
  rw [Ilax,lax_plug]
  exact congrArg (C.act _) (funext fun z => lax_comp p _root_.id _ z)

/-- Arbitrary bijective relabellings act on positions through a context.
The proof even allows a noninjective postcomposition. -/
theorem plug_rename (C : Context) (p : FPT) (f : (C.plug p).Wire → ι)
    (j : ι → κ) (z : Addr) :
    C.act (C.sideLab (j ∘ f)) (lax p (C.holeLab (j ∘ f))) z =
      (C.act (C.sideLab f) (lax p (C.holeLab f)) z).map (Graph.rename j) := by
  rw [← lax_plug,← lax_plug,lax_comp]

/-- The displayed equality is part of the witness, including the
restriction along the particular path to the subproof. -/
def Nested (t : FPT) (f : t.Wire → ι) (p : FPT) (j : p.Wire → ι) : Prop :=
  ∃ (C : Context) (e : t = C.plug p),
    C.holeLab (p := p) (e ▸ f : (C.plug p).Wire → ι) = j

namespace Nested
variable {f : t.Wire → ι} {j : p.Wire → ι} {k : q.Wire → ι}

lemma refl : Nested t f t f := ⟨.hole,rfl,rfl⟩

lemma injective (n : Nested t f p j) (i : Function.Injective f) : Function.Injective j := by
  obtain ⟨C,e,rfl⟩ := n
  subst t
  exact C.holeLab_injective i

lemma good (n : Nested t f p j) (a : FGood t) : FGood p := by
  obtain ⟨C,e,_⟩ := n
  subst t
  exact Context.good a

lemma lift_wk {g : (FPT.wk x A p).Wire → ι} (h : Nested p g q k) :
    Nested (.wk x A p) g q k := by
  obtain ⟨D,e,rfl⟩ := h
  subst p
  exact ⟨.wk x A D,rfl,rfl⟩

lemma lift_un {g : (FPT.un r x p).Wire → ι} (h : Nested p g q k) :
    Nested (.un r x p) g q k := by
  obtain ⟨D,e,rfl⟩ := h
  subst p
  exact ⟨.un r x D,rfl,rfl⟩

lemma lift_mark {g : (FPT.mark x p).Wire → ι} (h : Nested p g q k) :
    Nested (.mark x p) g q k := by
  obtain ⟨D,e,rfl⟩ := h
  subst p
  exact ⟨.mark x D,rfl,rfl⟩

lemma lift_mixL {g : (FPT.mix p t).Wire → ι} (h : Nested p (g ∘ Sum.inl) q k) :
    Nested (.mix p t) g q k := by
  obtain ⟨D,e,rfl⟩ := h
  subst p
  exact ⟨.mixL D t,rfl,rfl⟩

lemma lift_mixR {g : (FPT.mix t p).Wire → ι} (h : Nested p (g ∘ Sum.inr) q k) :
    Nested (.mix t p) g q k := by
  obtain ⟨D,e,rfl⟩ := h
  subst p
  exact ⟨.mixR t D,rfl,rfl⟩

lemma lift_andL {g : (FPT.and x p t).Wire → ι} (h : Nested p (g ∘ Sum.inl) q k) :
    Nested (.and x p t) g q k := by
  obtain ⟨D,e,rfl⟩ := h
  subst p
  exact ⟨.andL x D t,rfl,rfl⟩

lemma lift_andR {g : (FPT.and x t p).Wire → ι} (h : Nested p (g ∘ Sum.inr) q k) :
    Nested (.and x t p) g q k := by
  obtain ⟨D,e,rfl⟩ := h
  subst p
  exact ⟨.andR x t D,rfl,rfl⟩

lemma extend (C : Context) (f : (C.plug p).Wire → ι)
    (h : Nested p (C.holeLab f) q k) : Nested (C.plug p) f q k := by
  induction C with
  | hole => exact h
  | wk x A C ih => exact lift_wk (g := f) (ih f h)
  | un r x C ih => exact lift_un (g := f) (ih f h)
  | mark x C ih => exact lift_mark (g := f) (ih f h)
  | mixL C t ih => exact lift_mixL (g := f) (ih (f ∘ Sum.inl) h)
  | mixR t C ih => exact lift_mixR (g := f) (ih (f ∘ Sum.inr) h)
  | andL x C t ih => exact lift_andL (g := f) (ih (f ∘ Sum.inl) h)
  | andR x t C ih => exact lift_andR (g := f) (ih (f ∘ Sum.inr) h)

lemma trans (m : Nested t f p j) (n : Nested p j q k) : Nested t f q k := by
  obtain ⟨C,e,rfl⟩ := m
  subst t
  exact extend C f n
end Nested

/-! ## The trace of logical introductions on a token

An entry remembers the actual proof and its labelling. The head is the
last connective introduced on the trace. Contraction never adds an entry.
The branch of a binary inference is determined by the wire, including
when two subproofs have identical unlabelled syntax. -/

structure Intro (ι : Type) where
  tree : FPT
  lab : tree.Wire → ι
  root : Addr

abbrev Trail (ι : Type) := Token ι → List (Intro ι)

def Intro.push (e : Intro ι) (d : Trail ι) : Trail ι := fun u =>
  if u ∈ endsAt (lax e.tree e.lab) e.root then e :: d u else d u

def branches {α β : Type} (f : α ⊕ β → ι) (l r : Trail ι) : Trail ι :=
  fun u => if u.1 ∈ Set.range (f ∘ Sum.inl) then l u else r u

def trail : (t : FPT) → (t.Wire → ι) → Trail ι
  | .ax .., _ | .ident .., _ | .star, _ => fun _ => []
  | .wk _ _ t, f | .mark _ t, f => trail t f
  | .mix p q, f => branches f (trail p (f ∘ Sum.inl)) (trail q (f ∘ Sum.inr))
  | .un r x t, f =>
    if r = .ctr then trail t f else (Intro.mk (.un r x t) f x).push (trail t f)
  | .and x p q, f =>
    (Intro.mk (.and x p q) f x).push
      (branches f (trail p (f ∘ Sum.inl)) (trail q (f ∘ Sum.inr)))

def parentFm (b : Bool) (A B : Formula) := cond b (conj A B) (disj A B)

def Intro.kind (e : Intro ι) (b : Bool) : Prop :=
  if b then ∃ p q, e.tree = .and e.root p q
  else ∃ r p, r ≠ URule.ctr ∧ e.tree = .un r e.root p

/-- A tag is an actual logical rule occurrence. Its formula, root,
drawing and the wire inclusion into the whole proof are fixed. -/
structure Introduces (t : FPT) (f : t.Wire → ι) (e : Intro ι)
    (b : Bool) (A : Formula) (g : Graph ι) : Prop where
  inside : Nested t f e.tree e.lab
  rule : e.kind b
  formula : e.tree.concl e.root = some A
  drawing : lax e.tree e.lab e.root = some g

/-- Formation of the drawing with the list of introductions attached to
each token. No occurrence is guessed by searching for a matching formula. -/
inductive Traced (t : FPT) (f : t.Wire → ι) : Trail ι → Formula → Graph ι → Prop
  | empty {d A} : Traced t f d A .empty
  | point {d : Trail ι} {a : ℕ} {i : ι} {b : Bool} (h : d (i,b) = []) :
      Traced t f d (.lit a b) (.point i b)
  | merge {d A g h} (l : Traced t f d A g) (r : Traced t f d A h)
      (cl : g.Closed) (cr : h.Closed) (s : ∀ u, u ∈ g.support → u ∉ h.support) :
      Traced t f d A (g.merge h)
  | fork {d : Trail ι} {b A B g h dl dr e}
      (l : Traced t f dl A g) (r : Traced t f dr B h)
      (cl : g.Closed) (cr : h.Closed) (s : ∀ u, u ∈ g.support → u ∉ h.support)
      (introAt : Introduces t f e b (parentFm b A B) (Graph.fork b g h))
      (left : ∀ u ∈ g.support, d u = e :: dl u)
      (right : ∀ u ∈ h.support, d u = e :: dr u) :
      Traced t f d (parentFm b A B) (Graph.fork b g h)

variable {f : t.Wire → ι} {d d' : Trail ι} {g h : Graph ι}

lemma Traced.congr (a : Traced t f d A g) (same : ∀ u ∈ g.support, d' u = d u) :
    Traced t f d' A g := by
  induction a with
  | empty => exact .empty
  | point m => exact .point ((same _ (by simp [support,Graph.point])).trans m)
  | merge l r cl cr s il ir =>
    rw [support_merge] at same
    exact .merge (il fun u a => same u (Multiset.mem_add.mpr (.inl a)))
      (ir fun u a => same u (Multiset.mem_add.mpr (.inr a))) cl cr s
  | fork l r cl cr s k u v =>
    rw [support_fork] at same
    exact .fork l r cl cr s k
      (fun w a => (same w (Multiset.mem_add.mpr (.inl a))).trans (u w a))
      (fun w a => (same w (Multiset.mem_add.mpr (.inr a))).trans (v w a))

end PWS.LKStar.Weak.Full
