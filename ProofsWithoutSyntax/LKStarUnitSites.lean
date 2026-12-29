import ProofsWithoutSyntax.LKStarUnitEmbed

/-! The Annals vertex bijection over the original proposition, with every site fixed. -/

namespace PWS.LKStar.Units.UnitFree

variable {Γ : LKStar.Seq}

abbrev Located := Σ X : LGraph ℕ, X.V → Path

private def combine (b : Bool) (x y : Located) : Located :=
  let p : x.1.V ⊕ y.1.V → Path := fun v => match v with
    | .inl a => false :: x.2 a
    | .inr a => true :: y.2 a
  if b then ⟨x.1.join y.1, p⟩ else ⟨x.1.union y.1, p⟩

private theorem formula_sites (a : LKStar.Formula) :
    (⟨(toFm (formula a)).toGraph, fmPath (formula a)⟩ : Located) =
      ⟨(LKStar.toFm a).toGraph, LKStar.fmPath a⟩ := by
  induction a with
  | lit n s => cases s <;> rfl
  | conj _ _ ih ik =>
    refine Eq.trans ?_ ((congrArg₂ (combine true) ih ik).trans ?_)
    all_goals
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext v
      cases v <;> rfl
  | disj _ _ ih ik =>
    refine Eq.trans ?_ ((congrArg₂ (combine false) ih ik).trans ?_)
    all_goals
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext v
      cases v <;> rfl

/-- Equality includes the complete root and path assignment, even at defaulted leaves. -/
theorem sites (Γ : LKStar.Seq) :
    (⟨seqGraph (seq Γ),seqPath (seq Γ)⟩ : Located) =
      ⟨LKStar.seqGraph Γ,LKStar.seqPath Γ⟩ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    refine Eq.trans ?_ ((congrArg₂ (combine false) (formula_sites a) ih).trans ?_)
    all_goals
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext v
      cases v <;> rfl

def over {X Y : LGraph ℕ} (h : X = Y) (d : CPData X.G X.label) : CPData Y.G Y.label :=
  h ▸ d

private lemma iso_sites {X Y : Located} (h : X = Y) (inj : Function.Injective Y.2)
    (s : CPData X.1.G X.1.label) (t : CPData Y.1.G Y.1.label) (e : s.W ≃ t.W)
    (adj : ∀ u v, s.C.Adj u v ↔ t.C.Adj (e u) (e v))
    (col : ∀ u v, s.colouring.r u v ↔ t.colouring.r (e u) (e v))
    (leaf : ∀ u, X.2 (s.h u) = Y.2 (t.h (e u))) :
    (over (congrArg Sigma.fst h) s).Iso t := by
  cases h
  exact ⟨e,adj,col,fun u => inj (leaf u).symm⟩

private noncomputable def ends (p : LKStar.Deriv Γ) : Vertex (embed p) ≃ Token p.Wire :=
  let e := Equiv.prodCongr (wires p) (Equiv.refl Bool)
  Equiv.ofBijective (fun u => e u.val) (by
    constructor
    · exact fun _ _ h => Subtype.ext (e.injective h)
    · intro v
      obtain ⟨x,rfl⟩ := e.surjective v
      have hr := LKStar.leaf_record p (e x)
      rw [← records_embed] at hr
      have hs := (map_mem (e.injective.prodMap (Function.injective_id (α := Path)))
        (flatten (I (embed p))).vertices (x,LKStar.seqPath Γ (LKStar.leaf p (e x)))).mp hr
      exact ⟨⟨x,(I_support_iff (embed p) x).mp (Graph.mem_support.mpr ⟨_,hs⟩)⟩,rfl⟩)

/-- The new proof over the original target has the old graph, colouring and leaf map
up to the canonical bijection of endpoints. -/
theorem annals_embed (p : LKStar.Deriv Γ) :
    (over (target Γ) (toCombinatorialProof (embed p)).toData).Iso
      (LKStar.toCombinatorialProof p).toData := by
  let e := Equiv.prodCongr (wires p) (Equiv.refl Bool)
  have edge (x y : Vertex (embed p)) :
      (x.val,y.val) ∈ (flatten (I (embed p))).edges ↔
      (ends p x,ends p y) ∈ (LKStar.flatten (LKStar.I p)).edges := by
    rw [← records_embed]
    exact (map_mem (e.injective.prodMap e.injective) _ (x.val,y.val)).symm
  refine iso_sites (sites Γ) (LKStar.seqPath_injective Γ)
    (toData (embed p)) (LKStar.toData p) (ends p)
    (fun x y => or_congr (edge x y) (edge y x)) (fun _ _ => (wires p).injective.eq_iff.symm) ?_
  intro x
  apply (LKStar.record_iff p (ends p x) _).mp
  rw [← records_embed]
  exact (map_mem (e.injective.prodMap (Function.injective_id (α := Path)))
    _ (x.val,seqPath (seq Γ) (leaf (embed p) x))).mpr (leaf_record (embed p) x)

end PWS.LKStar.Units.UnitFree
