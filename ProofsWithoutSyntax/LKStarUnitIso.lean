import ProofsWithoutSyntax.LKStarUnitTarget

/-! G7a. Recover the axiom bijection from arbitrary isomorphisms over the proposition. -/

namespace PWS.LKStar.Units

open Graph
variable {Γ : Seq} {ι : Type}

def first (name : ι → Option ℕ) (x : ι) : Ends name := ⟨(x,false), rfl⟩

theorem I_edge_asymm (p : Deriv Γ) {u v : Vertex p}
    (e : (u.val, v.val) ∈ (flatten (I p)).edges) : (v.val, u.val) ∉ (flatten (I p)).edges :=
  fun e' => (edge_leaves p e).1.asymm (edge_leaves p e').1

/-- The simple graph forgets both the orientation and the multiplicities. -/
def proofGraph (p : Deriv Γ) : SimpleGraph (Vertex p) where
  Adj u v := (flatten (I p)).Linked u.val v.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => I_edge_asymm p e e) (fun e => I_edge_asymm p e e)⟩

def wireColour (name : ι → Option ℕ) : Setoid (Ends name) where
  r u v := u.val.1 = v.val.1
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

noncomputable def toData (p : Deriv Γ) : CPData (seqGraph Γ).G (seqGraph Γ).label where
  W := Vertex p
  C := proofGraph p
  colouring := wireColour p.varOf
  h := leaf p

/-- Recover the orientation from the two images in the proposition. -/
theorem I_edge_iff (p : Deriv Γ) (u v : Vertex p) :
    (u.val, v.val) ∈ (flatten (I p)).edges ↔ (proofGraph p).Adj u v ∧
      Before (seqPath Γ (leaf p u)) (seqPath Γ (leaf p v)) := by
  refine ⟨fun h => ⟨Or.inl h, (edge_leaves p h).1⟩, ?_⟩
  rintro ⟨h | h, lt⟩
  · exact h
  · exact (lt.asymm (edge_leaves p h).1).elim

/-! ## From arbitrary vertex bijections to wire renamings -/

private def isNeg : Atom ℕ → Bool
  | .neg _ => true
  | _ => false

lemma leaf_sign (p : Deriv Γ) (u : Vertex p) :
    isNeg ((seqGraph Γ).label (leaf p u)) = u.val.2 := by
  rw [leaf_label]
  rcases u with ⟨⟨x,s⟩, h⟩
  change hasEnd (p.varOf x) s = true at h
  change isNeg (unitLabel p.varOf (x,s)) = s
  cases hv : p.varOf x <;> cases s <;> simp [unitLabel, hv, isNeg, hasEnd] at h ⊢

/-- Representatives exist even if there are no literal wires. The equation over
the proposition fixes the sign. Colours identify the other end when it exists. -/
theorem wire_of_iso (p q : Deriv Γ) (φ : Vertex p ≃ Vertex q)
    (col : ∀ u v, u.val.1 = v.val.1 ↔ (φ u).val.1 = (φ v).val.1)
    (over : ∀ u, leaf q (φ u) = leaf p u) :
    ∃ e : p.Wire ≃ q.Wire, ∀ u, (φ u).val = Prod.map e id u.val := by
  let f (x : p.Wire) := (φ (first p.varOf x)).val.1
  have repr (u : Vertex p) : (φ u).val = (f u.val.1, u.val.2) := by
    refine Prod.ext ((col u (first p.varOf u.val.1)).mp rfl) ?_
    exact (leaf_sign q (φ u)).symm.trans
      ((congrArg (isNeg ∘ (seqGraph Γ).label) (over u)).trans (leaf_sign p u))
  have inj : Function.Injective f := fun x y e =>
    (col (first p.varOf x) (first p.varOf y)).mpr e
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨u, h⟩ := φ.surjective (first q.varOf y)
    exact ⟨u.val.1, (congrArg Prod.fst (repr u).symm).trans
      (congrArg (fun t => t.val.1) h)⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, repr⟩

lemma map_mem {α β : Type} {f : α → β} (hf : Function.Injective f)
    (s : Multiset α) (a : α) : f a ∈ s.map f ↔ a ∈ s := by
  rw [Multiset.mem_map]
  exact ⟨fun ⟨_, h, e⟩ => hf e ▸ h, fun h => ⟨a, h, rfl⟩⟩

private lemma map_ext {α β : Type} (e : α ≃ β) {s : Multiset α} {t : Multiset β}
    (ns : s.Nodup) (nt : t.Nodup) (f : ∀ a ∈ s, e a ∈ t)
    (g : ∀ b ∈ t, e.symm b ∈ s) : s.map e = t := by
  apply (Multiset.Nodup.ext (ns.map e.injective) nt).mpr
  intro y
  rw [Multiset.mem_map]
  exact ⟨fun ⟨_,h,eq⟩ => eq ▸ f _ h, fun h => ⟨_,g y h,e.apply_symm_apply y⟩⟩

private lemma preserves (p q : Deriv Γ) (φ : Vertex p ≃ Vertex q)
    (adj : ∀ u v, (proofGraph p).Adj u v ↔ (proofGraph q).Adj (φ u) (φ v))
    (over : ∀ u, leaf q (φ u) = leaf p u)
    (e : p.Wire ≃ q.Wire) (he : ∀ u, (φ u).val = Prod.map e id u.val) :
    (∀ a ∈ (flatten (I p)).vertices,
      Prod.map (Prod.map e id) id a ∈ (flatten (I q)).vertices) ∧
    (∀ a ∈ (flatten (I p)).edges,
      Prod.map (Prod.map e id) (Prod.map e id) a ∈ (flatten (I q)).edges) := by
  constructor
  · rintro ⟨u,s⟩ h
    let x : Vertex p := ⟨u, (I_support_iff p u).mp (mem_support.mpr ⟨s,h⟩)⟩
    change (Prod.map e id x.val,s) ∈ _
    rw [← he, record_iff, over]
    exact (record_iff p x s).mp h
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := (I_realises p).closed h
    let x : Vertex p := ⟨u, (I_support_iff p u).mp hu⟩
    let y : Vertex p := ⟨v, (I_support_iff p v).mp hv⟩
    change (Prod.map e id x.val, Prod.map e id y.val) ∈ _
    rw [← he, ← he, I_edge_iff, over, over, ← adj]
    exact (I_edge_iff p x y).mp h

theorem cpDataIso_iff_cpIso (p q : Deriv Γ) :
    (toData p).Iso (toData q) ↔ CPIso (I p) (I q) := by
  constructor
  · rintro ⟨φ, adj, col, over⟩
    change Vertex p ≃ Vertex q at φ
    change ∀ u v, (proofGraph p).Adj u v ↔ (proofGraph q).Adj (φ u) (φ v) at adj
    change ∀ u, leaf q (φ u) = leaf p u at over
    obtain ⟨e, he⟩ := wire_of_iso p q φ col over
    obtain ⟨fv,fe⟩ := preserves p q φ adj over e he
    obtain ⟨gv,ge⟩ := preserves q p φ.symm
      (fun u v => by simpa using (adj (φ.symm u) (φ.symm v)).symm)
      (fun u => by simpa using (over (φ.symm u)).symm) e.symm (by
        intro u
        obtain ⟨x,rfl⟩ := φ.surjective u
        simp [he, Prod.map])
    let ψ := Equiv.prodCongr e (Equiv.refl Bool)
    have h : (flatten (I p)).rename e = flatten (I q) := by
      refine congrArg₂ Graph.mk ?_ ?_
      · exact map_ext (Equiv.prodCongr ψ (Equiv.refl Path))
          (Multiset.Nodup.of_map Prod.fst (flatten_I_nodup p))
          (Multiset.Nodup.of_map Prod.fst (flatten_I_nodup q)) fv gv
      · exact map_ext (Equiv.prodCongr ψ ψ) (I_edges_nodup p) (I_edges_nodup q) fe ge
    rw [← flatten_rename, I_eq_E_EN p, E_rename, I_eq_E_EN q] at h
    refine ⟨e, ?_⟩
    rw [I_eq_E_EN p, E_rename, I_eq_E_EN q]
    exact (flatten_inj (by rw [flatten_support]; exact EN_nodup q) h.symm).symm
  · rintro ⟨e, he⟩
    have h := congrArg flatten he
    rw [flatten_rename] at h
    let ψ := Equiv.prodCongr e (Equiv.refl Bool)
    have active (u : Token p.Wire) :
        hasEnd (p.varOf u.1) u.2 = true ↔ hasEnd (q.varOf (ψ u).1) (ψ u).2 = true := by
      rw [← I_support_iff, ← I_support_iff, ← h]
      simp only [support, rename, Multiset.map_map]
      exact (map_mem ψ.injective ((flatten (I p)).vertices.map Prod.fst) u).symm.trans
        (by rw [Multiset.map_map]; rfl)
    let φ : Vertex p ≃ Vertex q := ψ.subtypeEquiv active
    have edge (u v : Vertex p) :
        (u.val,v.val) ∈ (flatten (I p)).edges ↔
          ((φ u).val,(φ v).val) ∈ (flatten (I q)).edges := by
      rw [← h]
      exact (map_mem (ψ.injective.prodMap ψ.injective) _ (u.val,v.val)).symm
    refine ⟨φ, fun u v => or_congr (edge u v) (edge v u),
      fun _ _ => e.injective.eq_iff.symm, ?_⟩
    intro u
    apply seqPath_injective Γ
    symm
    apply (record_iff q (φ u) _).mp
    rw [← h]
    exact (map_mem (ψ.injective.prodMap (Function.injective_id (α := Path)))
      _ (u.val, seqPath Γ (leaf p u))).mpr (leaf_record p u)

theorem cpDataIso_iff_netIso (p q : Deriv Γ) :
    (toData p).Iso (toData q) ↔ NetIso (EN p) (EN q) :=
  (cpDataIso_iff_cpIso p q).trans (cpIso_iff_netIso p q)

end PWS.LKStar.Units
