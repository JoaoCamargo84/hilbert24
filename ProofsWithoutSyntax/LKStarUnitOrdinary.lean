import ProofsWithoutSyntax.LKStarUnitForget

/-! Lift a comparison with constant 1 to a bijection of axiom names. -/

namespace PWS.LKStar.Units

variable {Γ : Seq} {ι κ α : Type}

private lemma relabel_graph (z : Net ι Γ) (f : ι → κ) :
    flatten (E (relabel f z)) = (flatten (E z)).rename f := by
  rw [← flatten_rename, E_rename]

private lemma projected (p : Deriv Γ) (z : Net ι Γ) (f : ι → p.Wire)
    (h : relabel f z = EN p) :
    (flatten (E z)).support.map (Prod.map f id) = (flatten (I p)).support := by
  rw [I_eq_E_EN, ← h, relabel_graph]
  simp [Graph.rename, Graph.support, Multiset.map_map, Prod.map]

private abbrev Representatives (z : Net ι Γ) :=
  {w : ι // (w,false) ∈ (flatten (E z)).support}

/-- Both projections are bijective on the false endpoints. This uses distinct
tokens in the projections and existence of exactly one representative per name. -/
private lemma bij (p : Deriv Γ) (z : Net ι Γ) (f : ι → p.Wire)
    (h : relabel f z = EN p) : Function.Bijective (fun w : Representatives z => f w.val) := by
  have eq := projected p z f h
  have nd := flatten_I_nodup p
  rw [← eq] at nd
  constructor
  · intro x y e
    have hin := (Multiset.nodup_map_iff_inj_on (Multiset.Nodup.of_map _ nd)).mp nd
    exact Subtype.ext (congrArg Prod.fst (hin _ x.property _ y.property (Prod.ext e rfl)))
  · intro x
    have hx := (I_support_iff p (x,false)).mpr rfl
    rw [← eq] at hx
    obtain ⟨⟨u,s⟩,hu,he⟩ := Multiset.mem_map.mp hx
    have hs : s = false := congrArg Prod.snd he
    subst s
    exact ⟨⟨u,hu⟩,congrArg Prod.fst he⟩

private lemma graph_congr (G : Graph ι) (hc : G.Closed) (l r : ι → κ)
    (h : ∀ t ∈ G.support, l t.1 = r t.1) : G.rename l = G.rename r := by
  have eq (x : Token ι) (hx : x ∈ G.support) : Prod.map l id x = Prod.map r id x :=
    Prod.ext (h x hx) rfl
  refine congrArg₂ Graph.mk (Multiset.map_congr rfl ?_) (Multiset.map_congr rfl ?_)
  · rintro ⟨u,s⟩ hu
    exact Prod.ext (eq u (Graph.mem_support.mpr ⟨s,hu⟩)) rfl
  · rintro ⟨u,v⟩ he
    exact Prod.ext (eq u (hc he).1) (eq v (hc he).2)

private lemma comp_graph (G : Graph ι) (f : ι → κ) (g : κ → α) :
    (G.rename f).rename g = G.rename (g ∘ f) := by
  simp only [Graph.rename,Multiset.map_map]
  rfl

private lemma hide_unique (q : Deriv Γ) (g : q.Wire ↪ α) (x y : q.Wire)
    (s : hasEnd (q.varOf x) true) (h : hide q g x = hide q g y) : x = y := by
  unfold hide at h
  cases hx : q.varOf x <;> cases hy : q.varOf y <;>
    simp [hasEnd,hx,hy] at s h
  exact h

theorem netIso_of_ordinary (p q : Deriv Γ) (h : OrdinaryIso (EN p) (EN q)) :
    NetIso (EN p) (EN q) := by
  obtain ⟨α,f,g,h⟩ := h
  rw [anonymous_EN,anonymous_EN] at h
  obtain ⟨z,hp,hq⟩ := zipNet _ _ _ _ h
  let L := Equiv.ofBijective _ (bij p z fstName hp)
  let R := Equiv.ofBijective _ (bij q z sndName hq)
  let e := L.symm.trans R
  have matchAll (u : Token (Pull (hide p f) (hide q g))) (hu : u ∈ (flatten (E z)).support) :
      e (fstName u.1) = sndName u.1 := by
    rcases u with ⟨w,s⟩
    change R (L.symm (fstName w)) = sndName w
    cases s with
    | false => exact congrArg R (L.symm_apply_apply (⟨w,hu⟩ : Representatives z))
    | true =>
      have hy := Multiset.mem_map_of_mem (Prod.map (sndName (f := hide p f) (g := hide q g)) id) hu
      rw [projected q z sndName hq] at hy
      let t := L.symm (fstName w)
      have ht : fstName t.val = fstName w := L.apply_symm_apply _
      have ht' : hide p f (fstName t.val) = hide q g (sndName t.val) := t.val.property
      rw [ht] at ht'
      exact (hide_unique q g (sndName w) (sndName t.val)
        ((I_support_iff q _).mp hy) (w.property.symm.trans ht')).symm
  have eq : (flatten (I p)).rename e = flatten (I q) := by
    rw [I_eq_E_EN,I_eq_E_EN,← hp,← hq,relabel_graph,relabel_graph,comp_graph]
    exact graph_congr _ (flatten_closed z) _ _ matchAll
  apply netIso_of_cpIso
  refine ⟨e,?_⟩
  rw [← flatten_rename,I_eq_E_EN,E_rename,I_eq_E_EN] at eq
  rw [I_eq_E_EN,E_rename,I_eq_E_EN]
  exact (flatten_inj (by rw [flatten_support]; exact EN_nodup q) eq.symm).symm

theorem netIso_iff_ordinary (p q : Deriv Γ) :
    NetIso (EN p) (EN q) ↔ OrdinaryIso (EN p) (EN q) :=
  ⟨ordinary_of_netIso,netIso_of_ordinary p q⟩

theorem annalsIso_iff_ordinary (p q : Deriv Γ) :
    (toCombinatorialProof p).toData.Iso (toCombinatorialProof q).toData ↔
      OrdinaryIso (EN p) (EN q) :=
  (annalsIso_iff_netIso p q).trans (netIso_iff_ordinary p q)

end PWS.LKStar.Units
