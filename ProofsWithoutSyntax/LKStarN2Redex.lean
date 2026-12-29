import ProofsWithoutSyntax.LKStarN2Lax

/-! # G5n2, milestone 3: cases H and R of Lemma N2

`G5_OBSTRUCTION.md` §4, cases H and R, for the frames of a bounded replacement read in
either direction.

* **Transport.** `cc_readdress`, `cc_transport`: transport preserves and reflects
  `CarriesClique`, including witnesses strictly inside the transported derivation. In a
  backward step every right copy is traced back to its source by this reflection, even
  when an index is repeated.
* **Source frames.** `frame_witness`: a witness in `L(θ)` lies in a filled hole, or
  propagates to a full clique at a conclusion path of length at most `L.rules`.
* **Transfer.** `transfer`: a full clique on live wires crosses an isomorphism of
  combinatorial proofs (`Iso`, read in either direction). `rootClq_transfer` applies it to
  a positive root, using fact (B) and Lemma Λ.
* **Case R.** `caseR`: fact (C), Lemma Λ, the transfer and Lemma O.
* **Both directions.** `redex_fwd` (source `L`, case H uses the width bound) and
  `redex_bwd` (source `R`, every copy goes back to the in-place hole of `L`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι : Type} {t p q : FPT} {x z : Addr} {A B F : Formula} {r : URule} {c : Path} {s : ℕ}

/-! ## Readdressing and transport -/

lemma occurs_plug (D : Context) {p : FPT} {z : Addr} (h : p.Occurs z) : (D.plug p).Occurs z := by
  induction D with
  | hole => exact h
  | wk _ _ _ ih | un _ _ _ ih => exact .inr ih
  | mark _ _ ih => exact ih
  | andL _ _ _ ih => exact .inr (.inl ih)
  | andR _ _ _ ih => exact .inr (.inr ih)
  | mixL _ _ ih => exact .inl ih
  | mixR _ _ ih => exact .inr ih

lemma readdress_plug (σ : Addr → Addr) (D : Context) (p : FPT) :
    ∃ D' : Context, (D.plug p).readdress σ = D'.plug (p.readdress σ) := by
  induction D with
  | hole => exact ⟨.hole, rfl⟩
  | wk x A D ih =>
    obtain ⟨D', e⟩ := ih
    exact ⟨.wk (σ x) A D', by simp only [Context.plug, FPT.readdress, e]⟩
  | un r x D ih =>
    obtain ⟨D', e⟩ := ih
    exact ⟨.un r (σ x) D', by simp only [Context.plug, FPT.readdress, e]⟩
  | mark x D ih =>
    obtain ⟨D', e⟩ := ih
    exact ⟨.mark (σ x) D', by simp only [Context.plug, FPT.readdress, e]⟩
  | andL x D q ih =>
    obtain ⟨D', e⟩ := ih
    exact ⟨.andL (σ x) D' (q.readdress σ), by simp only [Context.plug, FPT.readdress, e]⟩
  | andR x q D ih =>
    obtain ⟨D', e⟩ := ih
    exact ⟨.andR (σ x) (q.readdress σ) D', by simp only [Context.plug, FPT.readdress, e]⟩
  | mixL D q ih =>
    obtain ⟨D', e⟩ := ih
    exact ⟨.mixL D' (q.readdress σ), by simp only [Context.plug, FPT.readdress, e]⟩
  | mixR q D ih =>
    obtain ⟨D', e⟩ := ih
    exact ⟨.mixR (q.readdress σ) D', by simp only [Context.plug, FPT.readdress, e]⟩

/-- Every subderivation of a readdressed tree is the readdressing of a subderivation. -/
lemma readdress_plug_inv (σ : Addr → Addr) (D' : Context) {t u : FPT}
    (e : t.readdress σ = D'.plug u) : ∃ (D : Context) (p : FPT), t = D.plug p ∧ u = p.readdress σ := by
  induction D' generalizing t with
  | hole => exact ⟨.hole, t, rfl, e.symm⟩
  | wk x A D' ih =>
    cases t with
    | wk x₀ A₀ t₀ =>
      obtain ⟨-, -, e⟩ := FPT.wk.inj e
      obtain ⟨D, p, rfl, rfl⟩ := ih e
      exact ⟨.wk x₀ A₀ D, p, rfl, rfl⟩
    | _ => cases e
  | un r x D' ih =>
    cases t with
    | un r₀ x₀ t₀ =>
      obtain ⟨-, -, e⟩ := FPT.un.inj e
      obtain ⟨D, p, rfl, rfl⟩ := ih e
      exact ⟨.un r₀ x₀ D, p, rfl, rfl⟩
    | _ => cases e
  | mark x D' ih =>
    cases t with
    | mark x₀ t₀ =>
      obtain ⟨-, e⟩ := FPT.mark.inj e
      obtain ⟨D, p, rfl, rfl⟩ := ih e
      exact ⟨.mark x₀ D, p, rfl, rfl⟩
    | _ => cases e
  | andL x D' q ih =>
    cases t with
    | and x₀ t₀ t₁ =>
      obtain ⟨-, e, -⟩ := FPT.and.inj e
      obtain ⟨D, p, rfl, rfl⟩ := ih e
      exact ⟨.andL x₀ D t₁, p, rfl, rfl⟩
    | _ => cases e
  | andR x q D' ih =>
    cases t with
    | and x₀ t₀ t₁ =>
      obtain ⟨-, -, e⟩ := FPT.and.inj e
      obtain ⟨D, p, rfl, rfl⟩ := ih e
      exact ⟨.andR x₀ t₀ D, p, rfl, rfl⟩
    | _ => cases e
  | mixL D' q ih =>
    cases t with
    | mix t₀ t₁ =>
      obtain ⟨e, -⟩ := FPT.mix.inj e
      obtain ⟨D, p, rfl, rfl⟩ := ih e
      exact ⟨.mixL D t₁, p, rfl, rfl⟩
    | _ => cases e
  | mixR q D' ih =>
    cases t with
    | mix t₀ t₁ =>
      obtain ⟨-, e⟩ := FPT.mix.inj e
      obtain ⟨D, p, rfl, rfl⟩ := ih e
      exact ⟨.mixR t₀ D, p, rfl, rfl⟩
    | _ => cases e

section Uniform

variable {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C)
include U

lemma hasClq_readdress {t : FPT} (ht : ∀ z, t.Occurs z → z ∈ C) {z : Addr} (hz : z ∈ C) :
    HasClq (t.readdress σ) _root_.id (σ z) F c ↔ HasClq t _root_.id z F c := by
  have e : lax (t.readdress σ) _root_.id (σ z) = lax t (FPT.readdressWire σ t).symm z :=
    U.draw t ht _root_.id _ (fun w => by simp) z hz
  have k : HasClq (t.readdress σ) _root_.id (σ z) F c ↔
      HasClq t (FPT.readdressWire σ t).symm z F c := by
    unfold HasClq; rw [e]
  exact k.trans (hasClq_iff (FPT.readdressWire σ t).symm.injective)

lemma rootClq_readdress {t : FPT} (ht : ∀ z, t.Occurs z → z ∈ C) {z : Addr} (hz : z ∈ C) :
    RootClq (t.readdress σ) (σ z) F ↔ RootClq t z F := by
  unfold RootClq
  rw [U.concl t ht hz, hasClq_readdress U ht hz]

/-- **Readdressing preserves and reflects the invariant**, for witnesses anywhere inside. -/
theorem cc_readdress {t : FPT} (ht : ∀ z, t.Occurs z → z ∈ C) :
    CarriesClique (t.readdress σ) F ↔ CarriesClique t F := by
  constructor
  · intro h
    obtain ⟨D', u, w, e, hu⟩ := carriesClique_iff_root.mp h
    obtain ⟨D, p, rfl, rfl⟩ := readdress_plug_inv σ D' e
    have hp : ∀ z, p.Occurs z → z ∈ C := fun z o => ht z (occurs_plug D o)
    obtain ⟨z, hz, rfl⟩ := U.concl_image p hp (w := w) (by rw [hu.1]; simp)
    exact carriesClique_iff_root.mpr
      ⟨D, p, z, rfl, (rootClq_readdress U hp (hp z (concl_occurs hz))).mp hu⟩
  · intro h
    obtain ⟨D, p, z, rfl, hp'⟩ := carriesClique_iff_root.mp h
    have hp : ∀ z, p.Occurs z → z ∈ C := fun z o => ht z (occurs_plug D o)
    obtain ⟨D', e⟩ := readdress_plug σ D p
    rw [e]
    have zc : z ∈ C := hp z (concl_occurs (by rw [hp'.1]; simp))
    exact carriesClique_iff_root.mpr ⟨D', _, σ z, rfl, (rootClq_readdress U hp zc).mpr hp'⟩

end Uniform

/-- **Case H, transported copies.** Transport along a root map preserves and reflects the
invariant, by fact B5′. -/
theorem cc_transport {θ : FPT} {f : Addr → Addr} (h : FGood θ) (k : TMap θ.concl f) :
    CarriesClique (transport f θ) F ↔ CarriesClique θ F :=
  cc_readdress (uni_stem h.2 k) (fun _ o => occurs_cone h.1 o)

/-! ## Source frames -/

/-- **Witnesses in a source frame.** A witness in `L(θ)` lies in a filled hole, or it
propagates to a full clique at a conclusion path of length at most `L.rules`. -/
theorem frame_witness (L : OT) (θ : ℕ → FPT) (hw : (L.fill θ).WF)
    (hc : CarriesClique (L.fill θ) F) :
    (∃ h ∈ L.holes, CarriesClique (OT.read θ h) F) ∨ Deep (L.fill θ) F L.rules := by
  induction L with
  | hole i f => exact .inl ⟨(i, f), List.mem_singleton_self _, hc⟩
  | ax => exact .inr (deep_of_root (cc_ax hc) _)
  | ident => exact .inr (deep_of_root (cc_ident hc) _)
  | star =>
    obtain ⟨z, h⟩ := cc_star hc
    exact absurd h not_full_star
  | un r x L ih =>
    rcases cc_un hc with h | h
    · exact .inr (deep_of_root h _)
    · rcases ih hw.1 h with h | d
      · exact .inl h
      · exact .inr (deep_un hw d)
  | wk x A L ih =>
    rcases cc_wk hc with h | h
    · exact .inr (deep_of_root h _)
    · rcases ih hw.1 h with h | d
      · exact .inl h
      · exact .inr ((deep_wk hw d).mono (by simp [OT.rules]))
  | and x L₁ L₂ i₁ i₂ =>
    rcases cc_and hc with h | h | h
    · exact .inr (deep_of_root h _)
    · rcases i₁ hw.1 h with ⟨hl, m, k⟩ | d
      · exact .inl ⟨hl, List.mem_append_left _ m, k⟩
      · exact .inr ((deep_andL hw d).mono (by simp only [OT.rules]; omega))
    · rcases i₂ hw.2.1 h with ⟨hl, m, k⟩ | d
      · exact .inl ⟨hl, List.mem_append_right _ m, k⟩
      · exact .inr ((deep_andR hw d).mono (by simp only [OT.rules]; omega))
  | mix L₁ L₂ i₁ i₂ =>
    rcases cc_mix hc with h | h | h
    · exact .inr (deep_of_root h _)
    · rcases i₁ hw.1 h with ⟨hl, m, k⟩ | d
      · exact .inl ⟨hl, List.mem_append_left _ m, k⟩
      · exact .inr ((deep_mixL hw d).mono (by simp only [OT.rules]; omega))
    · rcases i₂ hw.2.1 h with ⟨hl, m, k⟩ | d
      · exact .inl ⟨hl, List.mem_append_right _ m, k⟩
      · exact .inr ((deep_mixR hw d).mono (by simp only [OT.rules]; omega))

/-! ## Transfer across the local isomorphism -/

/-- **Transfer.** A full clique on live wires of `a` has a counterpart at the same position
of `b` when the combinatorial proofs are isomorphic. Only `Iso` is used, so the stored
witness of (S3) may be read in either direction. -/
theorem transfer {a b : FPT} (ma : a.MarkFree) (mb : b.MarkFree) (iso : Iso a b) {z : Addr}
    {g : Graph a.Wire} {K : Set (Token a.Wire)} (hg : Ilax a z = some g)
    (k : FullClique g F c K) (live : ∀ u ∈ K, u.1 ∈ LiveWires a) :
    HasClq b _root_.id z F c := by
  obtain ⟨κ, l, j, hl, hj, e⟩ := iso
  have E := congrFun e z
  rw [sem_cp ma hl, sem_cp mb hj] at E
  have ca : CP a z = some (keep (LiveWires a) g) := by
    show (Ilax a z).map (keep (LiveWires a)) = _
    rw [hg]; rfl
  rw [ca] at E
  cases cb : CP b z with
  | none => rw [cb] at E; cases E
  | some gb =>
    rw [cb] at E
    simp only [Option.map_some, Option.some.injEq] at E
    have k1 := (k.keep live).rename l
    rw [E] at k1
    obtain ⟨K₀, k0, -⟩ := k1.pullback hj
    have cb' : (Ilax b z).map (keep (LiveWires b)) = some gb := cb
    obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp cb'
    exact ⟨g', K₀, hg', k0.of_keep⟩

/-- **Positive root cliques cross the local isomorphism**, by fact (B), Lemma Λ and
`transfer`. -/
theorem rootClq_transfer {a b : FPT} (ha : FGood a) (ma : a.MarkFree) (mb : b.MarkFree)
    (iso : Iso a b) (ia : Inh (SigmaY s) a) (hab : a.concl = b.concl) (pos : F.Pos)
    (h : RootClq a z F) : RootClq b z F := by
  obtain ⟨hz, g, K, hg, k⟩ := h
  have live := live_of_clique ha ia hz hg (Formula.sub_nil F) pos
    (fun c₁ b c₂ e => absurd e (by simp)) k
  exact ⟨by rw [← hab]; exact hz, transfer ma mb iso hg k live⟩

/-- **Case R.** A full `Y` clique at depth at most `s` in the conclusion of the source side
reappears as the conclusion of an `∧` instance of the target side. -/
theorem caseR (hs : 2 ≤ s) {a b : FPT} (ha : FGood a) (hb : FGood b) (ma : a.MarkFree)
    (mb : b.MarkFree) (iso : Iso a b) (ia : Inh (SigmaY s) a) (ib : Inh (SigmaY s) b)
    (hab : a.concl = b.concl) (d : Deep a (Yform s) s) : Clq s b := by
  obtain ⟨z, A, c, hz, hY, hl, g, K, hg, k⟩ := d
  have live := live_of_clique ha ia hz hg hY (Yform_pos s) (factC hs ia hz hY hl) k
  obtain ⟨g', K', hg', k'⟩ := transfer ma mb iso hg k live
  have hz' : b.concl z = some A := by rw [← hab]; exact hz
  obtain ⟨C, y, p, q, eq, G, K₀, hG1, hG2, kG, -⟩ :=
    lemmaO_subproof hb (atomic_of_inh hb.1 ib) hz' hg' hY (Yform_pureConj hs) k'
  rw [eq]
  exact cc_plug C (cc_of_full ⟨hG1, G, K₀, hG2, kG⟩)

/-! ## The redex, in both directions -/

lemma inh_hole {θ : ℕ → FPT} {L : OT} {h : ℕ × Option (Addr → Addr)} (m : h ∈ L.holes)
    (ga : FGood (L.fill θ)) (ia : Inh (SigmaY s) (L.fill θ)) :
    FGood (OT.read θ h) ∧ Inh (SigmaY s) (OT.read θ h) := by
  obtain ⟨E, eE⟩ := OT.part (θ := θ) m
  rw [eE] at ga ia
  exact ⟨Context.good ga, ia.sub (rootSub_plug E ga.1)⟩

/-- **Forward step.** The source is `L`, used in place. A witness in a hole reappears in a
(possibly transported) copy, or the hole is too narrow to hold it (case H). Otherwise
case R applies with `L.rules ≤ s`. -/
theorem redex_fwd (hs : 2 ≤ s) {L R : OT} {θ : ℕ → FPT} (ip : L.InPlace) (rl : L.rules ≤ s)
    (s2 : ∀ i ∈ L.idx, i ∈ R.idx ∨ (θ i).width ≤ s)
    (tr : ∀ i f, (i, some f) ∈ R.holes → FGood (θ i) ∧ (θ i).MarkFree ∧ TMap (θ i).concl f)
    (ga : FGood (L.fill θ)) (gb : FGood (R.fill θ)) (ma : (L.fill θ).MarkFree)
    (mb : (R.fill θ).MarkFree) (iso : Iso (L.fill θ) (R.fill θ))
    (ia : Inh (SigmaY s) (L.fill θ)) (ib : Inh (SigmaY s) (R.fill θ))
    (hab : (L.fill θ).concl = (R.fill θ).concl) (hc : Clq s (L.fill θ)) : Clq s (R.fill θ) := by
  rcases frame_witness L θ ga.1 hc with ⟨⟨i, f⟩, m, k⟩ | d
  · obtain rfl : f = none := ip.2 _ m
    have mi : i ∈ L.idx := List.mem_map.mpr ⟨_, m, rfl⟩
    rcases s2 i mi with ri | w
    · obtain ⟨⟨i', f'⟩, m', rfl⟩ := List.mem_map.mp ri
      obtain ⟨E', eE'⟩ := OT.part (θ := θ) m'
      rw [eE']
      apply cc_plug
      cases f' with
      | none => exact k
      | some g =>
        obtain ⟨g1, -, g3⟩ := tr _ _ m'
        exact (cc_transport g1 g3).mpr k
    · exfalso
      obtain ⟨gi, ii⟩ := inh_hole m ga ia
      have := width_of_clq (by omega) gi ii k
      exact absurd (this.trans w) (by omega)
  · exact caseR hs ga gb ma mb iso ia ib hab (d.mono rl)

/-- **Backward step.** The source is `R`. A witness in a copy of a hole goes back to the
hole's derivation by reflecting the transport, and that derivation is used in place by
`L`. Otherwise case R applies with `R.rules ≤ s`. -/
theorem redex_bwd (hs : 2 ≤ s) {L R : OT} {θ : ℕ → FPT} (ip : L.InPlace) (rr : R.rules ≤ s)
    (s2' : ∀ i ∈ R.idx, i ∈ L.idx)
    (tr : ∀ i f, (i, some f) ∈ R.holes → FGood (θ i) ∧ (θ i).MarkFree ∧ TMap (θ i).concl f)
    (ga : FGood (R.fill θ)) (gb : FGood (L.fill θ)) (ma : (R.fill θ).MarkFree)
    (mb : (L.fill θ).MarkFree) (iso : Iso (R.fill θ) (L.fill θ))
    (ia : Inh (SigmaY s) (R.fill θ)) (ib : Inh (SigmaY s) (L.fill θ))
    (hab : (R.fill θ).concl = (L.fill θ).concl) (hc : Clq s (R.fill θ)) : Clq s (L.fill θ) := by
  rcases frame_witness R θ ga.1 hc with ⟨⟨i, f⟩, m, k⟩ | d
  · have k' : CarriesClique (θ i) (Yform s) := by
      cases f with
      | none => exact k
      | some g =>
        obtain ⟨g1, -, g3⟩ := tr _ _ m
        exact (cc_transport g1 g3).mp k
    obtain ⟨⟨i', f'⟩, m', e⟩ := List.mem_map.mp (s2' i (List.mem_map.mpr ⟨_, m, rfl⟩))
    simp only at e
    subst e
    obtain rfl : f' = none := ip.2 _ m'
    obtain ⟨E, eE⟩ := OT.part (θ := θ) m'
    rw [eE]
    exact cc_plug E k'
  · exact caseR hs ga gb ma mb iso ia ib hab (d.mono rr)

end PWS.LKStar.Weak.Full
