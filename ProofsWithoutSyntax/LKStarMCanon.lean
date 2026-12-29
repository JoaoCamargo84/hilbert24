import ProofsWithoutSyntax.LKStarMLocal

/-! # Theorem C‡ for unit-free LK*W

The two ordinary endpoints have the same addressed sequent. The intermediate
trees may contain ∗ and marks. Every global excision in a G5c path is replaced
by the local derivation of Theorem L. The reverse direction uses the marked
semantics at each intermediate tree.
-/

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar.Perm

variable {p q : WPT} {Γ : ASeq}

/-! The identity-labelled form of the marked semantics. The wire types
of an ordinary proof and its embedding are related by `embWire`. -/

theorem markedCP_map {ι : Type} (t : MPT) {f : t.Wire → ι} (hf : Function.Injective f) (z : Addr) :
    (markedCP t z).map (Graph.rename f) = sem t f z :=
  (sem_comp t id hf z).symm

theorem markedCP_embed (p : WPT) (z : Addr) :
    (markedCP (embed p) z).map (Graph.rename (embWire p)) = Weak.CP p z :=
  (markedCP_map _ (embWire p).injective z).trans (congrFun (ordinaryCP p) z)

theorem markedCP_marks (hp : WGood p) (S : Set Addr) (z : Addr) :
    (markedCP (marks (select p S) (embed p)) z).map
        (Graph.rename (embWire p ∘ markWire (select p S) (embed p))) =
      cut (Weak.Ilax p) (Hub p.concl (Weak.Ilax p) S) z :=
  (markedCP_map _ ((embWire p).injective.comp (markWire _ _).injective) z).trans
    (congrFun (conclusion_marks hp S) z)

theorem markedCP_context {C : Context} {t : MPT} (h : MGood (C.plug t)) :
    markedCP (C.plug t) = (C.fill t (tidy t) id).read (C.plug t).concl :=
  lemmaG h Function.injective_id

/-- The common-name comparison is an equality after renaming the two
marked proof drawings. There is no condition on the number of erased wires. -/
theorem iso_iff_markedCP (t u : MPT) :
    Iso t u ↔ ∃ (ι : Type) (f : t.Wire → ι) (g : u.Wire → ι),
      Function.Injective f ∧ Function.Injective g ∧
      ∀ z, (markedCP t z).map (Graph.rename f) = (markedCP u z).map (Graph.rename g) := by
  constructor
  · rintro ⟨ι,f,g,h,k,e⟩
    exact ⟨ι,f,g,h,k,fun z => by rw [markedCP_map _ h,markedCP_map _ k,e]⟩
  rintro ⟨ι,f,g,h,k,e⟩
  exact ⟨ι,f,g,h,k,funext (fun z => by rw [← markedCP_map _ h,← markedCP_map _ k,e])⟩

lemma embed_rotation (m : Weak.Rotation p q) : Rotation (embed p) (embed q) := by
  cases m with
  | uu h w => exact .uu h ((embed_good _).mpr w)
  | andL h w => exact .andL h ((embed_good _).mpr w)
  | andR h w => exact .andR h ((embed_good _).mpr w)
  | mixL w => exact .mixL ((embed_good _).mpr w)
  | mixR w => exact .mixR ((embed_good _).mpr w)
  | mixComm w => exact .mixComm ((embed_good _).mpr w)
  | mixAssoc w => exact .mixAssoc ((embed_good _).mpr w)
  | ma00 w => exact .ma00 ((embed_good _).mpr w)
  | ma01 w => exact .ma01 ((embed_good _).mpr w)
  | ma10 w => exact .ma10 ((embed_good _).mpr w)
  | ma11 w => exact .ma11 ((embed_good _).mpr w)
  | aa00 h d w => exact .aa00 h (by rw [embed_concl]; exact d) ((embed_good _).mpr w)
  | aa01 h d w => exact .aa01 h (by rw [embed_concl]; exact d) ((embed_good _).mpr w)
  | aa10 h d w => exact .aa10 h (by rw [embed_concl]; exact d) ((embed_good _).mpr w)
  | aa11 h d w => exact .aa11 h (by rw [embed_concl]; exact d) ((embed_good _).mpr w)
  | ctrComm w =>
    simp only [embed,embed_readdress]
    exact .ctrComm ((embed_good _).mpr w)
  | ctrAssoc w =>
    simp only [embed,embed_readdress]
    exact .ctrAssoc ((embed_good _).mpr w)

lemma embed_move (m : Weak.Move p q) : MarkedEq (embed p) (embed q) := by
  induction m with
  | root r => exact Steps.one (.perm (embed_rotation r))
  | gc h => exact (theoremL h).promote
  | wk _ ih => exact ih.wk
  | un _ ih => exact ih.un
  | andL _ ih => exact ih.andL
  | andR _ ih => exact ih.andR
  | mixL _ ih => exact ih.mixL
  | mixR _ ih => exact ih.mixR

theorem embed_excEq (m : ExcEq p q) : MarkedEq (embed p) (embed q) := by
  induction m with
  | rel _ _ e => exact embed_move e
  | refl => exact Steps.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- Theorem C‡. Only the intermediate derivations use the marked syntax. -/
theorem theoremC (hp : WProves p Γ) (hq : WProves q Γ) :
    HubIso p q ↔ MarkedEq (embed p) (embed q) := by
  refine ⟨fun a => embed_excEq ((theoremB hp hq).mp a),fun m => ?_⟩
  exact (m.sound ((embed_good _).mpr hp.good)).ordinary hp.good hq.good

theorem excEq_iff_markedEq (hp : WProves p Γ) (hq : WProves q Γ) :
    ExcEq p q ↔ MarkedEq (embed p) (embed q) :=
  (theoremB hp hq).symm.trans (theoremC hp hq)

/-- Hughes's graph isomorphism over the fixed target of the whole sequent,
including every occurrence restored by weakening. -/
theorem annalsIso_iff_markedEq (hp : WProves p Γ) (hq : WProves q Γ) :
    (toCombinatorialProof hp).toData.Iso (toCombinatorialProof hq).toData ↔
      MarkedEq (embed p) (embed q) :=
  (annalsIso_iff_excEq hp hq).trans (excEq_iff_markedEq hp hq)

end PWS.LKStar.Weak.Marked
