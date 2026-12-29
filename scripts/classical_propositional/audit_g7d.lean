import ProofsWithoutSyntax

-- G7d. All public theorems and the supporting interfaces below.

-- LKStarUnitDSyntax
#print axioms PWS.LKStar.Units.Structural.EN_isExpansionNet
#print axioms PWS.LKStar.Units.Structural.I_eq_E_EN
#print axioms PWS.LKStar.Units.Structural.E_respects_iso
#print axioms PWS.LKStar.Units.Structural.cpIso_of_netIso

-- LKStarUnitDRecovery
#print axioms PWS.LKStar.Units.Structural.extract_nonempty
#print axioms PWS.LKStar.Units.Structural.witness_both
#print axioms PWS.LKStar.Units.Structural.witness_nonempty
#print axioms PWS.LKStar.Units.Structural.witness_recovery
#print axioms PWS.LKStar.Units.Structural.crossConnected_iff
#print axioms PWS.LKStar.Units.Structural.existsUnique_witness
#print axioms PWS.LKStar.Units.Structural.extract_injective
#print axioms PWS.LKStar.Units.Structural.E_injective
#print axioms PWS.LKStar.Units.Structural.E_reflects_iso

-- LKStarUnitDPerm
#print axioms PWS.LKStar.Units.Structural.Perm.map_mixOp
#print axioms PWS.LKStar.Units.Structural.Perm.fst_annotate
#print axioms PWS.LKStar.Units.Structural.Perm.annotate_comp
#print axioms PWS.LKStar.Units.Structural.Perm.incomp_of_mixOp
#print axioms PWS.LKStar.Units.Structural.Perm.exists_unique_root
#print axioms PWS.LKStar.Units.Structural.Perm.unOp_mixOp_left
#print axioms PWS.LKStar.Units.Structural.Perm.unOp_mixOp_right
#print axioms PWS.LKStar.Units.Structural.Perm.andV_congr
#print axioms PWS.LKStar.Units.Structural.Perm.URule.seq_congr
#print axioms PWS.LKStar.Units.Structural.Perm.URule.net_congr
#print axioms PWS.LKStar.Units.Structural.Perm.sound_uu
#print axioms PWS.LKStar.Units.Structural.Perm.sound_mixL
#print axioms PWS.LKStar.Units.Structural.Perm.sound_mixR
#print axioms PWS.LKStar.Units.Structural.Perm.and_concl_of_ne
#print axioms PWS.LKStar.Units.Structural.Perm.sound_andL
#print axioms PWS.LKStar.Units.Structural.Perm.sound_andR
#print axioms PWS.LKStar.Units.Structural.Perm.sound_aa00
#print axioms PWS.LKStar.Units.Structural.Perm.sound_aa01
#print axioms PWS.LKStar.Units.Structural.Perm.sound_aa10
#print axioms PWS.LKStar.Units.Structural.Perm.sound_aa11
#print axioms PWS.LKStar.Units.Structural.Perm.disj_mix_of
#print axioms PWS.LKStar.Units.Structural.Perm.sound_ma00
#print axioms PWS.LKStar.Units.Structural.Perm.sound_ma01
#print axioms PWS.LKStar.Units.Structural.Perm.sound_ma10
#print axioms PWS.LKStar.Units.Structural.Perm.sound_ma11
#print axioms PWS.LKStar.Units.Structural.Perm.sound_mixComm
#print axioms PWS.LKStar.Units.Structural.Perm.sound_mixAssoc
#print axioms PWS.LKStar.Units.Structural.Perm.annotate_readdress
#print axioms PWS.LKStar.Units.Structural.Perm.sound_ctrComm
#print axioms PWS.LKStar.Units.Structural.Perm.sound_ctrAssoc
#print axioms PWS.LKStar.Units.Structural.Perm.annotate_congr
#print axioms PWS.LKStar.Units.Structural.Perm.RStep.sound
#print axioms PWS.LKStar.Units.Structural.Perm.AnnEq.netIso
#print axioms PWS.LKStar.Units.Structural.Perm.Step.sound
#print axioms PWS.LKStar.Units.Structural.Perm.Step.proves_iff
#print axioms PWS.LKStar.Units.Structural.Perm.Step.netIso
#print axioms PWS.LKStar.Units.Structural.Perm.PermEq.sound
#print axioms PWS.LKStar.Units.Structural.Perm.PermEq.proves_iff
#print axioms PWS.LKStar.Units.Structural.Perm.permEq_netIso
#print axioms PWS.LKStar.Units.Structural.Perm.direct_eq_E
#print axioms PWS.LKStar.Units.Structural.Perm.I_eq_E_EN
#print axioms PWS.LKStar.Units.Structural.Perm.distinct_annotate
#print axioms PWS.LKStar.Units.Structural.Perm.cpIso_iff_netIso
#print axioms PWS.LKStar.Units.Structural.Perm.annotate_mix_left
#print axioms PWS.LKStar.Units.Structural.Perm.annotate_mix_right
#print axioms PWS.LKStar.Units.Structural.Perm.premise_wires_disjoint
#print axioms PWS.LKStar.Units.Structural.Perm.premise_un
#print axioms PWS.LKStar.Units.Structural.Perm.URule.or_inputs
#print axioms PWS.LKStar.Units.Structural.Perm.premise_mix
#print axioms PWS.LKStar.Units.Structural.Perm.premise_and
#print axioms PWS.LKStar.Units.Structural.Perm.annotate_toPT
#print axioms PWS.LKStar.Units.Structural.Perm.wf_toPT
#print axioms PWS.LKStar.Units.Structural.Perm.proves_erase
#print axioms PWS.LKStar.Units.Structural.Perm.EN_erase
#print axioms PWS.LKStar.Units.Structural.Perm.I_erase

-- LKStarUnitDCanon
#print axioms PWS.LKStar.Units.Structural.Perm.PermEq.refl
#print axioms PWS.LKStar.Units.Structural.Perm.PermEq.symm
#print axioms PWS.LKStar.Units.Structural.Perm.PermEq.trans
#print axioms PWS.LKStar.Units.Structural.Perm.PermEq.root
#print axioms PWS.LKStar.Units.Structural.Perm.PermEq.lift
#print axioms PWS.LKStar.Units.Structural.Perm.Bracket.connected
#print axioms PWS.LKStar.Units.Structural.Perm.Bracket.mix_connected
#print axioms PWS.LKStar.Units.Structural.Perm.live_mix
#print axioms PWS.LKStar.Units.Structural.Perm.un_into_mix
#print axioms PWS.LKStar.Units.Structural.Perm.separate
#print axioms PWS.LKStar.Units.Structural.Perm.restrict_mix
#print axioms PWS.LKStar.Units.Structural.Perm.separateMix
#print axioms PWS.LKStar.Units.Structural.Perm.forceOr
#print axioms PWS.LKStar.Units.Structural.Perm.exposeOr
#print axioms PWS.LKStar.Units.Structural.Perm.annotate_un_congr
#print axioms PWS.LKStar.Units.Structural.Perm.gather
#print axioms PWS.LKStar.Units.Structural.Perm.forceCtr
#print axioms PWS.LKStar.Units.Structural.Perm.forceCtrInputs
#print axioms PWS.LKStar.Units.Structural.Perm.ends_andL_core
#print axioms PWS.LKStar.Units.Structural.Perm.ends_andR_core
#print axioms PWS.LKStar.Units.Structural.Perm.forceAnd
#print axioms PWS.LKStar.Units.Structural.Perm.same_concl
#print axioms PWS.LKStar.Units.Structural.Perm.ax_eq_of_concl
#print axioms PWS.LKStar.Units.Structural.Perm.match_mix
#print axioms PWS.LKStar.Units.Structural.Perm.permEq_of_annotate
#print axioms PWS.LKStar.Units.Structural.Perm.permEq_of_netIso
#print axioms PWS.LKStar.Units.Structural.Perm.netIso_iff_permEq
#print axioms PWS.LKStar.Units.Structural.Perm.cpIso_iff_permEq

-- LKStarUnitDW
#print axioms PWS.LKStar.Units.Structural.Weak.wexists_unique_root
#print axioms PWS.LKStar.Units.Structural.Weak.lax_none
#print axioms PWS.LKStar.Units.Structural.Weak.distinct_lax
#print axioms PWS.LKStar.Units.Structural.Weak.lax_mix_left
#print axioms PWS.LKStar.Units.Structural.Weak.lax_mix_right
#print axioms PWS.LKStar.Units.Structural.Weak.end_exists

-- LKStarUnitDWHub
#print axioms PWS.LKStar.Units.Structural.Weak.leaf_nonempty
#print axioms PWS.LKStar.Units.Structural.Weak.allowed_union
#print axioms PWS.LKStar.Units.Structural.Weak.hub_allowed
#print axioms PWS.LKStar.Units.Structural.Weak.Allowed.subset_hub
#print axioms PWS.LKStar.Units.Structural.Weak.hub_greatest

-- LKStarUnitDWSlots
#print axioms PWS.LKStar.Units.Structural.Weak.typed_lax
#print axioms PWS.LKStar.Units.Structural.Weak.typed_I

-- LKStarUnitDWFusion
#print axioms PWS.LKStar.Units.Structural.Weak.lax_comp
#print axioms PWS.LKStar.Units.Structural.Weak.edge_mix
#print axioms PWS.LKStar.Units.Structural.Weak.coloured_lax

-- LKStarUnitDWRestrict
#print axioms PWS.LKStar.Units.Structural.Weak.liftCopy_eq
#print axioms PWS.LKStar.Units.Structural.Weak.principal_bound
#print axioms PWS.LKStar.Units.Structural.Weak.Part.rise_spec
#print axioms PWS.LKStar.Units.Structural.Weak.valid_congr
#print axioms PWS.LKStar.Units.Structural.Weak.valid_mix

-- LKStarUnitDWExcise
#print axioms PWS.LKStar.Units.Structural.Weak.result_ax
#print axioms PWS.LKStar.Units.Structural.Weak.result_one
#print axioms PWS.LKStar.Units.Structural.Weak.joined_mix
#print axioms PWS.LKStar.Units.Structural.Weak.result_mix
#print axioms PWS.LKStar.Units.Structural.Weak.result_and_dead
#print axioms PWS.LKStar.Units.Structural.Weak.result_and_live
#print axioms PWS.LKStar.Units.Structural.Weak.prune_result

-- LKStarUnitDWCollect
#print axioms PWS.LKStar.Units.Structural.Weak.theoremA
#print axioms PWS.LKStar.Units.Structural.Weak.survivors
#print axioms PWS.LKStar.Units.Structural.Weak.excise_spec
#print axioms PWS.LKStar.Units.Structural.Weak.excise_zero
#print axioms PWS.LKStar.Units.Structural.Weak.rebuild_nonempty
#print axioms PWS.LKStar.Units.Structural.Weak.prune_nonempty
#print axioms PWS.LKStar.Units.Structural.Weak.ε_nonempty
#print axioms PWS.LKStar.Units.Structural.Weak.ε_core
#print axioms PWS.LKStar.Units.Structural.Weak.core_proves
#print axioms PWS.LKStar.Units.Structural.Weak.strong_concl
#print axioms PWS.LKStar.Units.Structural.Weak.strong_wf
#print axioms PWS.LKStar.Units.Structural.Weak.hub_nonempty
#print axioms PWS.LKStar.Units.Structural.Weak.restore_spec
#print axioms PWS.LKStar.Units.Structural.Weak.gc_spec
#print axioms PWS.LKStar.Units.Structural.Weak.gc_proves
#print axioms PWS.LKStar.Units.Structural.Weak.corollaryA''
#print axioms PWS.LKStar.Units.Structural.Weak.fst_paint
#print axioms PWS.LKStar.Units.Structural.Perm.URule.ink_congr
#print axioms PWS.LKStar.Units.Structural.Weak.paint_congr
#print axioms PWS.LKStar.Units.Structural.Weak.snd_paint
#print axioms PWS.LKStar.Units.Structural.Weak.paint_readdress

-- LKStarUnitDWRotate
#print axioms PWS.LKStar.Units.Structural.Weak.sound_uu
#print axioms PWS.LKStar.Units.Structural.Weak.sound_mixL
#print axioms PWS.LKStar.Units.Structural.Weak.sound_mixR
#print axioms PWS.LKStar.Units.Structural.Weak.and_concl_of_ne
#print axioms PWS.LKStar.Units.Structural.Weak.sound_andL
#print axioms PWS.LKStar.Units.Structural.Weak.sound_andR
#print axioms PWS.LKStar.Units.Structural.Weak.sound_aa00
#print axioms PWS.LKStar.Units.Structural.Weak.sound_aa01
#print axioms PWS.LKStar.Units.Structural.Weak.sound_aa10
#print axioms PWS.LKStar.Units.Structural.Weak.sound_aa11
#print axioms PWS.LKStar.Units.Structural.Weak.disj_mix_of
#print axioms PWS.LKStar.Units.Structural.Weak.sound_ma00
#print axioms PWS.LKStar.Units.Structural.Weak.sound_ma01
#print axioms PWS.LKStar.Units.Structural.Weak.sound_ma10
#print axioms PWS.LKStar.Units.Structural.Weak.sound_ma11
#print axioms PWS.LKStar.Units.Structural.Weak.sound_mixComm
#print axioms PWS.LKStar.Units.Structural.Weak.sound_mixAssoc
#print axioms PWS.LKStar.Units.Structural.Weak.sound_ctrComm
#print axioms PWS.LKStar.Units.Structural.Weak.sound_ctrAssoc
#print axioms PWS.LKStar.Units.Structural.Weak.Rotation.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Rotation.lax_iso

-- LKStarUnitDWCanon
#print axioms PWS.LKStar.Units.Structural.Weak.prune_map
#print axioms PWS.LKStar.Units.Structural.Weak.reduces_gc
#print axioms PWS.LKStar.Units.Structural.Weak.Reduces.refl
#print axioms PWS.LKStar.Units.Structural.Weak.Rotation.reduces
#print axioms PWS.LKStar.Units.Structural.Weak.Reduces.un
#print axioms PWS.LKStar.Units.Structural.Weak.Reduces.wk
#print axioms PWS.LKStar.Units.Structural.Weak.Reduces.mix
#print axioms PWS.LKStar.Units.Structural.Weak.Reduces.and
#print axioms PWS.LKStar.Units.Structural.Weak.iso_of_lax
#print axioms PWS.LKStar.Units.Structural.Weak.iso_lax_eq
#print axioms PWS.LKStar.Units.Structural.Weak.hubIso_iff_gc
#print axioms PWS.LKStar.Units.Structural.Weak.gc_labels
#print axioms PWS.LKStar.Units.Structural.Weak.Reduces.iso
#print axioms PWS.LKStar.Units.Structural.Weak.strip_core
#print axioms PWS.LKStar.Units.Structural.Weak.HubIso.core_iso
#print axioms PWS.LKStar.Units.Structural.Weak.HubIso.core_perm
#print axioms PWS.LKStar.Units.Structural.Weak.gc_iso_refl
#print axioms PWS.LKStar.Units.Structural.Weak.gc_iso_symm
#print axioms PWS.LKStar.Units.Structural.Weak.gc_iso_trans
#print axioms PWS.LKStar.Units.Structural.Weak.Move.reduces
#print axioms PWS.LKStar.Units.Structural.Weak.Move.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Rotation.sound_hub
#print axioms PWS.LKStar.Units.Structural.Weak.lemmaG
#print axioms PWS.LKStar.Units.Structural.Weak.ExcEq.proves
#print axioms PWS.LKStar.Units.Structural.Weak.ExcEq.sound
#print axioms PWS.LKStar.Units.Structural.Weak.theoremB

-- LKStarUnitDWAnnals
#print axioms PWS.LKStar.Units.Structural.Weak.live_lax
#print axioms PWS.LKStar.Units.Structural.Weak.closed_gc
#print axioms PWS.LKStar.Units.Structural.Weak.record_iff_tip
#print axioms PWS.LKStar.Units.Structural.Weak.edge_iff_tip
#print axioms PWS.LKStar.Units.Structural.Weak.source_skew
#print axioms PWS.LKStar.Units.Structural.Weak.wires_of_iso
#print axioms PWS.LKStar.Units.Structural.Weak.live_support
#print axioms PWS.LKStar.Units.Structural.Weak.traceProof_iso_iff
#print axioms PWS.LKStar.Units.Structural.Weak.annalsIso_iff_hubIso
#print axioms PWS.LKStar.Units.Structural.Weak.annalsIso_iff_excEq
#print axioms PWS.LKStar.Units.Structural.Weak.sequent_valid

-- LKStarUnitDM
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.wexists_unique_root
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lax_none
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.distinct_lax
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lax_mix_left
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lax_mix_right
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.embed_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.embed_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.embed_proves
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.forced_embed
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.pool_valid
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Eligible.subset_pool
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.pool_greatest
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sem_embed
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.ordinaryCP
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.marks_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.marks_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sem_marks
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.conclusion_marks

-- LKStarUnitDMContext
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.typed_lax
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.typed_I
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.valid_congr
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.valid_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lax_comp
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lemmaK
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.accept_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Trace.cap_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Context.fill_raw
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lemmaG
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.skew_rename_iff
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sem_comp
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Iso.refl
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Iso.symm
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Iso.trans
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.plug_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.plug_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Iso.context
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Iso.ordinary
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.iso_raw
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.iso_id
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.iso_step

-- LKStarUnitDMRotate
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.fst_paint
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.paint_congr
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.snd_paint
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.paint_readdress
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.PaintEq.iso
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.forced_readdress
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_uu
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_mixL
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_mixR
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.and_concl_of_ne
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_andL
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_andR
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_aa00
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_aa01
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_aa10
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_aa11
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.disj_mix_of
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_ma00
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_ma01
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_ma10
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_ma11
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_mixComm
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_mixAssoc
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_ctrComm
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.sound_ctrAssoc
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Rotation.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Rotation.iso
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Rotation.context

-- LKStarUnitDMMove
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.principal_bound
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.readdress_congr
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_paint
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_o2
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_ww
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_wun
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_wmixL
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_wmixR
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_wandL
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_wandR
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_o4
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_o3a
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_o3b
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_o3c
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_o3d
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2un
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2side
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2wk
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2and
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2mixL
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2mixR
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2andL
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2andR
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2comm
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m2idem
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m3
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m5L
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m5R
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m1R
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m1L
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m4
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Law.good
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Law.trans
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Law.context
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Law.wk
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Law.andL
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Law.andR
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_rot
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_m4at
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_o5R
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_o5L
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.law_truth
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Rule.law
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.propositionS
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Steps.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.derive_m4at
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.derive_o5R
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.derive_o5L

-- LKStarUnitDMCanon
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.node_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.normal_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.push_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.local_prune
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.stack_embed
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.stack_spec
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lemmaR_order
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lemmaR
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lemmaR_some
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.lemmaR_none
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.theoremL
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.markedCP_map
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.markedCP_embed
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.markedCP_marks
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.markedCP_context
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.iso_iff_markedCP
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.embed_excEq
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.theoremC
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.excEq_iff_markedEq
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.annalsIso_iff_markedEq

-- LKStarUnitDF
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.mMixes_embed
#print axioms PWS.LKStar.Units.Structural.Perm.URule.fseq_congr
#print axioms PWS.LKStar.Units.Structural.Weak.Full.wexists_unique_root
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lax_none
#print axioms PWS.LKStar.Units.Structural.Weak.Full.distinct_lax
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lax_mix_left
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lax_mix_right
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofM_concl_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofM_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofM_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofM_proves
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofM_embed_ordinary

-- LKStarUnitDFSem
#print axioms PWS.LKStar.Units.Structural.Weak.Full.marks_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Full.marks_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Full.typed_lax
#print axioms PWS.LKStar.Units.Structural.Weak.Full.typed_I
#print axioms PWS.LKStar.Units.Structural.Weak.Full.valid_congr
#print axioms PWS.LKStar.Units.Structural.Weak.Full.valid_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lax_comp
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lemmaK
#print axioms PWS.LKStar.Units.Structural.Weak.Full.accept_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Context.fill_raw
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lemmaG
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sem_comp
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Iso.refl
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Iso.symm
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Iso.trans
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plug_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plug_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Iso.context
#print axioms PWS.LKStar.Units.Structural.Weak.Full.iso_raw
#print axioms PWS.LKStar.Units.Structural.Weak.Full.iso_id
#print axioms PWS.LKStar.Units.Structural.Weak.Full.iso_step
#print axioms PWS.LKStar.Units.Structural.Perm.URule.fink_congr
#print axioms PWS.LKStar.Units.Structural.Weak.Full.fst_paint
#print axioms PWS.LKStar.Units.Structural.Weak.Full.paint_congr
#print axioms PWS.LKStar.Units.Structural.Weak.Full.snd_paint
#print axioms PWS.LKStar.Units.Structural.Weak.Full.paint_readdress
#print axioms PWS.LKStar.Units.Structural.Weak.Full.PaintEq.iso
#print axioms PWS.LKStar.Units.Structural.Weak.Full.forced_readdress

-- LKStarUnitDFRotate
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_uu
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_mixL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_mixR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.and_concl_of_ne
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_andL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_andR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_aa00
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_aa01
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_aa10
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_aa11
#print axioms PWS.LKStar.Units.Structural.Weak.Full.disj_mix_of
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_ma00
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_ma01
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_ma10
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_ma11
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_mixComm
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_mixAssoc
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_ctrComm
#print axioms PWS.LKStar.Units.Structural.Weak.Full.sound_ctrAssoc
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Rotation.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Rotation.iso
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Rotation.context
#print axioms PWS.LKStar.Units.Structural.Weak.Full.principal_bound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.readdress_congr

-- LKStarUnitDFOrd
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_paint
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_paint
#print axioms PWS.LKStar.Units.Structural.Weak.Full.PLaw.law
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_o2
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_o2
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_ww
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_ww
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_wun
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_wun
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_wmixL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_wmixL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_wmixR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_wmixR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_wandL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_wandL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_wandR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_wandR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_o4
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_o4
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_o3a
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_o3a
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_o3b
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_o3b
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_o3c
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_o3c
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_o3d
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_o3d
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2un
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2side
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2wk
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2and
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2mixL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2mixR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2andL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2andR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2comm
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m2idem
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m3
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m5L
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m5R
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m1R
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m1L
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m4
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_truth
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Law.good
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Law.trans
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Law.context
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Law.wk
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Law.andL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Law.andR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_rot
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_m4at
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_o5R
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_o5L

-- LKStarUnitDFMove
#print axioms PWS.LKStar.Units.Structural.Weak.Full.idt_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Full.idt_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Full.FGood.ident_indep
#print axioms PWS.LKStar.Units.Structural.Weak.Full.or_and_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_eTop
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_eBot
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_eConj
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_eConj
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_eDisj
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_eDisj
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plaw_d
#print axioms PWS.LKStar.Units.Structural.Weak.Full.law_d
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Rule.law
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Step.law
#print axioms PWS.LKStar.Units.Structural.Weak.Full.MarkedEq.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lift_rotation
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lift_rule
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lift_step
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lift_steps
#print axioms PWS.LKStar.Units.Structural.Weak.Full.iso_ofM
#print axioms PWS.LKStar.Units.Structural.Weak.Full.FPath.sound

-- LKStarUnitDFNorm
#print axioms PWS.LKStar.Units.Structural.Weak.Full.NWalk.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.NWalk.plaw
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofW_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofW_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofW_wf
#print axioms PWS.LKStar.Units.Structural.Weak.Full.wf_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Full.roots_indep
#print axioms PWS.LKStar.Units.Structural.Weak.Full.expose
#print axioms PWS.LKStar.Units.Structural.Weak.Full.normCtr
#print axioms PWS.LKStar.Units.Structural.Weak.Full.idt_mixes
#print axioms PWS.LKStar.Units.Structural.Weak.Full.normIdt
#print axioms PWS.LKStar.Units.Structural.Weak.Full.normalizeAux
#print axioms PWS.LKStar.Units.Structural.Weak.Full.normalize

-- LKStarUnitDFCanon
#print axioms PWS.LKStar.Units.Structural.Weak.Full.DIso.renameL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.DIso.renameR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.HubIso.refl
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_iff_dIso
#print axioms PWS.LKStar.Units.Structural.Weak.Full.weak_hubIso_iff_dIso
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_transfer
#print axioms PWS.LKStar.Units.Structural.Weak.Full.normalForm_spec
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_iff_normal
#print axioms PWS.LKStar.Units.Structural.Weak.Full.toCombinatorialProof_indep
#print axioms PWS.LKStar.Units.Structural.Weak.Full.annalsIso_iff_hubIso
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_of_iso
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_iff_markedEq
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_iff_fPath
#print axioms PWS.LKStar.Units.Structural.Weak.Full.annalsIso_iff_markedEq
#print axioms PWS.LKStar.Units.Structural.Weak.Full.annalsIso_iff_fPath
#print axioms PWS.LKStar.Units.Structural.Weak.Full.DIso.refl
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_of_laxEq
#print axioms PWS.LKStar.Units.Structural.Weak.Full.markedEq_of_laxEq

-- LKStarUnitDFExcise
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Part.rise_spec
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Part.fromWeak_spec
#print axioms PWS.LKStar.Units.Structural.Weak.Full.eta_trace
#print axioms PWS.LKStar.Units.Structural.Weak.Full.result_ax
#print axioms PWS.LKStar.Units.Structural.Weak.Full.result_one
#print axioms PWS.LKStar.Units.Structural.Weak.Full.result_ident
#print axioms PWS.LKStar.Units.Structural.Weak.Full.result_star
#print axioms PWS.LKStar.Units.Structural.Weak.Full.joined_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Full.result_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Full.result_and_dead
#print axioms PWS.LKStar.Units.Structural.Weak.Full.result_and_live
#print axioms PWS.LKStar.Units.Structural.Weak.Full.prune_result

-- LKStarUnitDFAgree
#print axioms PWS.LKStar.Units.Structural.Weak.Full.theoremA
#print axioms PWS.LKStar.Units.Structural.Weak.Full.survivors
#print axioms PWS.LKStar.Units.Structural.Weak.Full.excise_spec
#print axioms PWS.LKStar.Units.Structural.Weak.Full.excise_zero
#print axioms PWS.LKStar.Units.Structural.Weak.Full.rebuild_nonempty
#print axioms PWS.LKStar.Units.Structural.Weak.Full.prune_nonempty
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ε_nonempty
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ε_core
#print axioms PWS.LKStar.Units.Structural.Weak.Full.core_proves
#print axioms PWS.LKStar.Units.Structural.Weak.Full.prune_plain
#print axioms PWS.LKStar.Units.Structural.Weak.Full.restore_spec
#print axioms PWS.LKStar.Units.Structural.Weak.Full.gc_ordinary
#print axioms PWS.LKStar.Units.Structural.Weak.Full.gc_spec
#print axioms PWS.LKStar.Units.Structural.Weak.Full.gc_proves
#print axioms PWS.LKStar.Units.Structural.Weak.Full.corollaryA''
#print axioms PWS.LKStar.Units.Structural.Weak.Full.iso_gc
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofPT_mix
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ofPT_concl
#print axioms PWS.LKStar.Units.Structural.Weak.Full.prune_ofW
#print axioms PWS.LKStar.Units.Structural.Weak.Full.excise_ofW
#print axioms PWS.LKStar.Units.Structural.Weak.Full.core_ofW
#print axioms PWS.LKStar.Units.Structural.Weak.Full.gc_ofW

-- LKStarUnitDFExcEq
#print axioms PWS.LKStar.Units.Structural.Weak.Full.gc_eq_of
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Garbage.law
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Part.rebuild_congr
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Garbage.ε_eq
#print axioms PWS.LKStar.Units.Structural.Weak.Full.propositionG
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ExcRoot.law
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ExcStep.iso
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ExcEqF.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.ExcEqF.gc_self
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Garbage.excEqF
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Garbage.excEqF_ctx
#print axioms PWS.LKStar.Units.Structural.Weak.Full.NormStep.excEqF
#print axioms PWS.LKStar.Units.Structural.Weak.Full.NWalk.excEqF
#print axioms PWS.LKStar.Units.Structural.Weak.Full.normalize_exc
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lift_move
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lift_excEq
#print axioms PWS.LKStar.Units.Structural.Weak.Full.theoremBF
#print axioms PWS.LKStar.Units.Structural.Weak.Full.annalsIso_iff_excEqF
#print axioms PWS.LKStar.Units.Structural.Weak.Full.excEqF_iff_markedEq
#print axioms PWS.LKStar.Units.Structural.Weak.Full.excEqF_of_laxEq
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_iff_excPath
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lemmaG_F
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lemmaG_F_annals

-- LKStarUnitDWideSeq
#print axioms PWS.LKStar.Units.Structural.Wide.I_count_token
#print axioms PWS.LKStar.Units.Structural.Wide.Raw.split_ports
#print axioms PWS.LKStar.Units.Structural.Wide.split_tensor
#print axioms PWS.LKStar.Units.Structural.Wide.reduce_ctr
#print axioms PWS.LKStar.Units.Structural.Wide.reduce_head
#print axioms PWS.LKStar.Units.Structural.Wide.build_of_raw
#print axioms PWS.LKStar.Units.Structural.Wide.sequentialize
#print axioms PWS.LKStar.Units.Structural.Wide.expansion_of_raw
#print axioms PWS.LKStar.Units.Structural.Wide.used_iff
#print axioms PWS.LKStar.Units.Structural.Wide.sequentialize_at
#print axioms PWS.LKStar.Units.Structural.Wide.sequentialize_all

-- LKStarUnitDWideImage
#print axioms PWS.LKStar.Units.Structural.Wide.check_extract
#print axioms PWS.LKStar.Units.Structural.Wide.recover
#print axioms PWS.LKStar.Units.Structural.Wide.test_iff_recovers
#print axioms PWS.LKStar.Units.Structural.Wide.Decodes.ready
#print axioms PWS.LKStar.Units.Structural.Wide.decode
#print axioms PWS.LKStar.Units.Structural.Wide.Decodes.matches
#print axioms PWS.LKStar.Units.Structural.Wide.realizes_iff
#print axioms PWS.LKStar.Units.Structural.Wide.reconstruction
#print axioms PWS.LKStar.Units.Structural.Wide.strong_image_iff

-- LKStarUnitDBridge
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.onto
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.include_concl
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.include_wf
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.include_proves
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.include_direct
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.include_realizes
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.narrow_image_iff
#print axioms PWS.LKStar.Units.Structural.Image.strong_image_iff
#print axioms PWS.LKStar.Units.Structural.Image.prune_strong
#print axioms PWS.LKStar.Units.Structural.Image.strong_proves
#print axioms PWS.LKStar.Units.Structural.Image.restore_core

-- LKStarUnitDTrim
#print axioms PWS.LKStar.Units.Structural.Image.trim_criterion

-- LKStarUnitDMatch
#print axioms PWS.LKStar.Units.Structural.Image.same_drawing
#print axioms PWS.LKStar.Units.Structural.Image.along_iso
#print axioms PWS.LKStar.Units.Structural.Image.matched_trace

-- LKStarUnitDImage
#print axioms PWS.LKStar.Units.Structural.Image.core_matching
#print axioms PWS.LKStar.Units.Structural.Image.core_iso_iff
#print axioms PWS.LKStar.Units.Structural.Image.strong_iso_iff
#print axioms PWS.LKStar.Units.Structural.Image.hit_iff
#print axioms PWS.LKStar.Units.Structural.Image.core_trimmed
#print axioms PWS.LKStar.Units.Structural.Image.necessary
#print axioms PWS.LKStar.Units.Structural.Image.sufficient
#print axioms PWS.LKStar.Units.Structural.Image.image_iff
#print axioms PWS.LKStar.Units.Structural.Image.weak_image_iff
#print axioms PWS.LKStar.Units.Structural.Image.full_iff_wide
#print axioms PWS.LKStar.Units.Structural.Image.full_image_iff

-- LKStarUnitDMFCode
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Step.ands
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.oldPath_ands
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.MFStep.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.MFPath.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Walk.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.roots_indep
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Route.exchange
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.swapK
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.enter_mixL
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.enter_mixR
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Code.interpret

-- LKStarUnitDMFRoot
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.pushed_concl

-- LKStarUnitDEliminate
#print axioms PWS.LKStar.Units.Structural.Image.single_wire
#print axioms PWS.LKStar.Units.Structural.Image.eliminate_weakened
#print axioms PWS.LKStar.Units.Structural.Image.eliminate_root
#print axioms PWS.LKStar.Units.Structural.Image.open_or_any
#print axioms PWS.LKStar.Units.Structural.Image.eliminate_tensor
#print axioms PWS.LKStar.Units.Structural.Image.eliminate_mixes

-- LKStarUnitDMixFree
#print axioms PWS.LKStar.Units.Structural.Image.wires_bound
#print axioms PWS.LKStar.Units.Structural.Image.colours
#print axioms PWS.LKStar.Units.Structural.Image.mixfree_iff
#print axioms PWS.LKStar.Units.Structural.Image.weak_image_mixfree_iff
#print axioms PWS.LKStar.Units.Structural.Image.full_weak_mixfree
#print axioms PWS.LKStar.Units.Structural.Image.full_image_mixfree_iff

-- LKStarUnitDExamples
#print axioms PWS.LKStar.Units.Structural.Image.weak_list_iff
#print axioms PWS.LKStar.Units.Structural.Image.full_list_iff
#print axioms PWS.LKStar.Units.Structural.Image.Examples.separation
#print axioms PWS.LKStar.Units.Structural.Image.Examples.fan_separation
#print axioms PWS.LKStar.Units.Structural.Image.Examples.two_proves
#print axioms PWS.LKStar.Units.Structural.Image.Examples.two_realizes
#print axioms PWS.LKStar.Units.Structural.Image.Examples.contracted_truth
#print axioms PWS.LKStar.Units.Structural.Image.Examples.doubled_needs_mix
#print axioms PWS.LKStar.Units.Structural.Image.Examples.erase_bottom
#print axioms PWS.LKStar.Units.Structural.Image.Examples.erase_truth

-- LKStarUnitDEmbed
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.provesG7
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.annalsG7
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.widen
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.proves_wide
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.annals_wide
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.proves_full
#print axioms PWS.LKStar.Units.Structural.Image.Narrow.annals_full

-- LKStarUnitDFreeSites
#print axioms PWS.LKStar.Units.Structural.FromFree.formula_sites
#print axioms PWS.LKStar.Units.Structural.FromFree.site_label
#print axioms PWS.LKStar.Units.Structural.FromFree.site_path
#print axioms PWS.LKStar.Units.Structural.FromFree.sites_adj
#print axioms PWS.LKStar.Units.Structural.FromFree.annals_iso_iff
#print axioms PWS.LKStar.Units.Structural.FromFree.allowed
#print axioms PWS.LKStar.Units.Structural.FromFree.hub
#print axioms PWS.LKStar.Units.Structural.FromFree.signed

-- LKStarUnitDFreeRules
#print axioms PWS.LKStar.Units.Structural.FromFree.map_mix

-- LKStarUnitDFreeW
#print axioms PWS.LKStar.Units.Structural.FromFree.weak_concl
#print axioms PWS.LKStar.Units.Structural.FromFree.weak_wf
#print axioms PWS.LKStar.Units.Structural.FromFree.weak_proves
#print axioms PWS.LKStar.Units.Structural.FromFree.weak_lax
#print axioms PWS.LKStar.Units.Structural.FromFree.weak_mixes
#print axioms PWS.LKStar.Units.Structural.FromFree.collected
#print axioms PWS.LKStar.Units.Structural.FromFree.gc_names
#print axioms PWS.LKStar.Units.Structural.FromFree.annals_weak

-- LKStarUnitDFreeF
#print axioms PWS.LKStar.Units.Structural.FromFree.full_concl
#print axioms PWS.LKStar.Units.Structural.FromFree.full_wf
#print axioms PWS.LKStar.Units.Structural.FromFree.full_proves
#print axioms PWS.LKStar.Units.Structural.FromFree.full_lax
#print axioms PWS.LKStar.Units.Structural.FromFree.full_mixes
#print axioms PWS.LKStar.Units.Structural.FromFree.ordinary
#print axioms PWS.LKStar.Units.Structural.FromFree.ofW_eq
#print axioms PWS.LKStar.Units.Structural.FromFree.full_lax_eq
#print axioms PWS.LKStar.Units.Structural.FromFree.annals_full

-- LKStarUnitDAgreement
#print axioms PWS.LKStar.Units.Structural.Weak.Full.direct_normalized
#print axioms PWS.LKStar.Units.Structural.Weak.Full.gc_at
#print axioms PWS.LKStar.Units.Structural.Weak.Full.collected_annals
#print axioms PWS.LKStar.Units.Structural.FromFree.collected_full
#print axioms PWS.LKStar.Units.Structural.Image.Examples.fullTwo_proves
#print axioms PWS.LKStar.Units.Structural.Image.Examples.contracted_full
