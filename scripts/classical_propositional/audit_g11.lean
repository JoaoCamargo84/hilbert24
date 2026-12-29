import ProofsWithoutSyntax

/-! Audit of the theorems of G11. Only `propext`, `Classical.choice` and `Quot.sound` may
appear. -/

-- LKStarG11ActInvariant
#print axioms PWS.LKStar.Syn.Need.Act.rot
#print axioms PWS.LKStar.Syn.Need.Act.rule
#print axioms PWS.LKStar.Syn.Need.Act.invariant

-- LKStarG11AndMark
#print axioms PWS.LKStar.Syn.Need.AndMark.inv
#print axioms PWS.LKStar.Syn.Need.AndMark.laws

-- LKStarG11AndMarkNeed
#print axioms PWS.LKStar.Syn.Need.AndMark.m2andL_needed
#print axioms PWS.LKStar.Syn.Need.AndMark.m2andR_needed

-- LKStarG11Barrier
#print axioms PWS.LKStar.Syn.Need.Barrier.inv

-- LKStarG11BarrierNeed
#print axioms PWS.LKStar.Syn.Need.Barrier.rot
#print axioms PWS.LKStar.Syn.Need.Barrier.rule
#print axioms PWS.LKStar.Syn.Need.Barrier.invariant
#print axioms PWS.LKStar.Syn.Need.Barrier.wun_ctr_needed

-- LKStarG11Check
#print axioms PWS.LKStar.Syn.Need.Check.good_spec
#print axioms PWS.LKStar.Syn.Need.Check.travel_all
#print axioms PWS.LKStar.Syn.Need.Check.travel_norm
#print axioms PWS.LKStar.Syn.Need.Check.same_spec

-- LKStarG11Clear
#print axioms PWS.LKStar.Weak.Marked.Slim.push_all
#print axioms PWS.LKStar.Weak.Marked.Slim.walk_hat
#print axioms PWS.LKStar.Weak.Marked.Slim.clear

-- LKStarG11ColourInvariant
#print axioms PWS.LKStar.Syn.Need.Col.rot
#print axioms PWS.LKStar.Syn.Need.Col.rule
#print axioms PWS.LKStar.Syn.Need.Col.invariant

-- LKStarG11ColourSide
#print axioms PWS.LKStar.Syn.Need.Col.needed_single

-- LKStarG11Core
#print axioms PWS.LKStar.Syn.core_length
#print axioms PWS.LKStar.Syn.fam_subset
#print axioms PWS.LKStar.Syn.lrule_edge
#print axioms PWS.LKStar.Syn.fam_free_presents
#print axioms PWS.LKStar.Syn.m3_redundant
#print axioms PWS.LKStar.Syn.m6R_redundant
#print axioms PWS.LKStar.Syn.m6L_redundant

-- LKStarG11Direct
#print axioms PWS.LKStar.Syn.Need.Direct.ands
#print axioms PWS.LKStar.Syn.Need.Direct.drop_needed
#print axioms PWS.LKStar.Syn.Need.Direct.order
#print axioms PWS.LKStar.Syn.Need.Direct.ww_needed
#print axioms PWS.LKStar.Syn.Need.Direct.beside
#print axioms PWS.LKStar.Syn.Need.Direct.wandL_needed
#print axioms PWS.LKStar.Syn.Need.Direct.wandR_needed

-- LKStarG11Gone
#print axioms PWS.LKStar.Weak.Marked.Slim.expose

-- LKStarG11Hat
#print axioms PWS.LKStar.Weak.Marked.Slim.hat_readdress

-- LKStarG11Live
#print axioms PWS.LKStar.Weak.Marked.Slim.push_live

-- LKStarG11LiveMark
#print axioms PWS.LKStar.Syn.Need.LiveMark.invariant
#print axioms PWS.LKStar.Syn.Need.LiveMark.m3_needed_of
#print axioms PWS.LKStar.Syn.Need.small_irredundant

-- LKStarG11Mirror
#print axioms PWS.LKStar.Syn.FreePresents.replace
#print axioms PWS.LKStar.Syn.mirror_length
#print axioms PWS.LKStar.Syn.mirror_subset
#print axioms PWS.LKStar.Syn.mirror_free_presents
#print axioms PWS.LKStar.Syn.o2b_redundant
#print axioms PWS.LKStar.Syn.o3d_redundant

-- LKStarG11Models
#print axioms PWS.LKStar.Syn.Need.Act.needed
#print axioms PWS.LKStar.Syn.Need.Act.needed_single
#print axioms PWS.LKStar.Syn.Need.Act.o2_needed
#print axioms PWS.LKStar.Syn.Need.Act.o3a_needed
#print axioms PWS.LKStar.Syn.Need.Act.o3b_needed
#print axioms PWS.LKStar.Syn.Need.Act.o3cd_needed
#print axioms PWS.LKStar.Syn.Need.Act.m2un_or2_needed
#print axioms PWS.LKStar.Syn.Need.Act.m2un_ctr_needed
#print axioms PWS.LKStar.Syn.Need.Act.m2and_needed
#print axioms PWS.LKStar.Syn.Need.Act.flip_needed
#print axioms PWS.LKStar.Syn.Need.Act.right_needed
#print axioms PWS.LKStar.Syn.Need.Act.left_needed

-- LKStarG11Near
#print axioms PWS.LKStar.Weak.Marked.Small.near_exch

-- LKStarG11NoM3
#print axioms PWS.LKStar.Weak.Marked.Slim.sim
#print axioms PWS.LKStar.Weak.Marked.Slim.hat_walk

-- LKStarG11NoM6
#print axioms PWS.LKStar.Weak.Marked.Slim.stack_m6
#print axioms PWS.LKStar.Weak.Marked.Slim.copies_m6
#print axioms PWS.LKStar.Weak.Marked.Slim.global_m6
#print axioms PWS.LKStar.Weak.Marked.Slim.walk_m6
#print axioms PWS.LKStar.Weak.Marked.Slim.open_or
#print axioms PWS.LKStar.Weak.Marked.Slim.walk_of_iso
#print axioms PWS.LKStar.Weak.Marked.Slim.walk_of_iso'

-- LKStarG11OrWeak
#print axioms PWS.LKStar.Syn.Need.OrWeak.inv
#print axioms PWS.LKStar.Syn.Need.OrWeak.invariant
#print axioms PWS.LKStar.Syn.Need.OrWeak.wun_or2_needed

-- LKStarG11Push
#print axioms PWS.LKStar.Weak.Marked.Small.push
#print axioms PWS.LKStar.Weak.Marked.Small.near_hat
#print axioms PWS.LKStar.Weak.Marked.Small.near_of_walk

-- LKStarG11RawFamily
#print axioms PWS.LKStar.Weak.Full.Val.presents_of
#print axioms PWS.LKStar.Weak.Full.Val.free_presents
#print axioms PWS.LKStar.Weak.Full.Val.wide_presents
#print axioms PWS.LKStar.Weak.Full.Val.peak_left
#print axioms PWS.LKStar.Weak.Full.Val.peak_right
#print axioms PWS.LKStar.Weak.Full.Val.peak_right'
#print axioms PWS.LKStar.Weak.Full.Val.peak_left'
#print axioms PWS.LKStar.Weak.Full.Val.wipe_either

-- LKStarG11RawFixed
#print axioms PWS.LKStar.Weak.Full.Val.ev_uu
#print axioms PWS.LKStar.Weak.Full.Val.ev_mixL
#print axioms PWS.LKStar.Weak.Full.Val.ev_mixComm
#print axioms PWS.LKStar.Weak.Full.Val.ev_mixR
#print axioms PWS.LKStar.Weak.Full.Val.ev_andL
#print axioms PWS.LKStar.Weak.Full.Val.ev_andR
#print axioms PWS.LKStar.Weak.Full.Val.ev_aa00
#print axioms PWS.LKStar.Weak.Full.Val.ev_aa01
#print axioms PWS.LKStar.Weak.Full.Val.ev_aa10
#print axioms PWS.LKStar.Weak.Full.Val.ev_aa11
#print axioms PWS.LKStar.Weak.Full.Val.ev_ma00
#print axioms PWS.LKStar.Weak.Full.Val.ev_ma01
#print axioms PWS.LKStar.Weak.Full.Val.ev_ma10
#print axioms PWS.LKStar.Weak.Full.Val.ev_ma11
#print axioms PWS.LKStar.Weak.Full.Val.ev_ctrComm
#print axioms PWS.LKStar.Weak.Full.Val.ev_ctrAssoc
#print axioms PWS.LKStar.Weak.Full.Val.ev_rotation
#print axioms PWS.LKStar.Weak.Full.Val.ev_o2
#print axioms PWS.LKStar.Weak.Full.Val.ev_o4
#print axioms PWS.LKStar.Weak.Full.Val.ev_garbage
#print axioms PWS.LKStar.Weak.Full.Val.ev_eConj
#print axioms PWS.LKStar.Weak.Full.Val.ev_eDisj
#print axioms PWS.LKStar.Weak.Full.Val.ev_d

-- LKStarG11RawKeep
#print axioms PWS.LKStar.Weak.Full.Val.keep_unitL
#print axioms PWS.LKStar.Weak.Full.Val.keep_unitR
#print axioms PWS.LKStar.Weak.Full.Val.keep_wipeT
#print axioms PWS.LKStar.Weak.Full.Val.keep_wipeF
#print axioms PWS.LKStar.Weak.Full.Val.keep_delT
#print axioms PWS.LKStar.Weak.Full.Val.keep_delF

-- LKStarG11RawNeed
#print axioms PWS.LKStar.Syn.mixlessRaw_eq
#print axioms PWS.LKStar.Syn.rawFamily_eq
#print axioms PWS.LKStar.Weak.Full.Val.path_ev
#print axioms PWS.LKStar.Weak.Full.Val.path_plain
#print axioms PWS.LKStar.Weak.Full.Val.not_presents

-- LKStarG11RawPairs
#print axioms PWS.LKStar.Weak.Full.Val.raw_exch_needed
#print axioms PWS.LKStar.Weak.Full.Val.raw_del_needed
#print axioms PWS.LKStar.Weak.Full.Val.raw_plain
#print axioms PWS.LKStar.Weak.Full.Val.raw_wipe_or
#print axioms PWS.LKStar.Weak.Full.Val.raw_star_or

-- LKStarG11RawSlim
#print axioms PWS.LKStar.Syn.slim_length
#print axioms PWS.LKStar.Syn.slim_free
#print axioms PWS.LKStar.Syn.slim_wide
#print axioms PWS.LKStar.Syn.RawPresents.mono
#print axioms PWS.LKStar.Syn.slim_presents
#print axioms PWS.LKStar.Syn.slim_irredundant
#print axioms PWS.LKStar.Syn.raw_answer
#print axioms PWS.LKStar.Syn.family_answer

-- LKStarG11RawSwap
#print axioms PWS.LKStar.Weak.Full.Val.ev_moved
#print axioms PWS.LKStar.Weak.Full.Val.ev_iff_ends
#print axioms PWS.LKStar.Weak.Full.Val.ev_swap
#print axioms PWS.LKStar.Weak.Full.Val.keep_exchT
#print axioms PWS.LKStar.Weak.Full.Val.keep_exchF

-- LKStarG11Sem
#print axioms PWS.LKStar.Syn.Need.mixless_names
#print axioms PWS.LKStar.Syn.Need.needed_of
#print axioms PWS.LKStar.Syn.Need.needed_one

-- LKStarG11SideMark
#print axioms PWS.LKStar.Syn.Need.SideMark.inv
#print axioms PWS.LKStar.Syn.Need.SideMark.laws

-- LKStarG11SideMarkNeed
#print axioms PWS.LKStar.Syn.Need.SideMark.m2side_or2_needed
#print axioms PWS.LKStar.Syn.Need.SideMark.m2side_ctr_needed

-- LKStarG11Small
#print axioms PWS.LKStar.Weak.Marked.Small.Walk.sound

-- LKStarG11SmallCanon
#print axioms PWS.LKStar.Weak.Marked.Small.walk_conj
#print axioms PWS.LKStar.Weak.Marked.Small.literal_normal
#print axioms PWS.LKStar.Weak.Marked.Small.walk_literals
#print axioms PWS.LKStar.Weak.Marked.Small.open_or
#print axioms PWS.LKStar.Weak.Marked.Small.walk_of_iso

-- LKStarG11SmallFamily
#print axioms PWS.LKStar.Syn.not_redundant_iff
#print axioms PWS.LKStar.Syn.Needed.mono
#print axioms PWS.LKStar.Syn.small_length
#print axioms PWS.LKStar.Syn.small_subset
#print axioms PWS.LKStar.Syn.srule_edge
#print axioms PWS.LKStar.Syn.FreePresents.mono
#print axioms PWS.LKStar.Syn.small_free_presents
#print axioms PWS.LKStar.Syn.spare_length
#print axioms PWS.LKStar.Syn.spare_redundant

-- LKStarG11Stack
#print axioms PWS.LKStar.Weak.Marked.Slim.supply

-- LKStarG11TopCanon
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.local_prune
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.collect
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.hubIso_iff_fEq
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.star_free_complete
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.annalsIso_iff_star_free

-- LKStarG11TopFamily
#print axioms PWS.LKStar.Units.Structural.Syn.Top.linear_length
#print axioms PWS.LKStar.Units.Structural.Syn.Top.linear_linear
#print axioms PWS.LKStar.Units.Structural.Syn.Top.linear_starFree
#print axioms PWS.LKStar.Units.Structural.Syn.Top.linear_bounded
#print axioms PWS.LKStar.Units.Structural.Syn.Top.linear_rule
#print axioms PWS.LKStar.Units.Structural.Syn.Top.rule_root
#print axioms PWS.LKStar.Units.Structural.Syn.Top.linear_sound
#print axioms PWS.LKStar.Units.Structural.Syn.Top.linear_presents
#print axioms PWS.LKStar.Units.Structural.Syn.Top.mixless_length
#print axioms PWS.LKStar.Units.Structural.Syn.Top.mixless_linear
#print axioms PWS.LKStar.Units.Structural.Syn.Top.mixless_starFree
#print axioms PWS.LKStar.Units.Structural.Syn.Top.mixless_bounded
#print axioms PWS.LKStar.Units.Structural.Syn.Top.mixless_step
#print axioms PWS.LKStar.Units.Structural.Syn.Top.mixless_sound
#print axioms PWS.LKStar.Units.Structural.Syn.Top.mixless_presents
#print axioms PWS.LKStar.Units.Structural.Syn.Top.mixless_free_presents
#print axioms PWS.LKStar.Units.Structural.Syn.Top.wide_answer
#print axioms PWS.LKStar.Units.Structural.Syn.Top.wide_instance

-- LKStarG11TopMF
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.law_exchange
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.law_swap
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.law_absorb
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.law_absorbT
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.GStep.law
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.Walk.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.Route.exchange
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.swapK
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.Route.absorb
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.Route.absorbT

-- LKStarG11TopMFCanon
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.fstep_sim
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.reserve
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.simulate
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.withRoot
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.walk_conj
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.literal_normal
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.walk_literals
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.open_or
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.walk_of_iso

-- LKStarG11TopMFSim
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.rotation_sim
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.FreeMF.rule_sim

-- LKStarG11TopRule
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.law_m6R
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.law_m6L
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.FRule.law
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.FStep.law
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.FEq.sound

-- LKStarG11TopSlide
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Free.leaf_slide

-- LKStarG11Turn
#print axioms PWS.LKStar.Weak.Marked.Small.turn
#print axioms PWS.LKStar.Weak.Marked.Small.swap
#print axioms PWS.LKStar.Weak.Marked.Small.exchange

-- LKStarG11UnitCheck
#print axioms PWS.LKStar.Units.Structural.Syn.Need.Check.good_spec
#print axioms PWS.LKStar.Units.Structural.Syn.Need.Check.travel_all
#print axioms PWS.LKStar.Units.Structural.Syn.Need.Check.travel_norm
#print axioms PWS.LKStar.Units.Structural.Syn.Need.Check.same_spec

-- LKStarG11UnitFamily
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.presents_of
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.family_presents
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.peak_left
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.peak_right
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.peak_right'
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.peak_left'
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.wipe_either

-- LKStarG11UnitFixed
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_uu
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_mixL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_mixComm
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_mixR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_andL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_andR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_aa00
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_aa01
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_aa10
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_aa11
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_ma00
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_ma01
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_ma10
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_ma11
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_ctrComm
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_ctrAssoc
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_rotation
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_o2
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_o4
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_eConj
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_eDisj
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_d
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_local

-- LKStarG11UnitKeep
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_unitL
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_unitR
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_wipeT
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_wipeF
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_delT
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_delF
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_oneT
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_oneF

-- LKStarG11UnitNeed
#print axioms PWS.LKStar.Units.Structural.Syn.rawFamily_eq
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.path_ev
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.path_plain
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.not_presents

-- LKStarG11UnitPairs
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.raw_exch_needed
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.raw_del_needed
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.raw_one_needed
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.raw_plain
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.raw_wipe_or
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.raw_star_or

-- LKStarG11UnitSlim
#print axioms PWS.LKStar.Units.Structural.Syn.slim_length
#print axioms PWS.LKStar.Units.Structural.Syn.slim_free
#print axioms PWS.LKStar.Units.Structural.Syn.slim_wide
#print axioms PWS.LKStar.Units.Structural.Syn.RawPresents.mono
#print axioms PWS.LKStar.Units.Structural.Syn.slim_presents
#print axioms PWS.LKStar.Units.Structural.Syn.slim_irredundant
#print axioms PWS.LKStar.Units.Structural.Syn.raw_answer

-- LKStarG11UnitSwap
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_moved
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_iff_ends
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.ev_swap
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_exchT
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Val.keep_exchF

-- LKStarG11WeakMark
#print axioms PWS.LKStar.Syn.Need.WeakMark.inv
#print axioms PWS.LKStar.Syn.Need.WeakMark.laws
#print axioms PWS.LKStar.Syn.Need.WeakMark.m2wk_needed
