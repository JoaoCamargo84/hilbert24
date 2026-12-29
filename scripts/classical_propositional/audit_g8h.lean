import ProofsWithoutSyntax

-- G8h. All public theorems of the modules on Hughes's reduction, in import order.

-- LKStarHughesClique
#print axioms PWS.LKStar.Hughes.settles
#print axioms PWS.LKStar.Hughes.clique_meets
#print axioms PWS.LKStar.Hughes.clique_escapes
#print axioms PWS.LKStar.Hughes.choice_clique

-- LKStarHughesTarget
#print axioms PWS.LKStar.Hughes.raw_p4

-- LKStarHughesCoupling
#print axioms PWS.LKStar.Hughes.Linking.coupling_iso
#print axioms PWS.LKStar.Hughes.Coupling.signs
#print axioms PWS.LKStar.Hughes.Coupling.linking_iso
#print axioms PWS.LKStar.Hughes.Linking.linking_iso

-- LKStarHughesHub
#print axioms PWS.LKStar.Hughes.Linking.lifts_hub
#print axioms PWS.LKStar.Hughes.Linking.hub_greatest
#print axioms PWS.LKStar.Hughes.Linking.hub_eq_factors
#print axioms PWS.LKStar.Hughes.Linking.collects_unique
#print axioms PWS.LKStar.Hughes.Linking.collect_wf
#print axioms PWS.LKStar.Hughes.Linking.collects_from
#print axioms PWS.LKStar.Hughes.Linking.hub_well_defined
#print axioms PWS.LKStar.Hughes.Linking.Iso.core
#print axioms PWS.LKStar.Hughes.Linking.Iso.lax
#print axioms PWS.LKStar.Hughes.Linking.Iso.lifts
#print axioms PWS.LKStar.Hughes.Linking.keep_core
#print axioms PWS.LKStar.Hughes.Linking.core_self
#print axioms PWS.LKStar.Hughes.ofAnnals_iso
#print axioms PWS.LKStar.Hughes.ofAnnals_lifts
#print axioms PWS.LKStar.Hughes.ofAnnals_proof
#print axioms PWS.LKStar.Hughes.ofAnnals_result

-- LKStarHughesProject
#print axioms PWS.LKStar.Hughes.Linking.escape
#print axioms PWS.LKStar.Hughes.project_carry
#print axioms PWS.LKStar.Hughes.Linking.project_lax

-- LKStarHughesConjoin
#print axioms PWS.LKStar.Hughes.Linking.mix_core
#print axioms PWS.LKStar.Hughes.Linking.conjoin_lifts
#print axioms PWS.LKStar.Hughes.Linking.conjoin_lax
#print axioms PWS.LKStar.Hughes.Linking.conjoin_congr

-- LKStarHughesInsert
#print axioms PWS.LKStar.Hughes.Linking.graft_nice
#print axioms PWS.LKStar.Hughes.Linking.blend_lifts
#print axioms PWS.LKStar.Hughes.Linking.copy_lifts
#print axioms PWS.LKStar.Hughes.Linking.graft_lax

-- LKStarHughesRules
#print axioms PWS.LKStar.Hughes.Linking.insert_lax
#print axioms PWS.LKStar.Hughes.unpar_carry
#print axioms PWS.LKStar.Hughes.Linking.literal_lax
#print axioms PWS.LKStar.Hughes.Linking.reduceOr_lax
#print axioms PWS.LKStar.Hughes.Linking.reduceAnd_lax

-- LKStarHughesRename
#print axioms PWS.LKStar.Hughes.Linking.carry_renames
#print axioms PWS.LKStar.Hughes.Linking.project_renames
#print axioms PWS.LKStar.Hughes.Linking.opened_renames
#print axioms PWS.LKStar.Hughes.Linking.conjoin_match
#print axioms PWS.LKStar.Hughes.Linking.conjoin_renames
#print axioms PWS.LKStar.Hughes.Linking.graft_match
#print axioms PWS.LKStar.Hughes.Linking.insert_renames
#print axioms PWS.LKStar.Hughes.Linking.insert_congr
#print axioms PWS.LKStar.Hughes.Linking.literal_renames
#print axioms PWS.LKStar.Hughes.Linking.reduceOr_renames
#print axioms PWS.LKStar.Hughes.Linking.reduceAnd_renames

-- LKStarHughesState
#print axioms PWS.LKStar.Hughes.progress
#print axioms PWS.LKStar.Hughes.Cut.lax
#print axioms PWS.LKStar.Hughes.Collects.lax
#print axioms PWS.LKStar.Hughes.Step.lax
#print axioms PWS.LKStar.Hughes.Cut.ok
#print axioms PWS.LKStar.Hughes.Collects.ok
#print axioms PWS.LKStar.Hughes.Step.ok
#print axioms PWS.LKStar.Hughes.Cut.weight
#print axioms PWS.LKStar.Hughes.Collects.count
#print axioms PWS.LKStar.Hughes.reduction_terminates
#print axioms PWS.LKStar.Hughes.terminates
#print axioms PWS.LKStar.Hughes.normal_iff
#print axioms PWS.LKStar.Hughes.Run.sound
#print axioms PWS.LKStar.Hughes.maximal_run
#print axioms PWS.LKStar.Hughes.run_extends
#print axioms PWS.LKStar.Hughes.normalizes
#print axioms PWS.LKStar.Hughes.collect_run
#print axioms PWS.LKStar.Hughes.Late.outcome

-- LKStarHughesAlike
#print axioms PWS.LKStar.Hughes.Linking.core_renames
#print axioms PWS.LKStar.Hughes.Alike.cut
#print axioms PWS.LKStar.Hughes.Alike.reduce
#print axioms PWS.LKStar.Hughes.Alike.collect
#print axioms PWS.LKStar.Hughes.Alike.step
#print axioms PWS.LKStar.Hughes.Alike.run
#print axioms PWS.LKStar.Hughes.Alike.reduces
#print axioms PWS.LKStar.Hughes.Alike.outcome
#print axioms PWS.LKStar.Hughes.Alike.late

-- LKStarHughesEncode
#print axioms PWS.LKStar.Hughes.exists_clear
#print axioms PWS.LKStar.Hughes.Linking.encode_lifts
#print axioms PWS.LKStar.Hughes.Linking.encode_lax
#print axioms PWS.LKStar.Hughes.Linking.encode_fails
#print axioms PWS.LKStar.Hughes.Linking.encode_fails_right
#print axioms PWS.LKStar.Hughes.start_alike
#print axioms PWS.LKStar.Hughes.start_outcome
#print axioms PWS.LKStar.Hughes.start_late
#print axioms PWS.LKStar.Hughes.eliminate_iff
#print axioms PWS.LKStar.Hughes.eliminateLate_iff
#print axioms PWS.LKStar.Hughes.eliminate_congr
#print axioms PWS.LKStar.Hughes.eliminateLate_congr
#print axioms PWS.LKStar.Hughes.start_lax
#print axioms PWS.LKStar.Hughes.eliminate_total
#print axioms PWS.LKStar.Hughes.eliminate_sound
#print axioms PWS.LKStar.Hughes.encoding_proof

-- LKStarHughesCopies
#print axioms PWS.LKStar.Hughes.Linking.rest_congr
#print axioms PWS.LKStar.Hughes.Linking.rest_rest
#print axioms PWS.LKStar.Hughes.Linking.copies_core
#print axioms PWS.LKStar.Hughes.Linking.insert_halves

-- LKStarHughesLiteral
#print axioms PWS.LKStar.Hughes.Linking.literal_first
#print axioms PWS.LKStar.Hughes.Linking.literal_second
#print axioms PWS.LKStar.Hughes.Linking.reduct_core
#print axioms PWS.LKStar.Hughes.Linking.insert_lifts
#print axioms PWS.LKStar.Hughes.Linking.encode_keep
#print axioms PWS.LKStar.Hughes.Linking.Iso.core_over
#print axioms PWS.LKStar.Hughes.Linking.literal_congr
#print axioms PWS.LKStar.Hughes.Linking.reduct_congr
#print axioms PWS.LKStar.Hughes.literal_outcomes
#print axioms PWS.LKStar.Hughes.eliminate_literal

-- LKStarHughesSeparated
#print axioms PWS.LKStar.Hughes.signed_iso
#print axioms PWS.LKStar.Hughes.separated_ports
#print axioms PWS.LKStar.Hughes.separated_compose
#print axioms PWS.LKStar.Hughes.separated_compose_swap
#print axioms PWS.LKStar.Hughes.g8a_iff
#print axioms PWS.LKStar.Hughes.reduct_proof
#print axioms PWS.LKStar.Hughes.eliminate_two

-- LKStarHughesCount
#print axioms PWS.LKStar.Hughes.Linking.Iso.tally
#print axioms PWS.LKStar.Hughes.Linking.Iso.links
#print axioms PWS.LKStar.Hughes.Linking.Iso.border
#print axioms PWS.LKStar.Hughes.Linking.tally_first
#print axioms PWS.LKStar.Hughes.Linking.tally_second
#print axioms PWS.LKStar.Hughes.Linking.links_second
#print axioms PWS.LKStar.Hughes.Linking.links_first
#print axioms PWS.LKStar.Hughes.Linking.border_first
#print axioms PWS.LKStar.Hughes.Linking.border_second

-- LKStarHughesOrient
#print axioms PWS.LKStar.Hughes.Linking.plain_of_counts
#print axioms PWS.LKStar.Hughes.Linking.orient
#print axioms PWS.LKStar.Hughes.Linking.orient_iff

-- LKStarHughesCross
#print axioms PWS.LKStar.Hughes.Linking.residual_iff
#print axioms PWS.LKStar.Hughes.Linking.first_plain
#print axioms PWS.LKStar.Hughes.Linking.first_card
#print axioms PWS.LKStar.Hughes.Linking.first_extends
#print axioms PWS.LKStar.Hughes.Linking.crossed_iso
#print axioms PWS.LKStar.Hughes.Linking.crossed_iff
#print axioms PWS.LKStar.Hughes.Linking.first_agrees

-- LKStarHughesAgree
#print axioms PWS.LKStar.Hughes.spare_iff
#print axioms PWS.LKStar.Hughes.both_hit
#print axioms PWS.LKStar.Hughes.first_proof
#print axioms PWS.LKStar.Hughes.second_proof
#print axioms PWS.LKStar.Hughes.first_shared
#print axioms PWS.LKStar.Hughes.second_shared
#print axioms PWS.LKStar.Hughes.shared_iff
#print axioms PWS.LKStar.Hughes.agree_iff
#print axioms PWS.LKStar.Hughes.orientations_iff

-- LKStarHughesTiming
#print axioms PWS.LKStar.Hughes.Early.outcome
#print axioms PWS.LKStar.Hughes.early_total
#print axioms PWS.LKStar.Hughes.late_total
#print axioms PWS.LKStar.Hughes.Alike.early
#print axioms PWS.LKStar.Hughes.literal_late
#print axioms PWS.LKStar.Hughes.literal_early
#print axioms PWS.LKStar.Hughes.eliminateEarly_iff
#print axioms PWS.LKStar.Hughes.eliminateEarly_congr
#print axioms PWS.LKStar.Hughes.eliminateEarly_total
#print axioms PWS.LKStar.Hughes.eliminateLate_total
#print axioms PWS.LKStar.Hughes.eliminateLate_literal
#print axioms PWS.LKStar.Hughes.eliminateEarly_literal

-- LKStarHughesMissed
#print axioms PWS.LKStar.Hughes.Linking.missed_first
#print axioms PWS.LKStar.Hughes.Linking.missed_second
#print axioms PWS.LKStar.Hughes.missed_right
#print axioms PWS.LKStar.Hughes.missed_left

-- LKStarHughesCompare
#print axioms PWS.LKStar.Hughes.even_late
#print axioms PWS.LKStar.Hughes.even_early
#print axioms PWS.LKStar.Hughes.missed_right_late
#print axioms PWS.LKStar.Hughes.missed_left_late
#print axioms PWS.LKStar.Hughes.missed_early
#print axioms PWS.LKStar.Hughes.timing_iff
#print axioms PWS.LKStar.Hughes.g8a_right
#print axioms PWS.LKStar.Hughes.g8a_left
#print axioms PWS.LKStar.Hughes.g8a_neither
#print axioms PWS.LKStar.Hughes.shared_right
#print axioms PWS.LKStar.Hughes.shared_left
#print axioms PWS.LKStar.Hughes.shared_neither
#print axioms PWS.LKStar.Hughes.agreement
#print axioms PWS.LKStar.Hughes.early_agreement

-- LKStarHughesMixFree
#print axioms PWS.LKStar.Hughes.shut_paired
#print axioms PWS.LKStar.Hughes.un_holds
#print axioms PWS.LKStar.Hughes.and_holds
#print axioms PWS.LKStar.Hughes.mix_holds
#print axioms PWS.LKStar.Hughes.annotate_in
#print axioms PWS.LKStar.Hughes.paired_whole
#print axioms PWS.LKStar.Hughes.mixfree_whole
#print axioms PWS.LKStar.Hughes.mixfree_spare
#print axioms PWS.LKStar.Hughes.mixfree_agreement

-- LKStarHughesIterate
#print axioms PWS.LKStar.Hughes.Linking.graft_graft
#print axioms PWS.LKStar.Hughes.Linking.insertAt_congr
#print axioms PWS.LKStar.Hughes.Linking.fill_run
#print axioms PWS.LKStar.Hughes.Linking.fill_reaches
#print axioms PWS.LKStar.Hughes.Linking.insertion_iterates
#print axioms PWS.LKStar.Hughes.literal_iterates

-- LKStarHughesMeasure
#print axioms PWS.LKStar.Hughes.Cut.measure
#print axioms PWS.LKStar.Hughes.Collects.measure

-- LKStarHughesDrawing
#print axioms PWS.LKStar.Hughes.Linking.allowed_iff
#print axioms PWS.LKStar.Hughes.Linking.weak_hub
#print axioms PWS.LKStar.Hughes.Linking.weak_greatest
#print axioms PWS.LKStar.Hughes.Linking.draw_draws
#print axioms PWS.LKStar.Hughes.Linking.draw_hub
#print axioms PWS.LKStar.Hughes.Linking.derivation_draws
#print axioms PWS.LKStar.Hughes.Linking.derivation_hub

-- LKStarHughesExamples
#print axioms PWS.LKStar.Hughes.Examples.both_sizes
#print axioms PWS.LKStar.Hughes.Examples.missed_sizes
#print axioms PWS.LKStar.Hughes.Examples.mix_pair
#print axioms PWS.LKStar.Hughes.Examples.mix_pair_apart
#print axioms PWS.LKStar.Hughes.Examples.crossed
#print axioms PWS.LKStar.Hughes.Examples.crossed_pair
#print axioms PWS.LKStar.Hughes.Examples.unused_port
#print axioms PWS.LKStar.Hughes.Examples.unused_ports
#print axioms PWS.LKStar.Hughes.Examples.grid

-- LKStarHughesTable
#print axioms PWS.LKStar.Hughes.Linking.shows_iso
#print axioms PWS.LKStar.Hughes.Linking.Shows.literal
#print axioms PWS.LKStar.Hughes.Linking.Shows.reduceOr
#print axioms PWS.LKStar.Hughes.Linking.Shows.reduceAnd
#print axioms PWS.LKStar.Hughes.Cut.shows_literal
#print axioms PWS.LKStar.Hughes.Cut.shows_or
#print axioms PWS.LKStar.Hughes.Cut.shows_and
#print axioms PWS.LKStar.Hughes.Linking.fails_plain

-- LKStarHughesDelay
#print axioms PWS.LKStar.Hughes.Examples.delay
#print axioms PWS.LKStar.Hughes.Examples.delay_apart
#print axioms PWS.LKStar.Hughes.Examples.delay_mix

-- LKStarHughesLinear
#print axioms PWS.LKStar.Hughes.linear_shapes
#print axioms PWS.LKStar.Hughes.single_tokens
#print axioms PWS.LKStar.Hughes.single_or
#print axioms PWS.LKStar.Hughes.single_and

-- LKStarHughesRounds
#print axioms PWS.LKStar.Hughes.Early.rounds
#print axioms PWS.LKStar.Hughes.Linking.ShowsOn.core
#print axioms PWS.LKStar.Hughes.Linking.Shows.lifts
#print axioms PWS.LKStar.Hughes.Linking.Shows.encode
#print axioms PWS.LKStar.Hughes.Hub.start
#print axioms PWS.LKStar.Hughes.Hub.literal
#print axioms PWS.LKStar.Hughes.Hub.or
#print axioms PWS.LKStar.Hughes.Hub.and
#print axioms PWS.LKStar.Hughes.Hub.choose_literal
#print axioms PWS.LKStar.Hughes.Hub.choose_or
#print axioms PWS.LKStar.Hughes.Hub.choose_and
#print axioms PWS.LKStar.Hughes.Hub.result

-- LKStarHughesBlocks
#print axioms PWS.LKStar.Hughes.grouped_local
#print axioms PWS.LKStar.Hughes.Linking.Shows.strong

-- LKStarHughesContext
#print axioms PWS.LKStar.Hughes.Examples.early₆
#print axioms PWS.LKStar.Hughes.Examples.context
#print axioms PWS.LKStar.Hughes.Examples.context_apart
#print axioms PWS.LKStar.Hughes.Examples.context_mix
#print axioms PWS.LKStar.Hughes.Examples.delay_reduce

-- LKStarHughesTwice
#print axioms PWS.LKStar.Hughes.Examples.early₇
#print axioms PWS.LKStar.Hughes.Examples.twice

-- LKStarHughesSingle
#print axioms PWS.LKStar.Hughes.single_of_lone
#print axioms PWS.LKStar.Hughes.single_iff
#print axioms PWS.LKStar.Hughes.strong_lone

-- LKStarHughesInherit
#print axioms PWS.LKStar.Hughes.Cut.inherits
#print axioms PWS.LKStar.Hughes.Step.inherits
#print axioms PWS.LKStar.Hughes.Run.inherits
#print axioms PWS.LKStar.Hughes.large_lone

-- LKStarHughesCopycat
#print axioms PWS.LKStar.Hughes.copycat_net

-- LKStarHughesEvery
#print axioms PWS.LKStar.Hughes.tied_outcome
#print axioms PWS.LKStar.Hughes.Every.same_apart
#print axioms PWS.LKStar.Hughes.Every.user_apart
#print axioms PWS.LKStar.Hughes.compound_apart
#print axioms PWS.LKStar.Hughes.early_literal
#print axioms PWS.LKStar.Hughes.early_agrees_iff

-- LKStarHughesNames
#print axioms PWS.LKStar.Hughes.linear_names

-- LKStarHughesThread
#print axioms PWS.LKStar.Hughes.view_reads
#print axioms PWS.LKStar.Hughes.large_joined
#print axioms PWS.LKStar.Hughes.Joined.shows

-- LKStarHughesFull
#print axioms PWS.LKStar.Hughes.full_calculate

-- LKStarHughesCoded
#print axioms PWS.LKStar.Hughes.Eval.same_assemble

-- LKStarHughesPrune
#print axioms PWS.LKStar.Hughes.Eval.prune_spec
#print axioms PWS.LKStar.Hughes.Eval.shows_hub

-- LKStarHughesMoves
#print axioms PWS.LKStar.Hughes.Eval.same_compound
#print axioms PWS.LKStar.Hughes.Eval.same_literal
#print axioms PWS.LKStar.Hughes.Eval.same_join

-- LKStarHughesSearch
#print axioms PWS.LKStar.Hughes.Eval.On.step
#print axioms PWS.LKStar.Hughes.Eval.On.back
#print axioms PWS.LKStar.Hughes.Eval.early_complete
#print axioms PWS.LKStar.Hughes.Eval.late_complete
#print axioms PWS.LKStar.Hughes.Eval.early_sound
#print axioms PWS.LKStar.Hughes.Eval.late_sound
#print axioms PWS.LKStar.Hughes.Eval.start_on
#print axioms PWS.LKStar.Hughes.Eval.all_early
#print axioms PWS.LKStar.Hughes.Eval.all_late

-- LKStarHughesDerive
#print axioms PWS.LKStar.Hughes.Eval.draws_table
#print axioms PWS.LKStar.Hughes.Eval.named_table
#print axioms PWS.LKStar.Hughes.Eval.strong_shows

-- LKStarHughesCheck
#print axioms PWS.LKStar.Hughes.Eval.check_spec

-- LKStarHughesCompose
#print axioms PWS.LKStar.Hughes.Eval.Joined_travel
#print axioms PWS.LKStar.Hughes.Eval.lone_spec
#print axioms PWS.LKStar.Hughes.Eval.single_result

-- LKStarHughesFew
#print axioms PWS.LKStar.Hughes.few_result
#print axioms PWS.LKStar.Hughes.Rigid.shows

-- LKStarHughesRigid
#print axioms PWS.LKStar.Hughes.Eval.rigid_spec
#print axioms PWS.LKStar.Hughes.Eval.scarce_result

-- LKStarHughesTwin
#print axioms PWS.LKStar.Hughes.Eval.twin_iff

-- LKStarHughesVerdict
#print axioms PWS.LKStar.Hughes.Eval.Scene.early
#print axioms PWS.LKStar.Hughes.Eval.Scene.late
#print axioms PWS.LKStar.Hughes.Eval.Scene.large
#print axioms PWS.LKStar.Hughes.Eval.setting_spec
#print axioms PWS.LKStar.Hughes.Eval.outcome_spec
#print axioms PWS.LKStar.Hughes.Trial.verdict_spec
#print axioms PWS.LKStar.Hughes.Trial.agree
#print axioms PWS.LKStar.Hughes.Trial.partly
#print axioms PWS.LKStar.Hughes.Trial.apart

-- LKStarHughesListed
#print axioms PWS.LKStar.Hughes.Eval.splits_spec
#print axioms PWS.LKStar.Hughes.Eval.pieces_spec
#print axioms PWS.LKStar.Hughes.Eval.mixes_spec
#print axioms PWS.LKStar.Hughes.Eval.survey_spec
#print axioms PWS.LKStar.Hughes.Eval.Scene.early_lists
#print axioms PWS.LKStar.Hughes.Eval.Scene.early_mem
#print axioms PWS.LKStar.Hughes.Eval.Scene.late_lists
#print axioms PWS.LKStar.Hughes.Eval.Scene.large_lists
#print axioms PWS.LKStar.Hughes.Trial.early_lists
#print axioms PWS.LKStar.Hughes.Trial.late_lists

-- LKStarHughesNamed
#print axioms PWS.LKStar.Hughes.Examples.identity_cut
#print axioms PWS.LKStar.Hughes.Examples.context_lists
#print axioms PWS.LKStar.Hughes.Examples.twice_lists

-- LKStarHughesTally
#print axioms PWS.LKStar.Hughes.Eval.tally_spec

-- LKStarHughesHalf0
#print axioms PWS.LKStar.Hughes.Sample.listed_tally

-- LKStarHughesHalf1
#print axioms PWS.LKStar.Hughes.Sample.mirrored_tally

-- LKStarHughesCounts
#print axioms PWS.LKStar.Hughes.Sample.sample_counts
#print axioms PWS.LKStar.Hughes.Sample.sample_one

-- LKStarHughesPacks
#print axioms PWS.LKStar.Hughes.Eval.packs_spec

-- LKStarHughesEdges
#print axioms PWS.LKStar.Hughes.edges_all
#print axioms PWS.LKStar.Hughes.edges_two

-- LKStarHughesFills
#print axioms PWS.LKStar.Hughes.Eval.draft_fits
#print axioms PWS.LKStar.Hughes.Eval.fills_spec
#print axioms PWS.LKStar.Hughes.Eval.clash_spec

-- LKStarHughesOptions
#print axioms PWS.LKStar.Hughes.Eval.tabs_spec
#print axioms PWS.LKStar.Hughes.Eval.options_spec

-- LKStarHughesFit
#print axioms PWS.LKStar.Hughes.Eval.fits_iff
#print axioms PWS.LKStar.Hughes.Eval.covered_spec
#print axioms PWS.LKStar.Hughes.Eval.differ_spec

-- LKStarHughesCover0
#print axioms PWS.LKStar.Hughes.Sample.whole_first
#print axioms PWS.LKStar.Hughes.Sample.tidy_small

-- LKStarHughesCover1
#print axioms PWS.LKStar.Hughes.Sample.whole_second
#print axioms PWS.LKStar.Hughes.Sample.whole_equal
#print axioms PWS.LKStar.Hughes.Sample.whole_rest
#print axioms PWS.LKStar.Hughes.Sample.tidy_large

-- LKStarHughesRenamed
#print axioms PWS.LKStar.Hughes.view_renames
#print axioms PWS.LKStar.Hughes.large_turned
#print axioms PWS.LKStar.Hughes.start_turned
#print axioms PWS.LKStar.Hughes.early_renames
#print axioms PWS.LKStar.Hughes.early_turned
#print axioms PWS.LKStar.Hughes.results_turned

-- LKStarHughesExact
#print axioms PWS.LKStar.Hughes.Sample.sample_complete
#print axioms PWS.LKStar.Hughes.Sample.sample_small
#print axioms PWS.LKStar.Hughes.Sample.sample_apart
#print axioms PWS.LKStar.Hughes.Sample.small_single
#print axioms PWS.LKStar.Hughes.Sample.small_verdict
#print axioms PWS.LKStar.Hughes.Sample.small_three

-- LKStarHughesExchange
#print axioms PWS.LKStar.Hughes.Mirrored.carry
#print axioms PWS.LKStar.Hughes.Linking.carry_moves
#print axioms PWS.LKStar.Hughes.Linking.project_reflect
#print axioms PWS.LKStar.Hughes.Linking.project_same
#print axioms PWS.LKStar.Hughes.Linking.opened_reflect
#print axioms PWS.LKStar.Hughes.Linking.conjoin_exchange
#print axioms PWS.LKStar.Hughes.Linking.insert_moves
#print axioms PWS.LKStar.Hughes.Linking.literal_exchange
#print axioms PWS.LKStar.Hughes.Linking.compound_exchange
#print axioms PWS.LKStar.Hughes.Mirror.cut
#print axioms PWS.LKStar.Hughes.Mirror.reduce
#print axioms PWS.LKStar.Hughes.Mirror.collect
#print axioms PWS.LKStar.Hughes.Mirror.step
#print axioms PWS.LKStar.Hughes.Mirror.eager
#print axioms PWS.LKStar.Hughes.Mirror.runs
#print axioms PWS.LKStar.Hughes.Mirror.outcome
#print axioms PWS.LKStar.Hughes.Mirror.early
#print axioms PWS.LKStar.Hughes.Mirror.late
#print axioms PWS.LKStar.Hughes.start_mirror
#print axioms PWS.LKStar.Hughes.eliminate_exchange
#print axioms PWS.LKStar.Hughes.early_exchange
#print axioms PWS.LKStar.Hughes.late_exchange
#print axioms PWS.LKStar.Hughes.reduce_exchange
