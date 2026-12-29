import ProofsWithoutSyntax

-- G8g. All public theorems of the derivation modules, in import order.

-- LKStarDerivationPhase
#print axioms PWS.LKStar.Derivation.typed_unique
#print axioms PWS.LKStar.Derivation.Cutoff.free
#print axioms PWS.LKStar.Derivation.Cutoff.progress
#print axioms PWS.LKStar.Derivation.cutoff_total
#print axioms PWS.LKStar.Derivation.cutoff_rows
#print axioms PWS.LKStar.Derivation.Cutoff.change
#print axioms PWS.LKStar.Derivation.cutoff_congr
#print axioms PWS.LKStar.Derivation.cutoff_iff_run

-- LKStarDerivationPlace
#print axioms PWS.LKStar.Derivation.places_length
#print axioms PWS.LKStar.Derivation.places_nodup
#print axioms PWS.LKStar.Derivation.ready_above
#print axioms PWS.LKStar.Derivation.some_ready
#print axioms PWS.LKStar.Derivation.Ready.apart

-- LKStarDerivationAct
#print axioms PWS.LKStar.Derivation.Act.context
#print axioms PWS.LKStar.Derivation.Act.typed
#print axioms PWS.LKStar.Derivation.Act.progress
#print axioms PWS.LKStar.Derivation.Act.tags
#print axioms PWS.LKStar.Derivation.Act.places
#print axioms PWS.LKStar.Derivation.Act.kept
#print axioms PWS.LKStar.Derivation.Act.ready
#print axioms PWS.LKStar.Derivation.Ready.act
#print axioms PWS.LKStar.Derivation.act_iff_ready
#print axioms PWS.LKStar.Derivation.Act.diamond
#print axioms PWS.LKStar.Derivation.Act.exchange

-- LKStarDerivationSchedule
#print axioms PWS.LKStar.Derivation.Program.typed
#print axioms PWS.LKStar.Derivation.Program.walk
#print axioms PWS.LKStar.Derivation.Program.progress
#print axioms PWS.LKStar.Derivation.Program.places
#print axioms PWS.LKStar.Derivation.legal_iff_extension
#print axioms PWS.LKStar.Derivation.legal_cons
#print axioms PWS.LKStar.Derivation.legal_step
#print axioms PWS.LKStar.Derivation.Program.legal
#print axioms PWS.LKStar.Derivation.Legal.program
#print axioms PWS.LKStar.Derivation.schedules
#print axioms PWS.LKStar.Derivation.some_legal
#print axioms PWS.LKStar.Derivation.partial_schedules
#print axioms PWS.LKStar.Derivation.Program.extend
#print axioms PWS.LKStar.Derivation.Program.count
#print axioms PWS.LKStar.Derivation.termination
#print axioms PWS.LKStar.Derivation.stuck_free
#print axioms PWS.LKStar.Derivation.maximal_phases
#print axioms PWS.LKStar.Derivation.normalization

-- LKStarDerivationNorm
#print axioms PWS.LKStar.Derivation.Norm.free
#print axioms PWS.LKStar.Derivation.Norm.same
#print axioms PWS.LKStar.Derivation.Norm.idle
#print axioms PWS.LKStar.Derivation.Act.norm
#print axioms PWS.LKStar.Derivation.Norm.first
#print axioms PWS.LKStar.Derivation.Program.norm
#print axioms PWS.LKStar.Derivation.Norm.program
#print axioms PWS.LKStar.Derivation.runs_iff
#print axioms PWS.LKStar.Derivation.schedule_independence
#print axioms PWS.LKStar.Derivation.norm_total
#print axioms PWS.LKStar.Derivation.norm_iff

-- LKStarDerivationListing
#print axioms PWS.LKStar.Derivation.round_moves
#print axioms PWS.LKStar.Derivation.run_moves
#print axioms PWS.LKStar.Derivation.calculate_moves
#print axioms PWS.LKStar.Derivation.calculate_act

-- LKStarDerivationFigure
#print axioms PWS.LKStar.Derivation.Figure.read_iso
#print axioms PWS.LKStar.Derivation.Figure.safe_lifts
#print axioms PWS.LKStar.Derivation.Figure.safe_greatest
#print axioms PWS.LKStar.Derivation.Figure.core_iff

-- LKStarDerivationCut
#print axioms PWS.LKStar.Derivation.cutoff_reduce

-- LKStarDerivationTrace
#print axioms PWS.LKStar.Derivation.Drawn.iso
#print axioms PWS.LKStar.Derivation.Drawn.map
#print axioms PWS.LKStar.Derivation.Drawn.change
#print axioms PWS.LKStar.Derivation.view_drawn

-- LKStarDerivationRules
#print axioms PWS.LKStar.Derivation.drawn_link
#print axioms PWS.LKStar.Derivation.Drawn.ex
#print axioms PWS.LKStar.Derivation.Drawn.wk
#print axioms PWS.LKStar.Derivation.Drawn.par
#print axioms PWS.LKStar.Derivation.Drawn.ctr
#print axioms PWS.LKStar.Derivation.Drawn.glue
#print axioms PWS.LKStar.Derivation.Drawn.mix
#print axioms PWS.LKStar.Derivation.Drawn.fuse

-- LKStarDerivationCore
#print axioms PWS.LKStar.Derivation.Named.lifts
#print axioms PWS.LKStar.Derivation.Drawn.core
#print axioms PWS.LKStar.Derivation.spin_keep
#print axioms PWS.LKStar.Derivation.Drawn.tensor
#print axioms PWS.LKStar.Derivation.Drawn.whole

-- LKStarDerivationShown
#print axioms PWS.LKStar.Derivation.shown_print
#print axioms PWS.LKStar.Derivation.shown_total
#print axioms PWS.LKStar.Derivation.Shown.unique
#print axioms PWS.LKStar.Derivation.shown_iff
#print axioms PWS.LKStar.Derivation.shown_equations
#print axioms PWS.LKStar.Derivation.shown_ax
#print axioms PWS.LKStar.Derivation.Shown.ex
#print axioms PWS.LKStar.Derivation.Shown.wk
#print axioms PWS.LKStar.Derivation.Shown.par
#print axioms PWS.LKStar.Derivation.Shown.ctr
#print axioms PWS.LKStar.Derivation.Shown.mix
#print axioms PWS.LKStar.Derivation.Shown.tensor
#print axioms PWS.LKStar.Derivation.Shown.whole

-- LKStarDerivationValue
#print axioms PWS.LKStar.Derivation.cut_shown
#print axioms PWS.LKStar.Derivation.coded
#print axioms PWS.LKStar.Derivation.cut_reduce
#print axioms PWS.LKStar.Derivation.Value.typed
#print axioms PWS.LKStar.Derivation.Value.map
#print axioms PWS.LKStar.Derivation.Value.lift
#print axioms PWS.LKStar.Derivation.Norm.project
#print axioms PWS.LKStar.Derivation.value_iff
#print axioms PWS.LKStar.Derivation.value_total
#print axioms PWS.LKStar.Derivation.value_free
#print axioms PWS.LKStar.Derivation.value_print
#print axioms PWS.LKStar.Derivation.correspondence
#print axioms PWS.LKStar.Derivation.Value.image
#print axioms PWS.LKStar.Derivation.Value.joins

-- LKStarDerivationFollow
#print axioms PWS.LKStar.Derivation.Half.Reads.shown
#print axioms PWS.LKStar.Derivation.Half.Fits.reads
#print axioms PWS.LKStar.Derivation.Half.Act.lift
#print axioms PWS.LKStar.Derivation.Half.project
#print axioms PWS.LKStar.Derivation.Half.Run.lift
#print axioms PWS.LKStar.Derivation.Half.project_run
#print axioms PWS.LKStar.Derivation.follows_iff
#print axioms PWS.LKStar.Derivation.boundaries
#print axioms PWS.LKStar.Derivation.follows_value
#print axioms PWS.LKStar.Derivation.scheduled_correspondence
#print axioms PWS.LKStar.Derivation.follows_total

-- LKStarDerivationContext
#print axioms PWS.LKStar.Derivation.value_ex
#print axioms PWS.LKStar.Derivation.value_wk
#print axioms PWS.LKStar.Derivation.value_par
#print axioms PWS.LKStar.Derivation.value_ctr
#print axioms PWS.LKStar.Derivation.value_mix
#print axioms PWS.LKStar.Derivation.value_tensor
#print axioms PWS.LKStar.Derivation.value_cut
#print axioms PWS.LKStar.Derivation.through
#print axioms PWS.LKStar.Derivation.Below.nest
#print axioms PWS.LKStar.Derivation.Same.nest
#print axioms PWS.LKStar.Derivation.same_free
#print axioms PWS.LKStar.Derivation.replace
#print axioms PWS.LKStar.Derivation.replace_follows
#print axioms PWS.LKStar.Derivation.equations_sound
#print axioms PWS.LKStar.Derivation.sole_free
#print axioms PWS.LKStar.Derivation.sole_iff

-- LKStarDerivationAssembled
#print axioms PWS.LKStar.Derivation.listed_total
#print axioms PWS.LKStar.Derivation.Listed.project
#print axioms PWS.LKStar.Derivation.Listed.lift
#print axioms PWS.LKStar.Derivation.Listed.project_run
#print axioms PWS.LKStar.Derivation.Listed.lift_run
#print axioms PWS.LKStar.Derivation.listed_runs
#print axioms PWS.LKStar.Derivation.supported_orders

-- LKStarDerivationRecover
#print axioms PWS.LKStar.Derivation.assembled_listed
#print axioms PWS.LKStar.Derivation.fixed_assembly
#print axioms PWS.LKStar.Derivation.same_assembly
#print axioms PWS.LKStar.Derivation.tree_iff
#print axioms PWS.LKStar.Derivation.panel_iff
#print axioms PWS.LKStar.Derivation.program_iff
#print axioms PWS.LKStar.Derivation.missed_order

-- LKStarDerivationTurn
#print axioms PWS.LKStar.Derivation.Turn.symm
#print axioms PWS.LKStar.Derivation.Turn.leaves
#print axioms PWS.LKStar.Derivation.Turn.joints
#print axioms PWS.LKStar.Derivation.Turn.pending
#print axioms PWS.LKStar.Derivation.Turn.dom
#print axioms PWS.LKStar.Derivation.Turn.clear
#print axioms PWS.LKStar.Derivation.to_root

-- LKStarDerivationConnect
#print axioms PWS.LKStar.Derivation.paper_target
#print axioms PWS.LKStar.Derivation.paper_live
#print axioms PWS.LKStar.Derivation.conclusion_iff
#print axioms PWS.LKStar.Derivation.turns_of_same
#print axioms PWS.LKStar.Derivation.turns_iff

-- LKStarDerivationRotate
#print axioms PWS.LKStar.Derivation.Turn.placed
#print axioms PWS.LKStar.Derivation.assembled_clear
#print axioms PWS.LKStar.Derivation.assembled_turns
#print axioms PWS.LKStar.Derivation.Turn.assembled
#print axioms PWS.LKStar.Derivation.Turns.assembled
#print axioms PWS.LKStar.Derivation.every_order
#print axioms PWS.LKStar.Derivation.every_schedule
#print axioms PWS.LKStar.Derivation.some_order
#print axioms PWS.LKStar.Derivation.results_assembly
#print axioms PWS.LKStar.Derivation.Rebracket.one_order
#print axioms PWS.LKStar.Derivation.Rebracket.some_pair
#print axioms PWS.LKStar.Derivation.Rebracket.counts
#print axioms PWS.LKStar.Derivation.Rebracket.lost
#print axioms PWS.LKStar.Derivation.Rebracket.not_same
#print axioms PWS.LKStar.Derivation.Rebracket.correlated
#print axioms PWS.LKStar.Derivation.Rebracket.example_exists
#print axioms PWS.LKStar.Derivation.Rebracket.no_exchange

-- LKStarDerivationSeat
#print axioms PWS.LKStar.Derivation.Seat.Faces.forward
#print axioms PWS.LKStar.Derivation.Seat.Faces.reflect
#print axioms PWS.LKStar.Derivation.Seat.Faces.exit
#print axioms PWS.LKStar.Derivation.Seat.Faces.back

-- LKStarDerivationRim
#print axioms PWS.LKStar.Derivation.Rim.split
#print axioms PWS.LKStar.Derivation.Rim.act
#print axioms PWS.LKStar.Derivation.Act.rim
#print axioms PWS.LKStar.Derivation.Half.Reads.unique
#print axioms PWS.LKStar.Derivation.Half.Suits.shown
#print axioms PWS.LKStar.Derivation.Half.Suits.reads
#print axioms PWS.LKStar.Derivation.Half.Suits.equate

-- LKStarDerivationSteps
#print axioms PWS.LKStar.Derivation.Rim.find_half
#print axioms PWS.LKStar.Derivation.Rim.find_code
#print axioms PWS.LKStar.Derivation.Move.erase
#print axioms PWS.LKStar.Derivation.meet_start
#print axioms PWS.LKStar.Derivation.Meet.same_cut
#print axioms PWS.LKStar.Derivation.Meet.forward
#print axioms PWS.LKStar.Derivation.Meet.reflect

-- LKStarDerivationTreks
#print axioms PWS.LKStar.Derivation.Meet.forward_trek
#print axioms PWS.LKStar.Derivation.Meet.reflect_trek
#print axioms PWS.LKStar.Derivation.Meet.returns
#print axioms PWS.LKStar.Derivation.trek_of_act
#print axioms PWS.LKStar.Derivation.trek_of_program
#print axioms PWS.LKStar.Derivation.run_of_trek
#print axioms PWS.LKStar.Derivation.allow_of_return
#print axioms PWS.LKStar.Derivation.admit_of_return
#print axioms PWS.LKStar.Derivation.follows_steps
#print axioms PWS.LKStar.Derivation.follows_moves
#print axioms PWS.LKStar.Derivation.checkpoints
#print axioms PWS.LKStar.Derivation.Move.under
#print axioms PWS.LKStar.Derivation.Draw.under
#print axioms PWS.LKStar.Derivation.Admit.under
#print axioms PWS.LKStar.Derivation.Allow.under
#print axioms PWS.LKStar.Derivation.Meet.under

-- LKStarDerivationRaw
#print axioms PWS.LKStar.Derivation.Raw.Judges.admitCuts
#print axioms PWS.LKStar.Derivation.Raw.expand_typed
#print axioms PWS.LKStar.Derivation.Raw.Judges.code
#print axioms PWS.LKStar.Derivation.Raw.tags_code
#print axioms PWS.LKStar.Derivation.Raw.cuts_code
#print axioms PWS.LKStar.Derivation.Raw.Judges.free_iff
#print axioms PWS.LKStar.Derivation.raw_judges
#print axioms PWS.LKStar.Derivation.Raw.Unfold.typed
#print axioms PWS.LKStar.Derivation.Raw.Unfold.tags
#print axioms PWS.LKStar.Derivation.Raw.Unfold.code
#print axioms PWS.LKStar.Derivation.Raw.unfolds

-- LKStarDerivationAnnals
#print axioms PWS.LKStar.Derivation.Raw.Judges.walk
#print axioms PWS.LKStar.Derivation.Raw.Judges.printed
#print axioms PWS.LKStar.Derivation.Raw.Judges.agree
#print axioms PWS.LKStar.Derivation.Raw.value_annals
#print axioms PWS.LKStar.Derivation.Raw.listed_paper
#print axioms PWS.LKStar.Derivation.Raw.raw_normalization
#print axioms PWS.LKStar.Derivation.Raw.raw_correspondence

-- LKStarDerivationWritten
#print axioms PWS.LKStar.Derivation.written
#print axioms PWS.LKStar.Derivation.written_paper

-- LKStarDerivationLaws
#print axioms PWS.LKStar.Derivation.read_ex
#print axioms PWS.LKStar.Derivation.read_cut
#print axioms PWS.LKStar.Derivation.same_read
#print axioms PWS.LKStar.Derivation.calculate_symm
#print axioms PWS.LKStar.Derivation.reduce_symm
#print axioms PWS.LKStar.Derivation.reduce_swap
#print axioms PWS.LKStar.Derivation.same_turn
#print axioms PWS.LKStar.Derivation.same_side
#print axioms PWS.LKStar.Derivation.cutoff_lost
#print axioms PWS.LKStar.Derivation.same_lost
#print axioms PWS.LKStar.Derivation.uniform
#print axioms PWS.LKStar.Derivation.schema
#print axioms PWS.LKStar.Derivation.same_mix
#print axioms PWS.LKStar.Derivation.Law.same
#print axioms PWS.LKStar.Derivation.laws_sound
#print axioms PWS.LKStar.Derivation.Equation.laws
#print axioms PWS.LKStar.Derivation.Mixing.same_inside
#print axioms PWS.LKStar.Derivation.Mixing.same_outside
#print axioms PWS.LKStar.Derivation.Mixing.count_inside
#print axioms PWS.LKStar.Derivation.Mixing.count_outside
#print axioms PWS.LKStar.Derivation.Mixing.no_common
#print axioms PWS.LKStar.Derivation.Mixing.not_same
#print axioms PWS.LKStar.Derivation.Joining.same_inside
#print axioms PWS.LKStar.Derivation.Joining.same_outside
#print axioms PWS.LKStar.Derivation.Joining.none_inside
#print axioms PWS.LKStar.Derivation.Joining.some_outside
#print axioms PWS.LKStar.Derivation.Joining.no_common
#print axioms PWS.LKStar.Derivation.Joining.not_same

-- LKStarDerivationPaths
#print axioms PWS.LKStar.Derivation.busy_progress
#print axioms PWS.LKStar.Derivation.rest_progress
#print axioms PWS.LKStar.Derivation.finite_maximal
#print axioms PWS.LKStar.Derivation.evaluated_stops
#print axioms PWS.LKStar.Derivation.endless
#print axioms PWS.LKStar.Derivation.diverges

-- LKStarDerivationUnitBase
#print axioms PWS.LKStar.Units.Structural.Derivation.free_row
#print axioms PWS.LKStar.Units.Structural.Derivation.rep_of_view
#print axioms PWS.LKStar.Units.Structural.Derivation.convert_of
#print axioms PWS.LKStar.Units.Structural.Derivation.display
#print axioms PWS.LKStar.Units.Structural.Derivation.Nest.step
#print axioms PWS.LKStar.Units.Structural.Derivation.Nest.walk
#print axioms PWS.LKStar.Units.Structural.Derivation.Nest.comp
#print axioms PWS.LKStar.Units.Structural.Derivation.Nest.progress
#print axioms PWS.LKStar.Units.Structural.Derivation.sites_length
#print axioms PWS.LKStar.Units.Structural.Derivation.sites_nodup

-- LKStarDerivationUnitPlace
#print axioms PWS.LKStar.Units.Structural.Derivation.places_length
#print axioms PWS.LKStar.Units.Structural.Derivation.places_nodup
#print axioms PWS.LKStar.Units.Structural.Derivation.ready_above
#print axioms PWS.LKStar.Units.Structural.Derivation.some_ready
#print axioms PWS.LKStar.Units.Structural.Derivation.Ready.apart

-- LKStarDerivationUnitRaw
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Judges.admitCuts
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.expand_typed
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Judges.code
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.tags_code
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.cuts_code
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Judges.free_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.raw_judges
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Unfold.typed
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Unfold.tags
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Unfold.code
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.unfolds

-- LKStarDerivationUnitWritten
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Judges.walk
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Judges.printed
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Judges.agree
#print axioms PWS.LKStar.Units.Structural.Derivation.written
#print axioms PWS.LKStar.Units.Structural.Derivation.written_paper

-- LKStarDerivationUnitNeat
#print axioms PWS.LKStar.Units.Structural.Derivation.Slim.judges
#print axioms PWS.LKStar.Units.Structural.Derivation.Slim.admitCuts
#print axioms PWS.LKStar.Units.Structural.Derivation.Slim.free
#print axioms PWS.LKStar.Units.Structural.Derivation.sober_write
#print axioms PWS.LKStar.Units.Structural.Derivation.strict_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.slim_paper
#print axioms PWS.LKStar.Units.Structural.Derivation.neat_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.neat_full
#print axioms PWS.LKStar.Units.Structural.Derivation.neat_weak
#print axioms PWS.LKStar.Units.Structural.Derivation.neat_total
#print axioms PWS.LKStar.Units.Structural.Derivation.passage_typed

-- LKStarDerivationUnitPhase
#print axioms PWS.LKStar.Units.Structural.Derivation.typed_unique
#print axioms PWS.LKStar.Units.Structural.Derivation.Cutoff.free
#print axioms PWS.LKStar.Units.Structural.Derivation.Cutoff.slim
#print axioms PWS.LKStar.Units.Structural.Derivation.Cutoff.progress
#print axioms PWS.LKStar.Units.Structural.Derivation.cutoff_neat
#print axioms PWS.LKStar.Units.Structural.Derivation.cutoff_total
#print axioms PWS.LKStar.Units.Structural.Derivation.cutoff_rows
#print axioms PWS.LKStar.Units.Structural.Derivation.Cutoff.change
#print axioms PWS.LKStar.Units.Structural.Derivation.cutoff_congr

-- LKStarDerivationUnitAct
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.context
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.typed
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.progress
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.slim
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.tags
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.places
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.kept
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.ready
#print axioms PWS.LKStar.Units.Structural.Derivation.Ready.act
#print axioms PWS.LKStar.Units.Structural.Derivation.act_iff_ready
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.diamond
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.exchange

-- LKStarDerivationUnitSchedule
#print axioms PWS.LKStar.Units.Structural.Derivation.Program.typed
#print axioms PWS.LKStar.Units.Structural.Derivation.Program.walk
#print axioms PWS.LKStar.Units.Structural.Derivation.Program.slim
#print axioms PWS.LKStar.Units.Structural.Derivation.Program.progress
#print axioms PWS.LKStar.Units.Structural.Derivation.Program.places
#print axioms PWS.LKStar.Units.Structural.Derivation.legal_iff_extension
#print axioms PWS.LKStar.Units.Structural.Derivation.legal_cons
#print axioms PWS.LKStar.Units.Structural.Derivation.legal_step
#print axioms PWS.LKStar.Units.Structural.Derivation.Program.legal
#print axioms PWS.LKStar.Units.Structural.Derivation.Legal.program
#print axioms PWS.LKStar.Units.Structural.Derivation.schedules
#print axioms PWS.LKStar.Units.Structural.Derivation.some_legal
#print axioms PWS.LKStar.Units.Structural.Derivation.partial_schedules
#print axioms PWS.LKStar.Units.Structural.Derivation.Program.extend
#print axioms PWS.LKStar.Units.Structural.Derivation.Program.count
#print axioms PWS.LKStar.Units.Structural.Derivation.termination
#print axioms PWS.LKStar.Units.Structural.Derivation.stuck_free
#print axioms PWS.LKStar.Units.Structural.Derivation.maximal_phases
#print axioms PWS.LKStar.Units.Structural.Derivation.normalization
#print axioms PWS.LKStar.Units.Structural.Derivation.slim_normalization

-- LKStarDerivationUnitNorm
#print axioms PWS.LKStar.Units.Structural.Derivation.Norm.free
#print axioms PWS.LKStar.Units.Structural.Derivation.Norm.same
#print axioms PWS.LKStar.Units.Structural.Derivation.Norm.idle
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.norm
#print axioms PWS.LKStar.Units.Structural.Derivation.Norm.first
#print axioms PWS.LKStar.Units.Structural.Derivation.Program.norm
#print axioms PWS.LKStar.Units.Structural.Derivation.Norm.program
#print axioms PWS.LKStar.Units.Structural.Derivation.runs_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.schedule_independence
#print axioms PWS.LKStar.Units.Structural.Derivation.norm_total
#print axioms PWS.LKStar.Units.Structural.Derivation.norm_iff

-- LKStarDerivationUnitListing
#print axioms PWS.LKStar.Units.Structural.Derivation.round_moves
#print axioms PWS.LKStar.Units.Structural.Derivation.run_moves
#print axioms PWS.LKStar.Units.Structural.Derivation.calculate_moves
#print axioms PWS.LKStar.Units.Structural.Derivation.calculate_act

-- LKStarDerivationUnitFigure
#print axioms PWS.LKStar.Units.Structural.Derivation.Figure.read_iso
#print axioms PWS.LKStar.Units.Structural.Derivation.Figure.safe_lifts
#print axioms PWS.LKStar.Units.Structural.Derivation.Figure.safe_greatest
#print axioms PWS.LKStar.Units.Structural.Derivation.Figure.core_iff

-- LKStarDerivationUnitCut
#print axioms PWS.LKStar.Units.Structural.Derivation.cutoff_full
#print axioms PWS.LKStar.Units.Structural.Derivation.cutoff_reduce

-- LKStarDerivationUnitTrace
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.iso
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.map
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.change
#print axioms PWS.LKStar.Units.Structural.Derivation.view_drawn

-- LKStarDerivationUnitRules
#print axioms PWS.LKStar.Units.Structural.Derivation.drawn_link
#print axioms PWS.LKStar.Units.Structural.Derivation.drawn_dot
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.ex
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.wk
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.par
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.ctr
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.glue
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.mix
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.fuse

-- LKStarDerivationUnitCore
#print axioms PWS.LKStar.Units.Structural.Derivation.Named.lifts
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.core
#print axioms PWS.LKStar.Units.Structural.Derivation.spin_keep
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.tensor
#print axioms PWS.LKStar.Units.Structural.Derivation.Drawn.whole

-- LKStarDerivationUnitShown
#print axioms PWS.LKStar.Units.Structural.Derivation.shown_print
#print axioms PWS.LKStar.Units.Structural.Derivation.shown_total
#print axioms PWS.LKStar.Units.Structural.Derivation.Shown.unique
#print axioms PWS.LKStar.Units.Structural.Derivation.shown_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.shown_equations
#print axioms PWS.LKStar.Units.Structural.Derivation.shown_one
#print axioms PWS.LKStar.Units.Structural.Derivation.shown_ax
#print axioms PWS.LKStar.Units.Structural.Derivation.Shown.ex
#print axioms PWS.LKStar.Units.Structural.Derivation.Shown.wk
#print axioms PWS.LKStar.Units.Structural.Derivation.Shown.par
#print axioms PWS.LKStar.Units.Structural.Derivation.Shown.ctr
#print axioms PWS.LKStar.Units.Structural.Derivation.Shown.mix
#print axioms PWS.LKStar.Units.Structural.Derivation.Shown.tensor
#print axioms PWS.LKStar.Units.Structural.Derivation.Shown.whole

-- LKStarDerivationUnitValue
#print axioms PWS.LKStar.Units.Structural.Derivation.cut_shown
#print axioms PWS.LKStar.Units.Structural.Derivation.coded
#print axioms PWS.LKStar.Units.Structural.Derivation.cut_reduce
#print axioms PWS.LKStar.Units.Structural.Derivation.Value.typed
#print axioms PWS.LKStar.Units.Structural.Derivation.Value.map
#print axioms PWS.LKStar.Units.Structural.Derivation.Value.lift
#print axioms PWS.LKStar.Units.Structural.Derivation.Norm.project
#print axioms PWS.LKStar.Units.Structural.Derivation.value_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.value_total
#print axioms PWS.LKStar.Units.Structural.Derivation.value_free
#print axioms PWS.LKStar.Units.Structural.Derivation.value_print
#print axioms PWS.LKStar.Units.Structural.Derivation.correspondence
#print axioms PWS.LKStar.Units.Structural.Derivation.Value.image
#print axioms PWS.LKStar.Units.Structural.Derivation.Value.joins
#print axioms PWS.LKStar.Units.Structural.Derivation.Value.units

-- LKStarDerivationUnitFollow
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.Reads.shown
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.Fits.reads
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.Act.lift
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.project
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.Run.lift
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.project_run
#print axioms PWS.LKStar.Units.Structural.Derivation.follows_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.boundaries
#print axioms PWS.LKStar.Units.Structural.Derivation.follows_value
#print axioms PWS.LKStar.Units.Structural.Derivation.scheduled_correspondence
#print axioms PWS.LKStar.Units.Structural.Derivation.follows_total

-- LKStarDerivationUnitContext
#print axioms PWS.LKStar.Units.Structural.Derivation.value_ex
#print axioms PWS.LKStar.Units.Structural.Derivation.value_wk
#print axioms PWS.LKStar.Units.Structural.Derivation.value_par
#print axioms PWS.LKStar.Units.Structural.Derivation.value_ctr
#print axioms PWS.LKStar.Units.Structural.Derivation.value_mix
#print axioms PWS.LKStar.Units.Structural.Derivation.value_tensor
#print axioms PWS.LKStar.Units.Structural.Derivation.value_cut
#print axioms PWS.LKStar.Units.Structural.Derivation.through
#print axioms PWS.LKStar.Units.Structural.Derivation.Below.nest
#print axioms PWS.LKStar.Units.Structural.Derivation.Same.nest
#print axioms PWS.LKStar.Units.Structural.Derivation.same_free
#print axioms PWS.LKStar.Units.Structural.Derivation.replace
#print axioms PWS.LKStar.Units.Structural.Derivation.replace_follows
#print axioms PWS.LKStar.Units.Structural.Derivation.equations_sound
#print axioms PWS.LKStar.Units.Structural.Derivation.sole_free
#print axioms PWS.LKStar.Units.Structural.Derivation.sole_iff

-- LKStarDerivationUnitAnnals
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Slim.judges
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.Slim.code
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.value_annals
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.listed_paper
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.listed_slim
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.raw_normalization
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.raw_slim
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.raw_correspondence
#print axioms PWS.LKStar.Units.Structural.Derivation.Raw.raw_units

-- LKStarDerivationUnitAssembled
#print axioms PWS.LKStar.Units.Structural.Derivation.listed_total
#print axioms PWS.LKStar.Units.Structural.Derivation.Listed.project
#print axioms PWS.LKStar.Units.Structural.Derivation.Listed.lift
#print axioms PWS.LKStar.Units.Structural.Derivation.Listed.project_run
#print axioms PWS.LKStar.Units.Structural.Derivation.Listed.lift_run
#print axioms PWS.LKStar.Units.Structural.Derivation.listed_runs

-- LKStarDerivationUnitRecover
#print axioms PWS.LKStar.Units.Structural.Derivation.checkpoint_back
#print axioms PWS.LKStar.Units.Structural.Derivation.trace_listed
#print axioms PWS.LKStar.Units.Structural.Derivation.assembled_listed
#print axioms PWS.LKStar.Units.Structural.Derivation.fixed_assembly
#print axioms PWS.LKStar.Units.Structural.Derivation.same_assembly
#print axioms PWS.LKStar.Units.Structural.Derivation.tree_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.panel_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.program_iff

-- LKStarDerivationUnitTurn
#print axioms PWS.LKStar.Units.Structural.Derivation.Turn.symm
#print axioms PWS.LKStar.Units.Structural.Derivation.Turn.leaves
#print axioms PWS.LKStar.Units.Structural.Derivation.Turn.joints
#print axioms PWS.LKStar.Units.Structural.Derivation.Turn.pending
#print axioms PWS.LKStar.Units.Structural.Derivation.Turn.dom
#print axioms PWS.LKStar.Units.Structural.Derivation.Turn.clear
#print axioms PWS.LKStar.Units.Structural.Derivation.to_root

-- LKStarDerivationUnitConnect
#print axioms PWS.LKStar.Units.Structural.Derivation.paper_live
#print axioms PWS.LKStar.Units.Structural.Derivation.conclusion_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.turns_of_same
#print axioms PWS.LKStar.Units.Structural.Derivation.turns_iff

-- LKStarDerivationUnitRotate
#print axioms PWS.LKStar.Units.Structural.Derivation.Turn.placed
#print axioms PWS.LKStar.Units.Structural.Derivation.assembled_clear
#print axioms PWS.LKStar.Units.Structural.Derivation.assembled_turns
#print axioms PWS.LKStar.Units.Structural.Derivation.Turn.assembled
#print axioms PWS.LKStar.Units.Structural.Derivation.Turns.assembled
#print axioms PWS.LKStar.Units.Structural.Derivation.every_schedule

-- LKStarDerivationUnitRebracket
#print axioms PWS.LKStar.Units.Structural.Derivation.allows_iff
#print axioms PWS.LKStar.Units.Structural.Derivation.some_order
#print axioms PWS.LKStar.Units.Structural.Derivation.one_order
#print axioms PWS.LKStar.Units.Structural.Derivation.other_order
#print axioms PWS.LKStar.Units.Structural.Derivation.listed_pure
#print axioms PWS.LKStar.Units.Structural.Derivation.results_assembly
#print axioms PWS.LKStar.Units.Structural.Derivation.some_pair
#print axioms PWS.LKStar.Units.Structural.Derivation.Pair.results
#print axioms PWS.LKStar.Units.Structural.Derivation.Rebracket.separated
#print axioms PWS.LKStar.Units.Structural.Derivation.Rebracket.free_example
#print axioms PWS.LKStar.Units.Structural.Derivation.Rebracket.constant_example
#print axioms PWS.LKStar.Units.Structural.Derivation.Rebracket.no_exchange

-- LKStarDerivationUnitLaws
#print axioms PWS.LKStar.Units.Structural.Derivation.read_ex
#print axioms PWS.LKStar.Units.Structural.Derivation.read_cut
#print axioms PWS.LKStar.Units.Structural.Derivation.same_read
#print axioms PWS.LKStar.Units.Structural.Derivation.calculate_symm
#print axioms PWS.LKStar.Units.Structural.Derivation.reduce_symm
#print axioms PWS.LKStar.Units.Structural.Derivation.reduce_swap
#print axioms PWS.LKStar.Units.Structural.Derivation.rule_swap
#print axioms PWS.LKStar.Units.Structural.Derivation.same_turn
#print axioms PWS.LKStar.Units.Structural.Derivation.same_side
#print axioms PWS.LKStar.Units.Structural.Derivation.cutoff_lost
#print axioms PWS.LKStar.Units.Structural.Derivation.neat_slim
#print axioms PWS.LKStar.Units.Structural.Derivation.same_lost
#print axioms PWS.LKStar.Units.Structural.Derivation.uniform
#print axioms PWS.LKStar.Units.Structural.Derivation.schema
#print axioms PWS.LKStar.Units.Structural.Derivation.same_mix
#print axioms PWS.LKStar.Units.Structural.Derivation.Law.same
#print axioms PWS.LKStar.Units.Structural.Derivation.laws_sound
#print axioms PWS.LKStar.Units.Structural.Derivation.Equation.laws
#print axioms PWS.LKStar.Units.Structural.Derivation.Mixing.same_inside
#print axioms PWS.LKStar.Units.Structural.Derivation.Mixing.same_outside
#print axioms PWS.LKStar.Units.Structural.Derivation.Mixing.count_inside
#print axioms PWS.LKStar.Units.Structural.Derivation.Mixing.count_outside
#print axioms PWS.LKStar.Units.Structural.Derivation.Mixing.no_common
#print axioms PWS.LKStar.Units.Structural.Derivation.Mixing.not_same
#print axioms PWS.LKStar.Units.Structural.Derivation.Joining.same_inside
#print axioms PWS.LKStar.Units.Structural.Derivation.Joining.same_outside
#print axioms PWS.LKStar.Units.Structural.Derivation.Joining.none_inside
#print axioms PWS.LKStar.Units.Structural.Derivation.Joining.some_outside
#print axioms PWS.LKStar.Units.Structural.Derivation.Joining.no_common
#print axioms PWS.LKStar.Units.Structural.Derivation.Joining.not_same
