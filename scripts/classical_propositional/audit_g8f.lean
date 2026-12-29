import ProofsWithoutSyntax

-- G8f. All public theorems of the stepwise modules, in import order.

-- LKStarStepwiseNest
#print axioms PWS.LKStar.Stepwise.Nest.step
#print axioms PWS.LKStar.Stepwise.Nest.walk
#print axioms PWS.LKStar.Stepwise.Nest.comp
#print axioms PWS.LKStar.Stepwise.packet_nest

-- LKStarStepwiseErase
#print axioms PWS.LKStar.Stepwise.Fine.typed
#print axioms PWS.LKStar.Stepwise.Go.fine
#print axioms PWS.LKStar.Stepwise.Go.implements

-- LKStarStepwiseBeat
#print axioms PWS.LKStar.Stepwise.Beat.tick
#print axioms PWS.LKStar.Stepwise.beat_iff
#print axioms PWS.LKStar.Stepwise.Redex.debt
#print axioms PWS.LKStar.Stepwise.Beat.debt
#print axioms PWS.LKStar.Stepwise.Quiet.bound

-- LKStarStepwiseBook
#print axioms PWS.LKStar.Stepwise.Redex.book
#print axioms PWS.LKStar.Stepwise.Beat.book
#print axioms PWS.LKStar.Stepwise.book_steps
#print axioms PWS.LKStar.Stepwise.book_typed
#print axioms PWS.LKStar.Stepwise.book_unique

-- LKStarStepwiseMask
#print axioms PWS.LKStar.Stepwise.route_fixed

-- LKStarStepwiseMatch
#print axioms PWS.LKStar.Stepwise.Match.entry
#print axioms PWS.LKStar.Stepwise.Match.fine
#print axioms PWS.LKStar.Stepwise.Match.panel
#print axioms PWS.LKStar.Stepwise.Match.ranked
#print axioms PWS.LKStar.Stepwise.Match.lively

-- LKStarStepwiseForward
#print axioms PWS.LKStar.Stepwise.close_ex
#print axioms PWS.LKStar.Stepwise.match_mix
#print axioms PWS.LKStar.Stepwise.close_mix
#print axioms PWS.LKStar.Stepwise.match_tensor
#print axioms PWS.LKStar.Stepwise.close_tensor
#print axioms PWS.LKStar.Stepwise.match_turn
#print axioms PWS.LKStar.Stepwise.close_turn
#print axioms PWS.LKStar.Stepwise.match_seal
#print axioms PWS.LKStar.Stepwise.close_seal

-- LKStarStepwiseOpen
#print axioms PWS.LKStar.Stepwise.sound_split
#print axioms PWS.LKStar.Stepwise.sound_right
#print axioms PWS.LKStar.Stepwise.sound_left
#print axioms PWS.LKStar.Stepwise.sound_tensor

-- LKStarStepwiseSimulate
#print axioms PWS.LKStar.Stepwise.forward_cut
#print axioms PWS.LKStar.Stepwise.forward_send
#print axioms PWS.LKStar.Stepwise.match_pair
#print axioms PWS.LKStar.Stepwise.forward_main
#print axioms PWS.LKStar.Stepwise.match_second
#print axioms PWS.LKStar.Stepwise.match_resume
#print axioms PWS.LKStar.Stepwise.forward_resume
#print axioms PWS.LKStar.Stepwise.forward
#print axioms PWS.LKStar.Stepwise.forward_bounded

-- LKStarStepwiseReflect
#print axioms PWS.LKStar.Stepwise.reflect_cut
#print axioms PWS.LKStar.Stepwise.reflect_send
#print axioms PWS.LKStar.Stepwise.reflect_main
#print axioms PWS.LKStar.Stepwise.reflect

-- LKStarStepwiseExit
#print axioms PWS.LKStar.Stepwise.sweep_live
#print axioms PWS.LKStar.Stepwise.reads_live
#print axioms PWS.LKStar.Stepwise.Returns.lively
#print axioms PWS.LKStar.Stepwise.Returns.proper
#print axioms PWS.LKStar.Stepwise.kept_of_returns
#print axioms PWS.LKStar.Stepwise.kept_iff
#print axioms PWS.LKStar.Stepwise.forward_run
#print axioms PWS.LKStar.Stepwise.reflect_run
#print axioms PWS.LKStar.Stepwise.exit_left
#print axioms PWS.LKStar.Stepwise.exit_right
#print axioms PWS.LKStar.Stepwise.complete_left
#print axioms PWS.LKStar.Stepwise.complete_right
#print axioms PWS.LKStar.Stepwise.returns_together

-- LKStarStepwiseWork
#print axioms PWS.LKStar.Stepwise.Match.returns
#print axioms PWS.LKStar.Stepwise.returns_iff
#print axioms PWS.LKStar.Stepwise.ends_iff
#print axioms PWS.LKStar.Stepwise.quiet_keeps
#print axioms PWS.LKStar.Stepwise.progress
#print axioms PWS.LKStar.Stepwise.Go.idle
#print axioms PWS.LKStar.Stepwise.genuine
#print axioms PWS.LKStar.Stepwise.genuine_phase

-- LKStarStepwiseFirm
#print axioms PWS.LKStar.Stepwise.Firm.paint
#print axioms PWS.LKStar.Stepwise.firm_code
#print axioms PWS.LKStar.Stepwise.Firm.rename
#print axioms PWS.LKStar.Stepwise.Holds.firm
#print axioms PWS.LKStar.Stepwise.Path.paint
#print axioms PWS.LKStar.Stepwise.path_of

-- LKStarStepwiseTrail
#print axioms PWS.LKStar.Stepwise.vital_iff
#print axioms PWS.LKStar.Stepwise.Trail.vital
#print axioms PWS.LKStar.Stepwise.Trail.pending
#print axioms PWS.LKStar.Stepwise.ax_idle
#print axioms PWS.LKStar.Stepwise.ax_left
#print axioms PWS.LKStar.Stepwise.ax_right
#print axioms PWS.LKStar.Stepwise.Trail.forward

-- LKStarStepwiseReach
#print axioms PWS.LKStar.Stepwise.Go.load
#print axioms PWS.LKStar.Stepwise.Run.load
#print axioms PWS.LKStar.Stepwise.Trail.run
#print axioms PWS.LKStar.Stepwise.Trail.once
#print axioms PWS.LKStar.Stepwise.Path.reach
#print axioms PWS.LKStar.Stepwise.Trail.reach
#print axioms PWS.LKStar.Stepwise.Path.finish
#print axioms PWS.LKStar.Stepwise.Trail.finish
#print axioms PWS.LKStar.Stepwise.Trail.settle

-- LKStarStepwiseStable
#print axioms PWS.LKStar.Stepwise.free_row
#print axioms PWS.LKStar.Stepwise.rep_of_view
#print axioms PWS.LKStar.Stepwise.convert_of
#print axioms PWS.LKStar.Stepwise.display
#print axioms PWS.LKStar.Stepwise.run_walk
#print axioms PWS.LKStar.Stepwise.run_progress

-- LKStarStepwiseCast
#print axioms PWS.LKStar.Stepwise.Cast.vital
#print axioms PWS.LKStar.Stepwise.Cast.forward
#print axioms PWS.LKStar.Stepwise.Cast.reach
#print axioms PWS.LKStar.Stepwise.Cast.settle
#print axioms PWS.LKStar.Stepwise.Cast.value

-- LKStarStepwiseAim
#print axioms PWS.LKStar.Stepwise.Sits.flat
#print axioms PWS.LKStar.Stepwise.Sits.plan
#print axioms PWS.LKStar.Stepwise.Plan.send
#print axioms PWS.LKStar.Stepwise.Plan.blank
#print axioms PWS.LKStar.Stepwise.cast_left
#print axioms PWS.LKStar.Stepwise.cast_right
#print axioms PWS.LKStar.Stepwise.cast_dropL
#print axioms PWS.LKStar.Stepwise.cast_dropR
#print axioms PWS.LKStar.Stepwise.cast_open_left
#print axioms PWS.LKStar.Stepwise.cast_open_right

-- LKStarStepwiseDesk
#print axioms PWS.LKStar.Stepwise.Turn.erase

-- LKStarStepwiseScope
#print axioms PWS.LKStar.Stepwise.Shift.erase
#print axioms PWS.LKStar.Stepwise.shift_inside
#print axioms PWS.LKStar.Stepwise.shift_start

-- LKStarStepwiseBench
#print axioms PWS.LKStar.Stepwise.core_at
#print axioms PWS.LKStar.Stepwise.Follows.fill
#print axioms PWS.LKStar.Stepwise.scene_return
#print axioms PWS.LKStar.Stepwise.scene_equation

-- LKStarStepwiseEdge
#print axioms PWS.LKStar.Stepwise.Edge.rows
#print axioms PWS.LKStar.Stepwise.Edge.chart
#print axioms PWS.LKStar.Stepwise.open_literal
#print axioms PWS.LKStar.Stepwise.answer_literal

-- LKStarStepwiseMeet
#print axioms PWS.LKStar.Stepwise.meets_rest
#print axioms PWS.LKStar.Stepwise.Meets.vital
#print axioms PWS.LKStar.Stepwise.Meets.lively
#print axioms PWS.LKStar.Stepwise.Meets.ready

-- LKStarStepwiseAlong
#print axioms PWS.LKStar.Stepwise.install_paper
#print axioms PWS.LKStar.Stepwise.forward_tree

-- LKStarStepwiseBack
#print axioms PWS.LKStar.Stepwise.some_ready
#print axioms PWS.LKStar.Stepwise.Cast.unheard
#print axioms PWS.LKStar.Stepwise.reflect_tree

-- LKStarStepwiseAdequate
#print axioms PWS.LKStar.Stepwise.Match.vital
#print axioms PWS.LKStar.Stepwise.fair_of_return
#print axioms PWS.LKStar.Stepwise.fair_iff
#print axioms PWS.LKStar.Stepwise.match_start
#print axioms PWS.LKStar.Stepwise.solve_of_run
#print axioms PWS.LKStar.Stepwise.run_of_solve

-- LKStarStepwiseTrek
#print axioms PWS.LKStar.Stepwise.elim_of_run
#print axioms PWS.LKStar.Stepwise.program_of_trek

-- LKStarStepwiseTour
#print axioms PWS.LKStar.Stepwise.forward_trek
#print axioms PWS.LKStar.Stepwise.trek_of_act
#print axioms PWS.LKStar.Stepwise.trek_of_program
#print axioms PWS.LKStar.Stepwise.trek_of_step
#print axioms PWS.LKStar.Stepwise.trek_of_trace
#print axioms PWS.LKStar.Stepwise.trace_of_trek

-- LKStarStepwiseJournal
#print axioms PWS.LKStar.Stepwise.supports_alike
#print axioms PWS.LKStar.Stepwise.supports_of_program
#print axioms PWS.LKStar.Stepwise.program_of_supports
#print axioms PWS.LKStar.Stepwise.reflect_trek
#print axioms PWS.LKStar.Stepwise.Journal.each
#print axioms PWS.LKStar.Stepwise.Journal.trace
#print axioms PWS.LKStar.Stepwise.Journal.program
#print axioms PWS.LKStar.Stepwise.Journal.runs
#print axioms PWS.LKStar.Stepwise.journal_of_program
#print axioms PWS.LKStar.Stepwise.journal_of_trace

-- LKStarStepwiseRecover
#print axioms PWS.LKStar.Stepwise.meets_papers
#print axioms PWS.LKStar.Stepwise.meets_leaf
#print axioms PWS.LKStar.Stepwise.meets_final
#print axioms PWS.LKStar.Stepwise.meets_start
#print axioms PWS.LKStar.Stepwise.schedule_forward
#print axioms PWS.LKStar.Stepwise.schedule_backward
#print axioms PWS.LKStar.Stepwise.some_assembly
#print axioms PWS.LKStar.Stepwise.recovered
#print axioms PWS.LKStar.Stepwise.no_edge

-- LKStarStepwiseLimits
#print axioms PWS.LKStar.Stepwise.Redex.proper
#print axioms PWS.LKStar.Stepwise.Beat.proper
#print axioms PWS.LKStar.Stepwise.Go.keeps
#print axioms PWS.LKStar.Stepwise.Redex.lost
#print axioms PWS.LKStar.Stepwise.Beat.lost
#print axioms PWS.LKStar.Stepwise.match_exact
#print axioms PWS.LKStar.Stepwise.Exact.between
#print axioms PWS.LKStar.Stepwise.Exact.returns
#print axioms PWS.LKStar.Stepwise.Exact.closed
#print axioms PWS.LKStar.Stepwise.empty_part
#print axioms PWS.LKStar.Stepwise.Sample.facts
#print axioms PWS.LKStar.Stepwise.no_exact
#print axioms PWS.LKStar.Stepwise.no_exact_entry
#print axioms PWS.LKStar.Stepwise.no_exact_between
#print axioms PWS.LKStar.Stepwise.held_iff
#print axioms PWS.LKStar.Stepwise.no_exact_held
#print axioms PWS.LKStar.Stepwise.endless

-- LKStarStepwiseLevel
#print axioms PWS.LKStar.Stepwise.Match.vital_iff
#print axioms PWS.LKStar.Stepwise.ends_vital
#print axioms PWS.LKStar.Stepwise.Level.ends
#print axioms PWS.LKStar.Stepwise.Level.closed
#print axioms PWS.LKStar.Stepwise.Literal.check
#print axioms PWS.LKStar.Stepwise.no_level

-- LKStarStepwiseOrder
#print axioms PWS.LKStar.Stepwise.follow_ready
#print axioms PWS.LKStar.Stepwise.root_blocked
#print axioms PWS.LKStar.Stepwise.fixed_blocked
#print axioms PWS.LKStar.Stepwise.lost_class

-- LKStarStepwiseOwner
#print axioms PWS.LKStar.Stepwise.sites_length
#print axioms PWS.LKStar.Stepwise.sites_nodup
#print axioms PWS.LKStar.Stepwise.sites_stack
#print axioms PWS.LKStar.Stepwise.claims_cover
#print axioms PWS.LKStar.Stepwise.claims_disjoint
#print axioms PWS.LKStar.Stepwise.owners_nodup
#print axioms PWS.LKStar.Stepwise.Match.owners
#print axioms PWS.LKStar.Stepwise.Match.owned
#print axioms PWS.LKStar.Stepwise.Match.cuts

-- LKStarStepwiseShare
#print axioms PWS.LKStar.Stepwise.Trail.shares
#print axioms PWS.LKStar.Stepwise.Cast.shares
#print axioms PWS.LKStar.Stepwise.Meets.claims

-- LKStarStepwiseFaithful
#print axioms PWS.LKStar.Stepwise.turn_stays
#print axioms PWS.LKStar.Stepwise.trek_stays
#print axioms PWS.LKStar.Stepwise.shift_stays
#print axioms PWS.LKStar.Stepwise.scope_stays
#print axioms PWS.LKStar.Stepwise.Meets.active
#print axioms PWS.LKStar.Stepwise.close_pending
#print axioms PWS.LKStar.Stepwise.phase_works
#print axioms PWS.LKStar.Stepwise.journal_works

-- LKStarStepwiseAround
#print axioms PWS.LKStar.Stepwise.Around.fill
#print axioms PWS.LKStar.Stepwise.Around.go
#print axioms PWS.LKStar.Stepwise.Around.beat
#print axioms PWS.LKStar.Stepwise.Around.comp
#print axioms PWS.LKStar.Stepwise.Around.forward
#print axioms PWS.LKStar.Stepwise.Around.reflect
#print axioms PWS.LKStar.Stepwise.fire_children
#print axioms PWS.LKStar.Stepwise.nest_run
#print axioms PWS.LKStar.Stepwise.Nest.progress
#print axioms PWS.LKStar.Stepwise.nest_phase
#print axioms PWS.LKStar.Stepwise.turn_under
#print axioms PWS.LKStar.Stepwise.admit_under
#print axioms PWS.LKStar.Stepwise.trek_under
#print axioms PWS.LKStar.Stepwise.Meets.transfer
#print axioms PWS.LKStar.Stepwise.shift_transfer

-- LKStarStepwiseFresh
#print axioms PWS.LKStar.Stepwise.Holds.carry
#print axioms PWS.LKStar.Stepwise.Good.carry
#print axioms PWS.LKStar.Stepwise.Trail.carry
#print axioms PWS.LKStar.Stepwise.Renaming.of_same
#print axioms PWS.LKStar.Stepwise.Cast.carry

-- LKStarStepwiseNames
#print axioms PWS.LKStar.Stepwise.survivor_rename
#print axioms PWS.LKStar.Stepwise.book_recolour
#print axioms PWS.LKStar.Stepwise.reads_recolour
#print axioms PWS.LKStar.Stepwise.Match.alpha
#print axioms PWS.LKStar.Stepwise.Sided.renaming
#print axioms PWS.LKStar.Stepwise.Meets.renamed
#print axioms PWS.LKStar.Stepwise.Meets.redrawn
#print axioms PWS.LKStar.Stepwise.drawn_rename

-- LKStarStepwiseDamage
#print axioms PWS.LKStar.Stepwise.leafed_tree
#print axioms PWS.LKStar.Stepwise.shown_iff
#print axioms PWS.LKStar.Stepwise.Match.solid
#print axioms PWS.LKStar.Stepwise.Match.damaged
#print axioms PWS.LKStar.Stepwise.Around.silent
#print axioms PWS.LKStar.Stepwise.settled_iff
#print axioms PWS.LKStar.Stepwise.Faded.empty_fragment

-- LKStarStepwiseFiner
#print axioms PWS.LKStar.Stepwise.Sweep.count
#print axioms PWS.LKStar.Stepwise.calculate_count
#print axioms PWS.LKStar.Stepwise.rep_total
#print axioms PWS.LKStar.Stepwise.run_count
#print axioms PWS.LKStar.Stepwise.Turned.eight
#print axioms PWS.LKStar.Stepwise.Turned.twelve
#print axioms PWS.LKStar.Stepwise.Turned.outside
#print axioms PWS.LKStar.Stepwise.Turned.no_solve
#print axioms PWS.LKStar.Stepwise.no_unrestricted

-- LKStarStepwiseSocket
#print axioms PWS.LKStar.Stepwise.rep_bits
#print axioms PWS.LKStar.Stepwise.rep_same
#print axioms PWS.LKStar.Stepwise.Match.same
#print axioms PWS.LKStar.Stepwise.Match.sockets
#print axioms PWS.LKStar.Stepwise.Match.wrong_socket
