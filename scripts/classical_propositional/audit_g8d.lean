import ProofsWithoutSyntax

-- LKStarElementaryWires
#print axioms PWS.LKStar.Elementary.Forced.live
#print axioms PWS.LKStar.Elementary.touch_mono
#print axioms PWS.LKStar.Elementary.Forced.safe
#print axioms PWS.LKStar.Elementary.settled
#print axioms PWS.LKStar.Elementary.demand_mem
#print axioms PWS.LKStar.Elementary.need_mem
#print axioms PWS.LKStar.Elementary.Forced.mem
#print axioms PWS.LKStar.Elementary.Forced.decrease

-- LKStarElementaryCoordinates
#print axioms PWS.LKStar.Elementary.indexed_of_sound
#print axioms PWS.LKStar.Elementary.mate_exists
#print axioms PWS.LKStar.Elementary.same_index
#print axioms PWS.LKStar.Elementary.legal_coords
#print axioms PWS.LKStar.Elementary.Indexed.sound

-- LKStarElementaryTyping
#print axioms PWS.LKStar.Elementary.Typed.value
#print axioms PWS.LKStar.Elementary.Typed.link
#print axioms PWS.LKStar.Elementary.Typed.branch
#print axioms PWS.LKStar.Elementary.Typed.send_inv
#print axioms PWS.LKStar.Elementary.Typed.ret
#print axioms PWS.LKStar.Elementary.typed_start
#print axioms PWS.LKStar.Elementary.typed_expose
#print axioms PWS.LKStar.Elementary.typed_collect
#print axioms PWS.LKStar.Elementary.typed_wait
#print axioms PWS.LKStar.Elementary.typed_seal
#print axioms PWS.LKStar.Elementary.typed_fire
#print axioms PWS.LKStar.Elementary.typed_rebuild

-- LKStarElementaryPreserve
#print axioms PWS.LKStar.Elementary.marked_false
#print axioms PWS.LKStar.Elementary.marked_true
#print axioms PWS.LKStar.Elementary.marked_app
#print axioms PWS.LKStar.Elementary.Typed.zip_at
#print axioms PWS.LKStar.Elementary.Redex.typed
#print axioms PWS.LKStar.Elementary.Tick.typed

-- LKStarElementaryPaths
#print axioms PWS.LKStar.Elementary.forward
#print axioms PWS.LKStar.Elementary.step
#print axioms PWS.LKStar.Elementary.under
#print axioms PWS.LKStar.Elementary.both
#print axioms PWS.LKStar.Elementary.zip_steps
#print axioms PWS.LKStar.Elementary.clear_steps
#print axioms PWS.LKStar.Elementary.spin_steps
#print axioms PWS.LKStar.Elementary.rejoin_steps

-- LKStarElementaryInterface
#print axioms PWS.LKStar.Elementary.Open.wired
#print axioms PWS.LKStar.Elementary.Wired.inside
#print axioms PWS.LKStar.Elementary.Move.preserve
#print axioms PWS.LKStar.Elementary.path_preserve
#print axioms PWS.LKStar.Elementary.irreducible
#print axioms PWS.LKStar.Elementary.active_interface
#print axioms PWS.LKStar.Elementary.reserved_port
#print axioms PWS.LKStar.Elementary.outer_tree
#print axioms PWS.LKStar.Elementary.external
#print axioms PWS.LKStar.Elementary.Phase.plus

-- LKStarElementaryPairs
#print axioms PWS.LKStar.Elementary.Paired.of_eq
#print axioms PWS.LKStar.Elementary.Paired.append
#print axioms PWS.LKStar.Elementary.Paired.tensor
#print axioms PWS.LKStar.Elementary.Paired.merge
#print axioms PWS.LKStar.Elementary.Paired.ax
#print axioms PWS.LKStar.Elementary.paired

-- LKStarElementaryPrincipal
#print axioms PWS.LKStar.Elementary.copies_steps
#print axioms PWS.LKStar.Elementary.chain_steps
#print axioms PWS.LKStar.Elementary.principal_steps

-- LKStarElementarySimulation
#print axioms PWS.LKStar.Elementary.route_perm
#print axioms PWS.LKStar.Elementary.send_steps
#print axioms PWS.LKStar.Elementary.run_steps
#print axioms PWS.LKStar.Elementary.calculate_steps

-- LKStarElementaryAtomic
#print axioms PWS.LKStar.Elementary.Batch.draws_iff
#print axioms PWS.LKStar.Elementary.Batch.new_bank
#print axioms PWS.LKStar.Elementary.Batch.fresh
#print axioms PWS.LKStar.Elementary.Batch.complete
#print axioms PWS.LKStar.Elementary.Batch.fill
#print axioms PWS.LKStar.Elementary.splice_iff
#print axioms PWS.LKStar.Elementary.duplicate
#print axioms PWS.LKStar.Elementary.erase
#print axioms PWS.LKStar.Elementary.identity_left
#print axioms PWS.LKStar.Elementary.identity_right
#print axioms PWS.LKStar.Elementary.grid

-- LKStarElementaryEdge
#print axioms PWS.LKStar.Elementary.chart_steps
#print axioms PWS.LKStar.Elementary.large_local
#print axioms PWS.LKStar.Elementary.Represents.self
#print axioms PWS.LKStar.Elementary.literal_local
#print axioms PWS.LKStar.Elementary.reduce_local
#print axioms PWS.LKStar.Elementary.Replace.target
#print axioms PWS.LKStar.Elementary.phase_local
#print axioms PWS.LKStar.Elementary.simulate
#print axioms PWS.LKStar.Elementary.simulate_plus
#print axioms PWS.LKStar.Elementary.any_edge

-- LKStarElementaryRuns
#print axioms PWS.LKStar.Elementary.simulate_trace
#print axioms PWS.LKStar.Elementary.Stages.path
#print axioms PWS.LKStar.Elementary.simulate_run
#print axioms PWS.LKStar.Elementary.Reach.path
#print axioms PWS.LKStar.Elementary.simulate_attains
#print axioms PWS.LKStar.Elementary.normal
#print axioms PWS.LKStar.Elementary.prescribed_result
#print axioms PWS.LKStar.Elementary.weak_normalization
#print axioms PWS.LKStar.Elementary.zero

-- LKStarElementaryMeaning
#print axioms PWS.LKStar.Elementary.read_one
#print axioms PWS.LKStar.Elementary.read_two
#print axioms PWS.LKStar.Elementary.read_collect
#print axioms PWS.LKStar.Elementary.read_expose

-- LKStarElementaryConverse
#print axioms PWS.LKStar.Elementary.Redex.back
#print axioms PWS.LKStar.Elementary.Tick.back
#print axioms PWS.LKStar.Elementary.steps_back
#print axioms PWS.LKStar.Elementary.steps_iff
#print axioms PWS.LKStar.Elementary.loss_iff

-- LKStarElementaryReflection
#print axioms PWS.LKStar.Elementary.from_chart
#print axioms PWS.LKStar.Elementary.from_copies
#print axioms PWS.LKStar.Elementary.result_of_reps
#print axioms PWS.LKStar.Elementary.literal_back
#print axioms PWS.LKStar.Elementary.Local.reflect
#print axioms PWS.LKStar.Elementary.phase_iff
#print axioms PWS.LKStar.Elementary.stages_iff
#print axioms PWS.LKStar.Elementary.forest_stages_iff
#print axioms PWS.LKStar.Elementary.reach_iff
#print axioms PWS.LKStar.Elementary.attains_iff

-- LKStarElementaryEndpoints
#print axioms PWS.LKStar.Elementary.returns
#print axioms PWS.LKStar.Elementary.path_iff
#print axioms PWS.LKStar.Elementary.final_order
#print axioms PWS.LKStar.Elementary.Counted.path
#print axioms PWS.LKStar.Elementary.with_inside
#print axioms PWS.LKStar.Elementary.Stages.length
#print axioms PWS.LKStar.Elementary.classes_eq
#print axioms PWS.LKStar.Elementary.class_counts
#print axioms PWS.LKStar.Elementary.proper_subset

-- LKStarElementaryTransport
#print axioms PWS.LKStar.Elementary.node_trans
#print axioms PWS.LKStar.Elementary.Represents.map
#print axioms PWS.LKStar.Elementary.PortsAt.map
#print axioms PWS.LKStar.Elementary.Open.map
#print axioms PWS.LKStar.Elementary.Wired.map
#print axioms PWS.LKStar.Elementary.same_refl
#print axioms PWS.LKStar.Elementary.same_trans
#print axioms PWS.LKStar.Elementary.Iso.refl
#print axioms PWS.LKStar.Elementary.Iso.symm
#print axioms PWS.LKStar.Elementary.Iso.trans
#print axioms PWS.LKStar.Elementary.Iso.wf
#print axioms PWS.LKStar.Elementary.Replace.merged
#print axioms PWS.LKStar.Elementary.Replace.map
#print axioms PWS.LKStar.Elementary.step_transport
#print axioms PWS.LKStar.Elementary.path_transport
#print axioms PWS.LKStar.Elementary.phase_transport
#print axioms PWS.LKStar.Elementary.outcomes_transport

-- LKStarElementaryNaming
#print axioms PWS.LKStar.Elementary.Box.finite
#print axioms PWS.LKStar.Elementary.finite_shell
#print axioms PWS.LKStar.Elementary.finite_store
#print axioms PWS.LKStar.Elementary.Named.label
#print axioms PWS.LKStar.Elementary.Named.relation
#print axioms PWS.LKStar.Elementary.Named.equivariant
#print axioms PWS.LKStar.Elementary.Named.transport
#print axioms PWS.LKStar.Elementary.Named.paths
#print axioms PWS.LKStar.Elementary.Named.simulate_named

-- LKStarElementaryClose
#print axioms PWS.LKStar.Elementary.Represents.join
#print axioms PWS.LKStar.Elementary.batch_readout
#print axioms PWS.LKStar.Elementary.PortsAt.readout
#print axioms PWS.LKStar.Elementary.Open.completes
#print axioms PWS.LKStar.Elementary.Open.readout
#print axioms PWS.LKStar.Elementary.Readout.determined
#print axioms PWS.LKStar.Elementary.can_close
#print axioms PWS.LKStar.Elementary.finish_unique
#print axioms PWS.LKStar.Elementary.complete_opening

-- LKStarElementaryLoss
#print axioms PWS.LKStar.Elementary.remove_wf
#print axioms PWS.LKStar.Elementary.remove_contains
#print axioms PWS.LKStar.Elementary.remove_normal
#print axioms PWS.LKStar.Elementary.Independent.closed
#print axioms PWS.LKStar.Elementary.slices_at
#print axioms PWS.LKStar.Elementary.loss_exact
#print axioms PWS.LKStar.Elementary.independent_pair

-- LKStarElementaryCheckpoints
#print axioms PWS.LKStar.Elementary.visible_tree
#print axioms PWS.LKStar.Elementary.visible_at
#print axioms PWS.LKStar.Elementary.visible_iff
#print axioms PWS.LKStar.Elementary.Phase.ports
#print axioms PWS.LKStar.Elementary.Phase.off
#print axioms PWS.LKStar.Elementary.phase_result_iff
#print axioms PWS.LKStar.Elementary.stable_normal_iff
#print axioms PWS.LKStar.Elementary.Stages.transport
#print axioms PWS.LKStar.Elementary.simulate_iso_trace

-- LKStarElementaryDistinct
#print axioms PWS.LKStar.Elementary.Fresh.simple
#print axioms PWS.LKStar.Elementary.SimpleRow.append
#print axioms PWS.LKStar.Elementary.simple_nil
#print axioms PWS.LKStar.Elementary.Fresh.parts
#print axioms PWS.LKStar.Elementary.Fresh.perm
#print axioms PWS.LKStar.Elementary.Fresh.tags
#print axioms PWS.LKStar.Elementary.Fresh.openTensor
#print axioms PWS.LKStar.Elementary.Fresh.closeTensor
#print axioms PWS.LKStar.Elementary.fresh_sum
#print axioms PWS.LKStar.Elementary.Fresh.drop
#print axioms PWS.LKStar.Elementary.fold_bag
#print axioms PWS.LKStar.Elementary.zip_bag
#print axioms PWS.LKStar.Elementary.fresh_collect

-- LKStarElementarySuspended
#print axioms PWS.LKStar.Elementary.Separated.simple
#print axioms PWS.LKStar.Elementary.send_return
#print axioms PWS.LKStar.Elementary.separate_expose
#print axioms PWS.LKStar.Elementary.separate_collect
#print axioms PWS.LKStar.Elementary.separate_merge
#print axioms PWS.LKStar.Elementary.loss_return
#print axioms PWS.LKStar.Elementary.separate_brokenL
#print axioms PWS.LKStar.Elementary.separate_brokenR

-- LKStarElementarySeparation
#print axioms PWS.LKStar.Elementary.fresh_blanks
#print axioms PWS.LKStar.Elementary.separate_cut_start
#print axioms PWS.LKStar.Elementary.separate_mix
#print axioms PWS.LKStar.Elementary.separate_rebuild
#print axioms PWS.LKStar.Elementary.separate_weave
#print axioms PWS.LKStar.Elementary.separate_clear
#print axioms PWS.LKStar.Elementary.Redex.separated

-- LKStarElementaryIntegrity
#print axioms PWS.LKStar.Elementary.Tick.separated
#print axioms PWS.LKStar.Elementary.Move.intact
#print axioms PWS.LKStar.Elementary.intact_path
#print axioms PWS.LKStar.Elementary.simple_cells
#print axioms PWS.LKStar.Elementary.chart_determined
#print axioms PWS.LKStar.Elementary.Batch.partial_drawing

-- LKStarElementaryBudget
#print axioms PWS.LKStar.Elementary.fire_budget
#print axioms PWS.LKStar.Elementary.Redex.ranked
#print axioms PWS.LKStar.Elementary.Tick.ranked

-- LKStarElementaryResume
#print axioms PWS.LKStar.Elementary.no_sockets
#print axioms PWS.LKStar.Elementary.resume_unary
#print axioms PWS.LKStar.Elementary.resume_binary
#print axioms PWS.LKStar.Elementary.resume_cut
#print axioms PWS.LKStar.Elementary.resume_zip
#print axioms PWS.LKStar.Elementary.resume_joint
#print axioms PWS.LKStar.Elementary.resume_loss

-- LKStarElementaryProgress
#print axioms PWS.LKStar.Elementary.panel_progress
#print axioms PWS.LKStar.Elementary.Open.ranked
#print axioms PWS.LKStar.Elementary.Inside.ranked
#print axioms PWS.LKStar.Elementary.inside_progress
#print axioms PWS.LKStar.Elementary.started
#print axioms PWS.LKStar.Elementary.active_progress
#print axioms PWS.LKStar.Elementary.reachable_normal_iff
#print axioms PWS.LKStar.Elementary.finite_maximal

-- LKStarElementaryLimits
#print axioms PWS.LKStar.Elementary.return_proper
#print axioms PWS.LKStar.Elementary.send_returns_iff
#print axioms PWS.LKStar.Elementary.extra_step
#print axioms PWS.LKStar.Elementary.extra_no_return
#print axioms PWS.LKStar.Elementary.linked_limits

-- LKStarElementaryProper
#print axioms PWS.LKStar.Elementary.Reads.proper
#print axioms PWS.LKStar.Elementary.proper_before_done
#print axioms PWS.LKStar.Elementary.proper_inside_iff
#print axioms PWS.LKStar.Elementary.finish_done
#print axioms PWS.LKStar.Elementary.active_proper
#print axioms PWS.LKStar.Elementary.proper_phase_iff
