import ProofsWithoutSyntax

/- Run with `lake env lean scripts/classical_propositional/audit_g8c.lean` after the default build.
This checks all named theorems and lemmas in the G8c modules. -/

-- LKStarTreeGraph
#print axioms PWS.LKStar.CutTree.Walk.induce
#print axioms PWS.LKStar.CutTree.Walk.equiv
#print axioms PWS.LKStar.CutTree.Walk.mono
#print axioms PWS.LKStar.CutTree.Walk.invariant
#print axioms PWS.LKStar.CutTree.IsTree.separate
#print axioms PWS.LKStar.CutTree.linked_initial
#print axioms PWS.LKStar.CutTree.IsTree.linked_final
#print axioms PWS.LKStar.CutTree.block_eq
#print axioms PWS.LKStar.CutTree.blocks_finite
#print axioms PWS.LKStar.CutTree.IsTree.one_block
#print axioms PWS.LKStar.CutTree.IsTree.residual_tree
#print axioms PWS.LKStar.CutTree.Touch.left
#print axioms PWS.LKStar.CutTree.Touch.right
#print axioms PWS.LKStar.CutTree.Touch.along
#print axioms PWS.LKStar.CutTree.linked_erase
#print axioms PWS.LKStar.CutTree.Touch.merged
#print axioms PWS.LKStar.CutTree.merge_iff
#print axioms PWS.LKStar.CutTree.merged_iff

-- LKStarTreeTag
#print axioms PWS.LKStar.CutTree.tag_eq
#print axioms PWS.LKStar.CutTree.tagged_at
#print axioms PWS.LKStar.CutTree.tagged_live
#print axioms PWS.LKStar.CutTree.tagged_target
#print axioms PWS.LKStar.CutTree.tagSite_spec
#print axioms PWS.LKStar.CutTree.tagSite_bijective
#print axioms PWS.LKStar.CutTree.tagSite_adj
#print axioms PWS.LKStar.CutTree.tag_row
#print axioms PWS.LKStar.CutTree.tagProof_join
#print axioms PWS.LKStar.CutTree.tagProof_iso

-- LKStarTreeBoundary
#print axioms PWS.LKStar.CutTree.seq_ext
#print axioms PWS.LKStar.CutTree.Diagram.port_eq
#print axioms PWS.LKStar.CutTree.Diagram.live_port
#print axioms PWS.LKStar.CutTree.Diagram.live_erase
#print axioms PWS.LKStar.CutTree.Diagram.collect_spec
#print axioms PWS.LKStar.CutTree.Diagram.scope_spec
#print axioms PWS.LKStar.CutTree.Diagram.scope_at
#print axioms PWS.LKStar.CutTree.Diagram.external_spec
#print axioms PWS.LKStar.CutTree.Diagram.scope_initial
#print axioms PWS.LKStar.CutTree.Diagram.scope_final
#print axioms PWS.LKStar.CutTree.Diagram.scope_incomp
#print axioms PWS.LKStar.CutTree.Diagram.scope_congr
#print axioms PWS.LKStar.CutTree.Diagram.port_at
#print axioms PWS.LKStar.CutTree.Diagram.owner
#print axioms PWS.LKStar.CutTree.Diagram.scope_disjoint
#print axioms PWS.LKStar.CutTree.Diagram.not_other
#print axioms PWS.LKStar.CutTree.Diagram.scope_off
#print axioms PWS.LKStar.CutTree.Diagram.keep_side
#print axioms PWS.LKStar.CutTree.Diagram.frame

-- LKStarTreeState
#print axioms PWS.LKStar.CutTree.Node.own
#print axioms PWS.LKStar.CutTree.Node.has_of_eq
#print axioms PWS.LKStar.CutTree.Node.Has.images
#print axioms PWS.LKStar.CutTree.State.current_block
#print axioms PWS.LKStar.CutTree.State.tree
#print axioms PWS.LKStar.CutTree.State.occurs
#print axioms PWS.LKStar.CutTree.State.unique_owner
#print axioms PWS.LKStar.CutTree.State.boundary
#print axioms PWS.LKStar.CutTree.State.port
#print axioms PWS.LKStar.CutTree.State.unique_port
#print axioms PWS.LKStar.CutTree.State.frame
#print axioms PWS.LKStar.CutTree.State.merged_target
#print axioms PWS.LKStar.CutTree.State.installed
#print axioms PWS.LKStar.CutTree.State.end_target
#print axioms PWS.LKStar.CutTree.State.end_node

-- LKStarTreeStep
#print axioms PWS.LKStar.CutTree.State.final
#print axioms PWS.LKStar.CutTree.Final.images
#print axioms PWS.LKStar.CutTree.Move.names
#print axioms PWS.LKStar.CutTree.Move.count
#print axioms PWS.LKStar.CutTree.Move.merged
#print axioms PWS.LKStar.CutTree.Move.ports
#print axioms PWS.LKStar.CutTree.Move.removed
#print axioms PWS.LKStar.CutTree.install_move
#print axioms PWS.LKStar.CutTree.atCut_has
#print axioms PWS.LKStar.CutTree.step_iff
#print axioms PWS.LKStar.CutTree.contract
#print axioms PWS.LKStar.CutTree.State.last_frame
#print axioms PWS.LKStar.CutTree.two_node_iff

-- LKStarTreeRun
#print axioms PWS.LKStar.CutTree.order_iff
#print axioms PWS.LKStar.CutTree.order_nil
#print axioms PWS.LKStar.CutTree.order_cons
#print axioms PWS.LKStar.CutTree.Steps.append
#print axioms PWS.LKStar.CutTree.Steps.count
#print axioms PWS.LKStar.CutTree.Steps.remaining
#print axioms PWS.LKStar.CutTree.Steps.order
#print axioms PWS.LKStar.CutTree.Steps.finished
#print axioms PWS.LKStar.CutTree.terminal_iff
#print axioms PWS.LKStar.CutTree.termination
#print axioms PWS.LKStar.CutTree.maximal
#print axioms PWS.LKStar.CutTree.normalize
#print axioms PWS.LKStar.CutTree.continue_run
#print axioms PWS.LKStar.CutTree.outcome_iff_order
#print axioms PWS.LKStar.CutTree.Outcome.images
#print axioms PWS.LKStar.CutTree.cut_elimination
#print axioms PWS.LKStar.CutTree.zero_edges

-- LKStarTreeIso
#print axioms PWS.LKStar.CutTree.Node.Iso.refl
#print axioms PWS.LKStar.CutTree.Node.Iso.symm
#print axioms PWS.LKStar.CutTree.Node.Iso.data
#print axioms PWS.LKStar.CutTree.atCut_congr
#print axioms PWS.LKStar.CutTree.Same.symm
#print axioms PWS.LKStar.CutTree.same_start
#print axioms PWS.LKStar.CutTree.lift_step
#print axioms PWS.LKStar.CutTree.lift_run
#print axioms PWS.LKStar.CutTree.Same.final
#print axioms PWS.LKStar.CutTree.Same.transport
#print axioms PWS.LKStar.CutTree.Same.classes
#print axioms PWS.LKStar.CutTree.Attains.images
#print axioms PWS.LKStar.CutTree.fixed_order_classes
#print axioms PWS.LKStar.CutTree.all_order_classes

-- LKStarTreeForest
#print axioms PWS.LKStar.CutTree.step_forest
#print axioms PWS.LKStar.CutTree.step_certificate
#print axioms PWS.LKStar.CutTree.trace_iff
#print axioms PWS.LKStar.CutTree.trace_forest
#print axioms PWS.LKStar.CutTree.forest_compatibility
#print axioms PWS.LKStar.CutTree.normalization

-- LKStarTreeExact
#print axioms PWS.LKStar.CutTree.collapse_bijective
#print axioms PWS.LKStar.CutTree.component_drop
#print axioms PWS.LKStar.CutTree.component_count
#print axioms PWS.LKStar.CutTree.Diagram.external_target
#print axioms PWS.LKStar.CutTree.State.node_eq_iff
#print axioms PWS.LKStar.CutTree.State.external_owner
#print axioms PWS.LKStar.CutTree.two_components_iff
#print axioms PWS.LKStar.CutTree.two_components
#print axioms PWS.LKStar.CutTree.Final.unique
#print axioms PWS.LKStar.CutTree.maximal_from_input
#print axioms PWS.LKStar.CutTree.realizations

-- LKStarTreeFibre
#print axioms PWS.LKStar.CutTree.iso_hits
#print axioms PWS.LKStar.CutTree.iso_size
#print axioms PWS.LKStar.CutTree.tag_hits
#print axioms PWS.LKStar.CutTree.Fibre.signed_card
#print axioms PWS.LKStar.CutTree.Fibre.partition
#print axioms PWS.LKStar.CutTree.Fibre.from_left
#print axioms PWS.LKStar.CutTree.Fibre.right_bijective
#print axioms PWS.LKStar.CutTree.Fibre.right_hits
#print axioms PWS.LKStar.CutTree.Fibre.moved_sign
#print axioms PWS.LKStar.CutTree.Fibre.old_proj
#print axioms PWS.LKStar.CutTree.Fibre.new_proj
#print axioms PWS.LKStar.CutTree.Fibre.left_bijective
#print axioms PWS.LKStar.CutTree.Fibre.left_hits

-- LKStarTreeEffect
#print axioms PWS.LKStar.CutTree.Fibre.single
#print axioms PWS.LKStar.CutTree.Fibre.other
#print axioms PWS.LKStar.CutTree.Fibre.fed
#print axioms PWS.LKStar.CutTree.Node.Has.size
#print axioms PWS.LKStar.CutTree.Node.Has.mass
#print axioms PWS.LKStar.CutTree.effect
#print axioms PWS.LKStar.CutTree.effects
#print axioms PWS.LKStar.CutTree.step_effects
#print axioms PWS.LKStar.CutTree.allows
#print axioms PWS.LKStar.CutTree.choose_effects

-- LKStarTreeExample
#print axioms PWS.LKStar.CutTree.Example.path_tree
#print axioms PWS.LKStar.CutTree.Example.roots
#print axioms PWS.LKStar.CutTree.Example.local_target
#print axioms PWS.LKStar.CutTree.Example.slot_spec
#print axioms PWS.LKStar.CutTree.Example.isolated
#print axioms PWS.LKStar.CutTree.Example.proof_ok
#print axioms PWS.LKStar.CutTree.Example.initial_size
#print axioms PWS.LKStar.CutTree.Example.initial_hits
#print axioms PWS.LKStar.CutTree.Example.input_spec

-- LKStarTreeExampleData
#print axioms PWS.LKStar.CutTree.Example.external_at
#print axioms PWS.LKStar.CutTree.Example.external_list
#print axioms PWS.LKStar.CutTree.Example.at_home
#print axioms PWS.LKStar.CutTree.Example.has_a
#print axioms PWS.LKStar.CutTree.Example.has_b
#print axioms PWS.LKStar.CutTree.Example.sizes
#print axioms PWS.LKStar.CutTree.Example.left_p
#print axioms PWS.LKStar.CutTree.Example.middle_n
#print axioms PWS.LKStar.CutTree.Example.middle_p
#print axioms PWS.LKStar.CutTree.Example.right_n
#print axioms PWS.LKStar.CutTree.Example.middle_a
#print axioms PWS.LKStar.CutTree.Example.right_b
#print axioms PWS.LKStar.CutTree.Example.middle_feeds
#print axioms PWS.LKStar.CutTree.Example.middle_n_live
#print axioms PWS.LKStar.CutTree.Example.middle_p_live
#print axioms PWS.LKStar.CutTree.Example.a_live
#print axioms PWS.LKStar.CutTree.Example.b_live

-- LKStarTreeFirst
#print axioms PWS.LKStar.CutTree.Example.left_size
#print axioms PWS.LKStar.CutTree.Example.middle_size
#print axioms PWS.LKStar.CutTree.Example.right_size
#print axioms PWS.LKStar.CutTree.Example.e_pending
#print axioms PWS.LKStar.CutTree.Example.e_far
#print axioms PWS.LKStar.CutTree.Example.e_same
#print axioms PWS.LKStar.CutTree.Example.e_copy_middle
#print axioms PWS.LKStar.CutTree.Example.e_copy_left
#print axioms PWS.LKStar.CutTree.Example.after_e
#print axioms PWS.LKStar.CutTree.Example.realize_e
#print axioms PWS.LKStar.CutTree.Example.f_far
#print axioms PWS.LKStar.CutTree.Example.after_f

-- LKStarTreeSecond
#print axioms PWS.LKStar.CutTree.Example.ef_copy_R
#print axioms PWS.LKStar.CutTree.Example.ef_copy_LM
#print axioms PWS.LKStar.CutTree.Example.ef_second
#print axioms PWS.LKStar.CutTree.Example.ef_realize
#print axioms PWS.LKStar.CutTree.Example.fe_copy_MR
#print axioms PWS.LKStar.CutTree.Example.fe_copy_L
#print axioms PWS.LKStar.CutTree.Example.fe_second
#print axioms PWS.LKStar.CutTree.Example.fe_realize

-- LKStarTreeOrder
#print axioms PWS.LKStar.CutTree.Example.Counts.tally
#print axioms PWS.LKStar.CutTree.Example.finish
#print axioms PWS.LKStar.CutTree.Example.ef_order
#print axioms PWS.LKStar.CutTree.Example.fe_order
#print axioms PWS.LKStar.CutTree.Example.realize_ef
#print axioms PWS.LKStar.CutTree.Example.realize_fe
#print axioms PWS.LKStar.CutTree.Example.two_steps
#print axioms PWS.LKStar.CutTree.Example.all_ef
#print axioms PWS.LKStar.CutTree.Example.all_fe
#print axioms PWS.LKStar.CutTree.Example.ef_table
#print axioms PWS.LKStar.CutTree.Example.fe_table
#print axioms PWS.LKStar.CutTree.Example.ef_ten
#print axioms PWS.LKStar.CutTree.Example.fe_vertices
#print axioms PWS.LKStar.CutTree.Example.fe_no_ten
#print axioms PWS.LKStar.CutTree.Example.order_dependence
#print axioms PWS.LKStar.CutTree.Example.distinct_sets

-- LKStarTreeView
#print axioms PWS.LKStar.CutTree.record_at_cell
#print axioms PWS.LKStar.CutTree.picture_hits
#print axioms PWS.LKStar.CutTree.view_hits
#print axioms PWS.LKStar.CutTree.tag_enum
#print axioms PWS.LKStar.CutTree.tag_view

-- LKStarTreeCalculate
#print axioms PWS.LKStar.CutTree.Display.size
#print axioms PWS.LKStar.CutTree.Display.mass
#print axioms PWS.LKStar.CutTree.display_start
#print axioms PWS.LKStar.CutTree.calculated_step
#print axioms PWS.LKStar.CutTree.erased_effect

-- LKStarTreeAttach
#print axioms PWS.LKStar.CutTree.Attached.positions
#print axioms PWS.LKStar.CutTree.Attached.independent
#print axioms PWS.LKStar.CutTree.Attached.third_check
#print axioms PWS.LKStar.CutTree.Attached.tree
#print axioms PWS.LKStar.CutTree.Attached.targets
#print axioms PWS.LKStar.CutTree.Attached.pending
#print axioms PWS.LKStar.CutTree.Attached.finish
#print axioms PWS.LKStar.CutTree.Attached.far
#print axioms PWS.LKStar.CutTree.Attached.extra_data

-- LKStarTreeLost
#print axioms PWS.LKStar.CutTree.Attached.inputsA
#print axioms PWS.LKStar.CutTree.Attached.lose
#print axioms PWS.LKStar.CutTree.Attached.blank
#print axioms PWS.LKStar.CutTree.Attached.erase_extra
#print axioms PWS.LKStar.CutTree.Attached.lost_example

-- LKStarTreeCopied
#print axioms PWS.LKStar.CutTree.Attached.inputsC
#print axioms PWS.LKStar.CutTree.Attached.double_port
#print axioms PWS.LKStar.CutTree.Attached.ten_or_twelve
#print axioms PWS.LKStar.CutTree.Attached.final_counts
#print axioms PWS.LKStar.CutTree.Attached.copied_example

-- LKStarTreeLiteral
#print axioms PWS.LKStar.CutTree.LiteralTarget.no_edge
#print axioms PWS.LKStar.CutTree.LiteralTarget.site_eq
#print axioms PWS.LKStar.CutTree.LiteralTarget.formula
#print axioms PWS.LKStar.CutTree.LiteralTarget.selected_card
#print axioms PWS.LKStar.CutTree.LiteralTarget.selected_sites
#print axioms PWS.LKStar.CutTree.LiteralTarget.match_pairs
#print axioms PWS.LKStar.CutTree.LiteralTarget.iso_iff

-- LKStarTreeNegative
#print axioms PWS.LKStar.CutTree.Example.keep_one
#print axioms PWS.LKStar.CutTree.Example.both_negatives
#print axioms PWS.LKStar.CutTree.Example.Negatives.transport

-- LKStarTreeClasses
#print axioms PWS.LKStar.CutTree.Example.locate
#print axioms PWS.LKStar.CutTree.Example.literals
#print axioms PWS.LKStar.CutTree.Example.same_row
#print axioms PWS.LKStar.CutTree.Example.ef_classes
#print axioms PWS.LKStar.CutTree.Example.fe_classes
#print axioms PWS.LKStar.CutTree.Example.proper_subset
#print axioms PWS.LKStar.CutTree.Example.class_eq
#print axioms PWS.LKStar.CutTree.Example.class_count
#print axioms PWS.LKStar.CutTree.Example.class_counts
