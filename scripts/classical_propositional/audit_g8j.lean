import ProofsWithoutSyntax

-- Axiom audit for G8j. Only propext, Classical.choice and Quot.sound are allowed.

-- LKStarUnweakened
#print axioms PWS.LKStar.Image.Plain.map
#print axioms PWS.LKStar.Image.unweakened_of_iso
#print axioms PWS.LKStar.Image.unweakened_iff_of_iso
#print axioms PWS.LKStar.Image.Unweakened.covers
#print axioms PWS.LKStar.Image.plain_extract

-- LKStarUnweakenedImage
#print axioms PWS.LKStar.Image.whole_annotate
#print axioms PWS.LKStar.Image.unweakened_weak
#print axioms PWS.LKStar.Image.unweakened_strong
#print axioms PWS.LKStar.Image.unweakened_iff
#print axioms PWS.LKStar.Image.unweakened_every
#print axioms PWS.LKStar.Image.unweakened_mixes_iff
#print axioms PWS.LKStar.Image.view_unweakened

-- LKStarUnweakenedCalculate
#print axioms PWS.LKStar.Hughes.loyal_calculate

-- LKStarUnweakenedCut
#print axioms PWS.LKStar.Unweakened.decoded
#print axioms PWS.LKStar.Unweakened.compose_unweakened
#print axioms PWS.LKStar.Unweakened.reduce
#print axioms PWS.LKStar.Unweakened.reduce_mixfree
#print axioms PWS.LKStar.Unweakened.reduce_links
#print axioms PWS.LKStar.Unweakened.reduce_derivation

-- LKStarUnweakenedTree
#print axioms PWS.LKStar.Unweakened.tag_unweakened
#print axioms PWS.LKStar.Unweakened.tag_joins
#print axioms PWS.LKStar.Unweakened.tag_covers
#print axioms PWS.LKStar.Unweakened.tag_strong
#print axioms PWS.LKStar.Unweakened.step_light
#print axioms PWS.LKStar.Unweakened.step_pure
#print axioms PWS.LKStar.Unweakened.run_light
#print axioms PWS.LKStar.Unweakened.run_pure
#print axioms PWS.LKStar.Unweakened.outcome_light
#print axioms PWS.LKStar.Unweakened.outcome_pure
#print axioms PWS.LKStar.Unweakened.start_light
#print axioms PWS.LKStar.Unweakened.start_pure
#print axioms PWS.LKStar.Unweakened.cut_elimination
#print axioms PWS.LKStar.Unweakened.cut_elimination_mix

-- LKStarUnweakenedExamples
#print axioms PWS.LKStar.Unweakened.one_side
#print axioms PWS.LKStar.Unweakened.mix_stays

-- LKStarUnweakenedGentzen
#print axioms PWS.LKStar.Unweakened.paper_iso
#print axioms PWS.LKStar.Unweakened.paper_iff
#print axioms PWS.LKStar.Unweakened.phase
#print axioms PWS.LKStar.Unweakened.program
#print axioms PWS.LKStar.Unweakened.send_dry
#print axioms PWS.LKStar.Unweakened.idle_branch

-- LKStarMendRoot
#print axioms PWS.LKStar.Mend.carry_at
#print axioms PWS.LKStar.Mend.conjoin_at
#print axioms PWS.LKStar.Mend.tight_at_iff
#print axioms PWS.LKStar.Mend.joinOK_iff
#print axioms PWS.LKStar.Mend.passes_iff

-- LKStarMendInvert
#print axioms PWS.LKStar.Mend.par_carry
#print axioms PWS.LKStar.Mend.invert_lax
#print axioms PWS.LKStar.Mend.invert_iso
#print axioms PWS.LKStar.Mend.invert_tight

-- LKStarMendTotal
#print axioms PWS.LKStar.Mend.reduce_domain
#print axioms PWS.LKStar.Mend.reduce_defined
#print axioms PWS.LKStar.Mend.repair_exists
#print axioms PWS.LKStar.Mend.Repair.passes
#print axioms PWS.LKStar.Mend.passes_iso
#print axioms PWS.LKStar.Mend.Repair.map
#print axioms PWS.LKStar.Mend.Repairs.map
#print axioms PWS.LKStar.Mend.Repairs.still
#print axioms PWS.LKStar.Mend.Repair.fewer
#print axioms PWS.LKStar.Mend.repair_terminates
#print axioms PWS.LKStar.Mend.repair_normal
#print axioms PWS.LKStar.Mend.repairs_exist
#print axioms PWS.LKStar.Mend.cut_literal
#print axioms PWS.LKStar.Mend.cut_compound
#print axioms PWS.LKStar.Mend.cut_agrees
#print axioms PWS.LKStar.Mend.cut_total
#print axioms PWS.LKStar.Mend.Cut.map
#print axioms PWS.LKStar.Mend.cut_congr
#print axioms PWS.LKStar.Mend.cut_joinOK
#print axioms PWS.LKStar.Mend.total_relation

-- LKStarSkewCompose
#print axioms PWS.LKStar.Opaque.image_clique
#print axioms PWS.LKStar.Opaque.skew_comp
#print axioms PWS.LKStar.Opaque.cotree

-- LKStarRefine
#print axioms PWS.LKStar.Opaque.Refine.push_iso
#print axioms PWS.LKStar.Opaque.Refine.push_passes
#print axioms PWS.LKStar.Opaque.linearize

-- LKStarOpaque
#print axioms PWS.LKStar.Opaque.glue
#print axioms PWS.LKStar.Opaque.shallow_of_reduce
#print axioms PWS.LKStar.Opaque.shallow_congr
#print axioms PWS.LKStar.Opaque.shallow_defined

-- LKStarOutsidePairs
#print axioms PWS.LKStar.Mend.Pairs.fails_once
#print axioms PWS.LKStar.Mend.Pairs.context_pair
#print axioms PWS.LKStar.Mend.Pairs.port_pair
#print axioms PWS.LKStar.Mend.Pairs.hughes_refuted

-- LKStarOutsideTree
#print axioms PWS.LKStar.CutTree.Free.State.frame
#print axioms PWS.LKStar.CutTree.Free.State.merged_target
#print axioms PWS.LKStar.CutTree.Free.State.installed
#print axioms PWS.LKStar.CutTree.Free.final_exists
#print axioms PWS.LKStar.CutTree.Free.Move.count
#print axioms PWS.LKStar.CutTree.Free.Move.merged
#print axioms PWS.LKStar.CutTree.Free.install_move
#print axioms PWS.LKStar.CutTree.Free.Steps.append
#print axioms PWS.LKStar.CutTree.Free.Steps.count
#print axioms PWS.LKStar.CutTree.Free.Steps.order
#print axioms PWS.LKStar.CutTree.Free.contract
#print axioms PWS.LKStar.CutTree.Free.termination
#print axioms PWS.LKStar.CutTree.Free.terminal_iff
#print axioms PWS.LKStar.CutTree.Free.normalize
#print axioms PWS.LKStar.CutTree.Free.continue_run
#print axioms PWS.LKStar.CutTree.Free.outcome_iff_order
#print axioms PWS.LKStar.CutTree.Free.cut_elimination
#print axioms PWS.LKStar.CutTree.Free.atCut_map
#print axioms PWS.LKStar.CutTree.Free.lift_step
#print axioms PWS.LKStar.CutTree.Free.lift_run
#print axioms PWS.LKStar.CutTree.Free.lift_outcome
#print axioms PWS.LKStar.CutTree.Free.order_classes
#print axioms PWS.LKStar.CutTree.Free.Move.clean
#print axioms PWS.LKStar.CutTree.Free.Steps.clean
#print axioms PWS.LKStar.CutTree.Free.Final.joinOK
#print axioms PWS.LKStar.CutTree.Free.outcome_images
#print axioms PWS.LKStar.CutTree.Free.cut_isTotal
#print axioms PWS.LKStar.CutTree.Free.cut_fair
#print axioms PWS.LKStar.CutTree.Free.cut_keeps
#print axioms PWS.LKStar.CutTree.Free.compound_step
#print axioms PWS.LKStar.CutTree.Free.compound_last
#print axioms PWS.LKStar.CutTree.Free.outcome_agrees
#print axioms PWS.LKStar.CutTree.Free.image_fails
