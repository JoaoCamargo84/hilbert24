import ProofsWithoutSyntax

-- Axiom audit for G8i. Only propext, Classical.choice and Quot.sound are allowed.

-- LKStarMcKinleyTight
#print axioms PWS.LKStar.Hughes.Linking.tight_iff
#print axioms PWS.LKStar.Hughes.joinOK_iff_tight

-- LKStarMcKinleyPreserve
#print axioms PWS.LKStar.Hughes.Linking.Tight.keep
#print axioms PWS.LKStar.Hughes.Linking.Tight.carry
#print axioms PWS.LKStar.Hughes.Linking.Tight.project
#print axioms PWS.LKStar.Hughes.Linking.Tight.opened
#print axioms PWS.LKStar.Hughes.Linking.Tight.conjoin
#print axioms PWS.LKStar.Hughes.Linking.Tight.graft
#print axioms PWS.LKStar.Hughes.Linking.Tight.literal
#print axioms PWS.LKStar.Hughes.Linking.Tight.reduceOr
#print axioms PWS.LKStar.Hughes.Linking.Tight.reduceAnd
#print axioms PWS.LKStar.Hughes.Cut.tight
#print axioms PWS.LKStar.Hughes.Step.tight
#print axioms PWS.LKStar.Hughes.Run.tight
#print axioms PWS.LKStar.Hughes.Outcome.joinOK
#print axioms PWS.LKStar.Hughes.eliminate_joinOK

-- LKStarMcKinleyClaim
#print axioms PWS.LKStar.Hughes.eliminate_weak
#print axioms PWS.LKStar.Hughes.eliminate_full
#print axioms PWS.LKStar.Hughes.eliminate_strong
#print axioms PWS.LKStar.Hughes.eliminate_free
#print axioms PWS.LKStar.Hughes.free_iff
#print axioms PWS.LKStar.Hughes.Examples.claim_mixfree
#print axioms PWS.LKStar.Hughes.Examples.claim_late

-- LKStarMcKinleyFigure
#print axioms PWS.LKStar.Hughes.Figure.size
#print axioms PWS.LKStar.Hughes.Figure.fails
#print axioms PWS.LKStar.Hughes.Figure.covers
#print axioms PWS.LKStar.Hughes.Figure.no_sequent_proof

-- LKStarCarbone
#print axioms PWS.LKStar.Hughes.Carbone.Fig5.not_surjective
#print axioms PWS.LKStar.Hughes.Carbone.Links.no_joinOK
#print axioms PWS.LKStar.Hughes.Carbone.Links.construction_fails

-- LKStarMcKinleyAlternate
#print axioms PWS.LKStar.McKinley.Alternating.induced

-- LKStarMcKinleyShape
#print axioms PWS.LKStar.McKinley.Shape.sides
#print axioms PWS.LKStar.McKinley.Shape.endless
#print axioms PWS.LKStar.McKinley.Shape.alternating_of_closed
#print axioms PWS.LKStar.McKinley.Shape.not_correct_of_matching
#print axioms PWS.LKStar.McKinley.Shape.correct_iff

-- LKStarMcKinleyNodes
#print axioms PWS.LKStar.McKinley.link_iff

-- LKStarMcKinleyCorrect
#print axioms PWS.LKStar.McKinley.correct_iff_nice
#print axioms PWS.LKStar.McKinley.theorem49
#print axioms PWS.LKStar.McKinley.presents_unique
#print axioms PWS.LKStar.McKinley.correct_iff_annals
#print axioms PWS.LKStar.McKinley.tests_of_presents

-- LKStarMcKinleyArms
#print axioms PWS.LKStar.McKinley.link_iff_side
#print axioms PWS.LKStar.McKinley.sides
#print axioms PWS.LKStar.McKinley.alternating_of_matching
#print axioms PWS.LKStar.McKinley.nice_iff_cycle

-- LKStarMcKinleyTrees
#print axioms PWS.LKStar.McKinley.labelled_iff

-- LKStarMcKinleyRuns
#print axioms PWS.LKStar.McKinley.Doubling.no_cycle

-- LKStarMcKinleyNets
#print axioms PWS.LKStar.McKinley.turn_raw
#print axioms PWS.LKStar.McKinley.logical_raw
#print axioms PWS.LKStar.McKinley.delete_raw
#print axioms PWS.LKStar.McKinley.yank_raw
#print axioms PWS.LKStar.McKinley.contraction_raw

-- LKStarMcKinleySteps
#print axioms PWS.LKStar.McKinley.State.good_iff
#print axioms PWS.LKStar.McKinley.State.Good.sound
#print axioms PWS.LKStar.McKinley.Step.conclusion
#print axioms PWS.LKStar.McKinley.Step.closure
#print axioms PWS.LKStar.McKinley.Step.good
#print axioms PWS.LKStar.McKinley.Steps.good
#print axioms PWS.LKStar.McKinley.Steps.conclusion
#print axioms PWS.LKStar.McKinley.Steps.closure

-- LKStarMcKinleyReach
#print axioms PWS.LKStar.McKinley.start_good
#print axioms PWS.LKStar.McKinley.Reaches.joinOK
#print axioms PWS.LKStar.McKinley.Grid.Keeps.step
#print axioms PWS.LKStar.McKinley.Grid.Keeps.steps
#print axioms PWS.LKStar.McKinley.Grid.not_reached
#print axioms PWS.LKStar.McKinley.Grid.g8b_not_mckinley

-- LKStarMcKinleySmaller
#print axioms PWS.LKStar.McKinley.Smaller.steps
#print axioms PWS.LKStar.McKinley.Smaller.frame
#print axioms PWS.LKStar.McKinley.Smaller.mckinley_not_g8b

-- LKStarMcKinleyKingdom
#print axioms PWS.LKStar.McKinley.raw_induction
#print axioms PWS.LKStar.McKinley.exists_free
#print axioms PWS.LKStar.McKinley.exists_top

-- LKStarMcKinleyEmpire
#print axioms PWS.LKStar.McKinley.subnet_inter
#print axioms PWS.LKStar.McKinley.kingdom_subnet
#print axioms PWS.LKStar.McKinley.exists_delete

-- LKStarMcKinleyStrategy
#print axioms PWS.LKStar.McKinley.Move.steps
#print axioms PWS.LKStar.McKinley.Move.good
#print axioms PWS.LKStar.McKinley.Move.region

-- LKStarMcKinleyNormal
#print axioms PWS.LKStar.McKinley.Move.less
#print axioms PWS.LKStar.McKinley.terminates

-- LKStarMcKinleyLemma60
#print axioms PWS.LKStar.McKinley.progress
#print axioms PWS.LKStar.McKinley.stops_iff
#print axioms PWS.LKStar.McKinley.empties
#print axioms PWS.LKStar.McKinley.exists_minimal
#print axioms PWS.LKStar.McKinley.lemma60
#print axioms PWS.LKStar.McKinley.theorem61
#print axioms PWS.LKStar.McKinley.normalizes

-- LKStarMcKinleyPaths
#print axioms PWS.LKStar.McKinley.Shape.inside_of_convex
#print axioms PWS.LKStar.McKinley.Shape.convex_of_inside
#print axioms PWS.LKStar.McKinley.Shape.inside_iff

-- LKStarMcKinleyDef32
#print axioms PWS.LKStar.McKinley.def32_iff
#print axioms PWS.LKStar.McKinley.subnet_iff_def32
#print axioms PWS.LKStar.McKinley.subnet_iff_def32'

-- LKStarMcKinleySigned
#print axioms PWS.LKStar.McKinley.signed_view

-- LKStarMcKinleyYank
#print axioms PWS.LKStar.McKinley.yank_result
#print axioms PWS.LKStar.McKinley.yank_turned
#print axioms PWS.LKStar.McKinley.yank_view
#print axioms PWS.LKStar.McKinley.reaches_iff
#print axioms PWS.LKStar.McKinley.reaches_iff'
#print axioms PWS.LKStar.McKinley.single_reduct

-- LKStarMcKinleyTree
#print axioms PWS.LKStar.McKinley.thin_step
#print axioms PWS.LKStar.McKinley.ThreeNodes.result
#print axioms PWS.LKStar.McKinley.ThreeNodes.presents
#print axioms PWS.LKStar.McKinley.ThreeNodes.net_good
#print axioms PWS.LKStar.McKinley.ThreeNodes.exists_reached
#print axioms PWS.LKStar.McKinley.ThreeNodes.both_orders
#print axioms PWS.LKStar.McKinley.ThreeNodes.class_count

-- LKStarMcKinleyNames
#print axioms PWS.LKStar.McKinley.view_names

-- LKStarMcKinleySweep
#print axioms PWS.LKStar.McKinley.sweep_bound

-- LKStarMcKinleyFine
#print axioms PWS.LKStar.McKinley.fine_run
#print axioms PWS.LKStar.McKinley.outer_bound

-- LKStarMcKinleySlim
#print axioms PWS.LKStar.McKinley.forced
#print axioms PWS.LKStar.McKinley.all_runs

-- LKStarMcKinleyRows
#print axioms PWS.LKStar.McKinley.rows_match
#print axioms PWS.LKStar.McKinley.row_occurs
#print axioms PWS.LKStar.McKinley.heads_match

-- LKStarMcKinleyExample15
#print axioms PWS.LKStar.McKinley.Example15.first_sound
#print axioms PWS.LKStar.McKinley.Example15.second_sound
#print axioms PWS.LKStar.McKinley.Example15.printed_sound
#print axioms PWS.LKStar.McKinley.Example15.steps44
#print axioms PWS.LKStar.McKinley.Example15.start_good
#print axioms PWS.LKStar.McKinley.Example15.shaded_not_subnet
#print axioms PWS.LKStar.McKinley.Example15.page45_eq
#print axioms PWS.LKStar.McKinley.Example15.page45_incorrect
#print axioms PWS.LKStar.McKinley.Example15.frame
#print axioms PWS.LKStar.McKinley.Example15.printed_not_reached
#print axioms PWS.LKStar.McKinley.Example15.printed_not_g8b
#print axioms PWS.LKStar.McKinley.Example15.example15

-- LKStarMcKinleyExample15Run
#print axioms PWS.LKStar.McKinley.Example15.full_subnet
#print axioms PWS.LKStar.McKinley.Example15.step₁
#print axioms PWS.LKStar.McKinley.Example15.steps₂
#print axioms PWS.LKStar.McKinley.Example15.steps₃
#print axioms PWS.LKStar.McKinley.Example15.six_links
