import ProofsWithoutSyntax

/-! Axiom audit for G10. Only `propext`, `Classical.choice` and `Quot.sound` may appear. -/

-- The Mix-free kernel with units
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Steps.simulate
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.walk_conj
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.walk_literals
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.reflect_or
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.open_or
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.walk_of_iso
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.hubIso_iff_mfPath
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.annalsIso_iff_mfPath
#print axioms PWS.LKStar.Units.Structural.Weak.Full.MFPath.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.lift_mfPath
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_iff_mfPath
#print axioms PWS.LKStar.Units.Structural.Weak.Full.annalsIso_iff_mfPath

-- LKStarG10Quotient
#print axioms PWS.LKStar.Unified.System.equivalence
#print axioms PWS.LKStar.Unified.System.test_congr
#print axioms PWS.LKStar.Unified.System.test_cp
#print axioms PWS.LKStar.Unified.System.proof_eq
#print axioms PWS.LKStar.Unified.System.graph_eq
#print axioms PWS.LKStar.Unified.System.proof_surj
#print axioms PWS.LKStar.Unified.System.graph_surj
#print axioms PWS.LKStar.Unified.System.translate_proof
#print axioms PWS.LKStar.Unified.System.sequentialize_iso
#print axioms PWS.LKStar.Unified.System.recover_graph
#print axioms PWS.LKStar.Unified.System.recover_translate
#print axioms PWS.LKStar.Unified.System.translate_recover
#print axioms PWS.LKStar.Unified.System.classes_proof
#print axioms PWS.LKStar.Unified.System.classes_symm
#print axioms PWS.LKStar.Unified.System.classes_eq_iff
#print axioms PWS.LKStar.Unified.System.classes_unique
#print axioms PWS.LKStar.Unified.System.recover_unique
#print axioms PWS.LKStar.Unified.System.recover_congr
#print axioms PWS.LKStar.Unified.Hom.eqv_iff
#print axioms PWS.LKStar.Unified.Hom.test
#print axioms PWS.LKStar.Unified.Hom.onProofs_proof
#print axioms PWS.LKStar.Unified.Hom.onGraphs_graph
#print axioms PWS.LKStar.Unified.Hom.square
#print axioms PWS.LKStar.Unified.Hom.injective
#print axioms PWS.LKStar.Unified.Hom.range_iff
#print axioms PWS.LKStar.Unified.Relabel.push_iso
#print axioms PWS.LKStar.Unified.Relabel.push_symm
#print axioms PWS.LKStar.Unified.Relabel.symm_push
#print axioms PWS.LKStar.Unified.System.along_test
#print axioms PWS.LKStar.Unified.System.mem_graphSet
#print axioms PWS.LKStar.Unified.System.outcomes
#print axioms PWS.LKStar.Unified.System.outcomes_image
#print axioms PWS.LKStar.Unified.System.Agrees.graph_iff
#print axioms PWS.LKStar.Unified.System.Agrees.proof_iff
#print axioms PWS.LKStar.Unified.System.Agrees.classes
#print axioms PWS.LKStar.Unified.System.Agrees.surj
#print axioms PWS.LKStar.Unified.System.Agrees.total
#print axioms PWS.LKStar.Unified.System.Agrees.restrict
#print axioms PWS.LKStar.Unified.System.identity

-- LKStarG10Free
#print axioms PWS.LKStar.Unified.Finitary.list
#print axioms PWS.LKStar.Unified.erase_concl
#print axioms PWS.LKStar.Unified.strong_kernel
#print axioms PWS.LKStar.Unified.markedEq_iff_path
#print axioms PWS.LKStar.Unified.full_moves
#print axioms PWS.LKStar.Unified.weak_moves
#print axioms PWS.LKStar.Unified.ofW_proves
#print axioms PWS.LKStar.Unified.weak_from_strong

-- LKStarG10Units
#print axioms PWS.LKStar.Units.Unified.Finitary.list
#print axioms PWS.LKStar.Units.Unified.strong_kernel
#print axioms PWS.LKStar.Units.Unified.markedEq_iff_path
#print axioms PWS.LKStar.Units.Unified.weak_moves
#print axioms PWS.LKStar.Units.Unified.full_moves
#print axioms PWS.LKStar.Units.Unified.full_from_weak
#print axioms PWS.LKStar.Units.Unified.finitary_free
#print axioms PWS.LKStar.Units.Unified.free_join

-- LKStarG10Cut
#print axioms PWS.LKStar.Unified.Finitary.target
#print axioms PWS.LKStar.Unified.finitary
#print axioms PWS.LKStar.Unified.Cut.agrees
#print axioms PWS.LKStar.Unified.Cut.classes
#print axioms PWS.LKStar.Unified.Cut.proofs_iff
#print axioms PWS.LKStar.Unified.Cut.graphs_iff
#print axioms PWS.LKStar.Unified.Cut.closed
#print axioms PWS.LKStar.Unified.Cut.total
#print axioms PWS.LKStar.Unified.Tree.agrees
#print axioms PWS.LKStar.Unified.Tree.classes
#print axioms PWS.LKStar.Unified.Tree.total_iff
#print axioms PWS.LKStar.Unified.Tree.closed
#print axioms PWS.LKStar.Unified.Tree.elementary
#print axioms PWS.LKStar.Unified.Fixed.boundary_finitary
#print axioms PWS.LKStar.Unified.Fixed.classes
#print axioms PWS.LKStar.Unified.Fixed.scheduled
#print axioms PWS.LKStar.Unified.Fixed.schedule_free
#print axioms PWS.LKStar.Unified.Fixed.nonempty
#print axioms PWS.LKStar.Unified.Fixed.mem
#print axioms PWS.LKStar.Unified.Fixed.closed
#print axioms PWS.LKStar.Unified.Fixed.cutfree
#print axioms PWS.LKStar.Unified.Fixed.same_iff
#print axioms PWS.LKStar.Unified.Fixed.replace
#print axioms PWS.LKStar.Unified.Fixed.assembled
#print axioms PWS.LKStar.Unified.unweakened_closed

-- LKStarG10UnitCut
#print axioms PWS.LKStar.Units.Unified.Finitary.target
#print axioms PWS.LKStar.Units.Unified.finitary
#print axioms PWS.LKStar.Units.Unified.ordinary_iso
#print axioms PWS.LKStar.Units.Unified.strict_ordinary
#print axioms PWS.LKStar.Units.Unified.Cut.full_agrees
#print axioms PWS.LKStar.Units.Unified.Cut.weak_agrees
#print axioms PWS.LKStar.Units.Unified.Cut.full_total
#print axioms PWS.LKStar.Units.Unified.Cut.weak_total
#print axioms PWS.LKStar.Units.Unified.Tree.full_agrees
#print axioms PWS.LKStar.Units.Unified.Tree.weak_agrees
#print axioms PWS.LKStar.Units.Unified.Fixed.boundary_finitary
#print axioms PWS.LKStar.Units.Unified.Fixed.classes
#print axioms PWS.LKStar.Units.Unified.Fixed.schedule_free
#print axioms PWS.LKStar.Units.Unified.Fixed.nonempty
#print axioms PWS.LKStar.Units.Unified.Fixed.mem
#print axioms PWS.LKStar.Units.Unified.Fixed.cutfree
#print axioms PWS.LKStar.Units.Unified.Fixed.subsingleton_iff
#print axioms PWS.LKStar.Units.Unified.Fixed.weak_closed
#print axioms PWS.LKStar.Units.Unified.termination

-- LKStarG10Correct
#print axioms PWS.LKStar.Unified.falsified
#print axioms PWS.LKStar.Unified.reading
#print axioms PWS.LKStar.Unified.listFalsified
#print axioms PWS.LKStar.Unified.listReading
#print axioms PWS.LKStar.Unified.empty_sequent
#print axioms PWS.LKStar.Unified.listHughes
#print axioms PWS.LKStar.Unified.hughes
#print axioms PWS.LKStar.Unified.sound
#print axioms PWS.LKStar.Unified.listSound
#print axioms PWS.LKStar.Unified.pure_write
#print axioms PWS.LKStar.Unified.pure_pad
#print axioms PWS.LKStar.Unified.pure_gather
#print axioms PWS.LKStar.Unified.Search.perm
#print axioms PWS.LKStar.Unified.Search.pad
#print axioms PWS.LKStar.Unified.Search.disj
#print axioms PWS.LKStar.Unified.Search.conj
#print axioms PWS.LKStar.Unified.ListValid.perm
#print axioms PWS.LKStar.Unified.search_literals
#print axioms PWS.LKStar.Unified.search
#print axioms PWS.LKStar.Unified.code_iff
#print axioms PWS.LKStar.Unified.paper_free_iff
#print axioms PWS.LKStar.Unified.paper_iff
#print axioms PWS.LKStar.Unified.binary_iff
#print axioms PWS.LKStar.Unified.weak_free_iff
#print axioms PWS.LKStar.Unified.weak_iff
#print axioms PWS.LKStar.Unified.star_iff
#print axioms PWS.LKStar.Unified.listTarget_mem
#print axioms PWS.LKStar.Unified.valid_list
#print axioms PWS.LKStar.Unified.star_formula
#print axioms PWS.LKStar.Unified.axiom_label
#print axioms PWS.LKStar.Unified.star_incomplete

-- LKStarG10UnitCorrect
#print axioms PWS.LKStar.Units.Unified.target_p4
#print axioms PWS.LKStar.Units.Unified.sites_finite
#print axioms PWS.LKStar.Units.Unified.falsified
#print axioms PWS.LKStar.Units.Unified.reading
#print axioms PWS.LKStar.Units.Unified.listFalsified
#print axioms PWS.LKStar.Units.Unified.listReading
#print axioms PWS.LKStar.Units.Unified.empty_sequent
#print axioms PWS.LKStar.Units.Unified.listHughes
#print axioms PWS.LKStar.Units.Unified.hughes
#print axioms PWS.LKStar.Units.Unified.sound
#print axioms PWS.LKStar.Units.Unified.listSound
#print axioms PWS.LKStar.Units.Unified.pure_write
#print axioms PWS.LKStar.Units.Unified.pure_pad
#print axioms PWS.LKStar.Units.Unified.pure_gather
#print axioms PWS.LKStar.Units.Unified.Search.perm
#print axioms PWS.LKStar.Units.Unified.Search.pad
#print axioms PWS.LKStar.Units.Unified.Search.disj
#print axioms PWS.LKStar.Units.Unified.Search.conj
#print axioms PWS.LKStar.Units.Unified.ListValid.perm
#print axioms PWS.LKStar.Units.Unified.search_literals
#print axioms PWS.LKStar.Units.Unified.search
#print axioms PWS.LKStar.Units.Unified.code_iff
#print axioms PWS.LKStar.Units.Unified.paper_free_iff
#print axioms PWS.LKStar.Units.Unified.paper_iff
#print axioms PWS.LKStar.Units.Unified.label_count
#print axioms PWS.LKStar.Units.Unified.weak_free_iff
#print axioms PWS.LKStar.Units.Unified.weak_iff
#print axioms PWS.LKStar.Units.Unified.star_iff
#print axioms PWS.LKStar.Units.Unified.valid_list
#print axioms PWS.LKStar.Units.Unified.star_formula
#print axioms PWS.LKStar.Units.Unified.truth_beside_falsity
#print axioms PWS.LKStar.Units.Unified.falsity

-- LKStarG10Entry
#print axioms PWS.LKStar.Unified.star_identity
#print axioms PWS.LKStar.Unified.starMixes_identity
#print axioms PWS.LKStar.Unified.strong_identity
#print axioms PWS.LKStar.Unified.strongMixes_identity
#print axioms PWS.LKStar.Unified.unweakened_identity
#print axioms PWS.LKStar.Unified.weak_identity
#print axioms PWS.LKStar.Unified.weakFree_identity
#print axioms PWS.LKStar.Unified.weakCore_identity
#print axioms PWS.LKStar.Unified.full_identity
#print axioms PWS.LKStar.Unified.fullFree_identity
#print axioms PWS.LKStar.Unified.fullBinary_identity
#print axioms PWS.LKStar.Units.Unified.star_identity
#print axioms PWS.LKStar.Units.Unified.starMixes_identity
#print axioms PWS.LKStar.Units.Unified.strong_identity
#print axioms PWS.LKStar.Units.Unified.strongMixes_identity
#print axioms PWS.LKStar.Units.Unified.weak_identity
#print axioms PWS.LKStar.Units.Unified.weakFree_identity
#print axioms PWS.LKStar.Units.Unified.full_identity
#print axioms PWS.LKStar.Units.Unified.fullFree_identity

-- LKStarG10Locality
#print axioms PWS.LKStar.Unified.linear_kernel
#print axioms PWS.LKStar.Unified.raw_kernel
#print axioms PWS.LKStar.Unified.Finitary.of_weak
#print axioms PWS.LKStar.Unified.Finitary.of_paper
#print axioms PWS.LKStar.Unified.transport_incomplete
#print axioms PWS.LKStar.Unified.collection

-- LKStarG10Normal
#print axioms PWS.LKStar.Unified.unweakenedFree_test
#print axioms PWS.LKStar.Unified.unweakenedFree_identity
#print axioms PWS.LKStar.Unified.Cut.weak_agrees
#print axioms PWS.LKStar.Unified.Cut.unweakened_agrees
#print axioms PWS.LKStar.Unified.Cut.unweakenedFree_agrees
#print axioms PWS.LKStar.Unified.Tree.weak_agrees
#print axioms PWS.LKStar.Unified.Tree.unweakened_agrees
#print axioms PWS.LKStar.Unified.Tree.unweakenedFree_agrees
#print axioms PWS.LKStar.Unified.strong_not_closed
#print axioms PWS.LKStar.Unified.free_not_closed
#print axioms PWS.LKStar.Unified.Fixed.subsingleton_iff
#print axioms PWS.LKStar.Unified.Fixed.single_iff
#print axioms PWS.LKStar.Unified.Fixed.strategy
#print axioms PWS.LKStar.Unified.termination
#print axioms PWS.LKStar.Unified.Tree.example_card
#print axioms PWS.LKStar.Unified.Tree.order_counts
#print axioms PWS.LKStar.Unified.Tree.order_counts_proofs

-- LKStarG10Examples
#print axioms PWS.LKStar.Unified.Worked.first_proves
#print axioms PWS.LKStar.Unified.Worked.step
#print axioms PWS.LKStar.Unified.Worked.second_proves
#print axioms PWS.LKStar.Unified.Worked.permuted
#print axioms PWS.LKStar.Unified.Worked.finite_of
#print axioms PWS.LKStar.Unified.Worked.erased
#print axioms PWS.LKStar.Unified.Worked.outside
#print axioms PWS.LKStar.Unified.Worked.unhit
#print axioms PWS.LKStar.Unified.Worked.orders
#print axioms PWS.LKStar.Unified.Worked.transported
#print axioms PWS.LKStar.Unified.Worked.transported_units
#print axioms PWS.LKStar.Unified.Worked.equal_join
#print axioms PWS.LKStar.Unified.Worked.swapped
#print axioms PWS.LKStar.Units.Unified.Worked.twice_truth
#print axioms PWS.LKStar.Units.Unified.Worked.transported_star
#print axioms PWS.LKStar.Units.Unified.Worked.transported_wide
