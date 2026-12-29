import ProofsWithoutSyntax

/-! Axiom audit for G9. Only `propext`, `Classical.choice` and `Quot.sound` may appear. -/

-- G9a and G9b
#print axioms PWS.LKStar.Weak.Marked.Free.star_free_complete
#print axioms PWS.LKStar.Weak.Marked.Free.annalsIso_iff_star_free
#print axioms PWS.LKStar.Syn.linear_linear
#print axioms PWS.LKStar.Syn.linear_starFree
#print axioms PWS.LKStar.Syn.linear_bounded
#print axioms PWS.LKStar.Syn.linear_sound
#print axioms PWS.LKStar.Syn.linear_presents
#print axioms PWS.LKStar.Syn.conjecture_e_star_false
#print axioms PWS.LKStar.Syn.deletion_presents
#print axioms PWS.LKStar.Syn.question_q1
#print axioms PWS.LKStar.Syn.delete_iso
#print axioms PWS.LKStar.Syn.delete_sound
#print axioms PWS.LKStar.Syn.delete_deletion
#print axioms PWS.LKStar.Syn.delete_not_linear
#print axioms PWS.LKStar.Syn.killing_collected
#print axioms PWS.LKStar.Syn.killing_path
#print axioms PWS.LKStar.Syn.o2_transport
-- G9c
#print axioms PWS.LKStar.Weak.Full.Raw.swap_sound
#print axioms PWS.LKStar.Weak.Full.Raw.excise_sound
#print axioms PWS.LKStar.Weak.Full.Raw.single_sound
#print axioms PWS.LKStar.Weak.Marked.Raw.kill_one
#print axioms PWS.LKStar.Weak.Marked.Raw.collect
#print axioms PWS.LKStar.Weak.Full.Raw.raw_complete
#print axioms PWS.LKStar.Weak.Full.Raw.annalsIso_iff_raw
#print axioms PWS.LKStar.Weak.Full.Scheme.toRaw_step
#print axioms PWS.LKStar.Syn.rawSchemas_raw
#print axioms PWS.LKStar.Syn.rawSchemas_sound
#print axioms PWS.LKStar.Syn.raw_presentation
#print axioms PWS.LKStar.Syn.theoremNDE_raw_false
#print axioms PWS.LKStar.Syn.rawFamily_not_transport
#print axioms PWS.LKStar.Weak.Full.RawWidth.not_uniform
#print axioms PWS.LKStar.Weak.Full.RawWidth.width_two
#print axioms PWS.LKStar.Weak.Full.Raw.redex_case
#print axioms PWS.LKStar.Weak.Full.Raw.context_case
#print axioms PWS.LKStar.Weak.Full.Raw.step_loss
#print axioms PWS.LKStar.Weak.Full.Raw.step_loss_back
#print axioms PWS.LKStar.Weak.Full.RawWidth.hole_lost
-- G9d
#print axioms PWS.LKStar.Weak.Full.NoM3.comparison
#print axioms PWS.LKStar.Weak.Full.no_directed_collection
-- Unchanged controls
#print axioms PWS.LKStar.Weak.Full.theoremNDE_finite
#print axioms PWS.LKStar.Weak.Full.O5Example.counterexample
#print axioms PWS.LKStar.Weak.Full.TowerFour.counterexample
