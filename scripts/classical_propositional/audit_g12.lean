import ProofsWithoutSyntax

/-! Audit of G12. Each settled statement is checked against its pinned type, then
the axioms of the verdicts are printed. Only `propext`, `Classical.choice` and `Quot.sound` may
appear. Only a5 still needs a verdict. -/

namespace PWS.LKStar.G12

open PWS.LKStar.Syn
open PWS.LKStar.Syn.Need (Nm sch)

-- a1, a2: true
example : Qa1 := a1
example : Qa2 := a2
-- a3 and a4, including repeated and unused leaves
example : ∀ (Γ Δ Ω : Perm.ASeq) (i j : Perm.Addr) (A : Formula)
    (f : Compound.Frame Γ Δ Ω i j A) (X : Image.Annals Γ) (Y : Image.Annals Δ),
    DomainMixFree f X Y → (Agreement f X Y ↔ Probes.Exact f X Y) := a3
example : ∀ (Γ Δ Ω : Perm.ASeq) (i j : Perm.Addr) (A : Formula)
    (f : Compound.Frame Γ Δ Ω i j A) (X : Image.Annals Γ) (Y : Image.Annals Δ),
    DomainMixFree f X Y → (Contact f X Y ↔ Probes.Intersect f X Y) := a4
-- a6, for arbitrary multiplicity, Mix and unused roots
example : ∀ (Γ Δ Ω : Perm.ASeq) (i j : Perm.Addr) (A : Formula)
    (f : Compound.Frame Γ Δ Ω i j A) (X : Image.Annals Γ) (Y : Image.Annals Δ),
    DomainMeets f X Y → (Insensitive f X Y ↔ Fibres.Timing f X Y) := a6
-- a7: false
example : ¬ Qa7 := a7
-- a8: true
example : Qa8 := a8
-- b1: true, all three
example : Qb1Weakening := b1_weakening
example : Qb1Contraction := b1_contraction
example : Qb1Or := b1_or
-- b2: true
example : Qb2 := b2
-- b3: true for full LK and for LK*W
example : Qb3 true := b3 true
example : Qb3 false := b3 false
-- b4: true, both parts
example : Qb4Sound := b4_sound
example : Qb4Total := b4_total
-- c1: true for the eight moves other than M3, also with u in LK*W
example : Qc1 .O1 := c1 (by decide)
example : Qc1Weak .O1 := c1_weak (by decide)
example : Qc1 .O2 := c1 (by decide)
example : Qc1Weak .O2 := c1_weak (by decide)
example : Qc1 .O3 := c1 (by decide)
example : Qc1Weak .O3 := c1_weak (by decide)
example : Qc1 .O4 := c1 (by decide)
example : Qc1Weak .O4 := c1_weak (by decide)
example : Qc1 .M1 := c1 (by decide)
example : Qc1Weak .M1 := c1_weak (by decide)
example : Qc1 .M2 := c1 (by decide)
example : Qc1Weak .M2 := c1_weak (by decide)
example : Qc1 .M4 := c1 (by decide)
example : Qc1Weak .M4 := c1_weak (by decide)
example : Qc1 .M5 := c1 (by decide)
example : Qc1Weak .M5 := c1_weak (by decide)
-- c2: termination false, confluence true
example : ¬ Qc2Termination := c2_termination
example : Qc2Confluence := c2_confluence
-- c3: 14 schemes needed, 26 redundant, and the part of 22 schemes
example : Qc3Part part := c3_part
example : part.length = 22 := part_length
example : Qc3 (sch .wun_or2) := (c3 .wun_or2 ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .wun_ctr) := (c3 .wun_ctr ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .o4) := (c3 .o4 ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .o3a) := (c3 .o3a ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .o3b) := (c3 .o3b ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .m2un_or2) := (c3 .m2un_or2 ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .m2un_ctr) := (c3 .m2un_ctr ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .m2side_or2) := (c3 .m2side_or2 ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .m2side_ctr) := (c3 .m2side_ctr ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .m2and) := (c3 .m2and ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .m2andL) := (c3 .m2andL ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .m2andR) := (c3 .m2andR ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .flip) := (c3 .flip ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : Qc3 (sch .absorb) := (c3 .absorb ⟨nofun, nofun, nofun⟩).mpr (by simp [neededNames])
example : ¬ Qc3 (sch .o2a) := fun h => absurd ((c3 .o2a ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .o2b) := fun h => absurd ((c3 .o2b ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .ww) := fun h => absurd ((c3 .ww ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .wun_or0) := fun h => absurd ((c3 .wun_or0 ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .wun_or1) := fun h => absurd ((c3 .wun_or1 ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .wmixL) := fun h => absurd ((c3 .wmixL ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .wmixR) := fun h => absurd ((c3 .wmixR ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .wandL) := fun h => absurd ((c3 .wandL ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .wandR) := fun h => absurd ((c3 .wandR ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .o3c) := fun h => absurd ((c3 .o3c ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .o3d) := fun h => absurd ((c3 .o3d ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m2un_or0) := fun h => absurd ((c3 .m2un_or0 ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m2un_or1) := fun h => absurd ((c3 .m2un_or1 ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m2side_or0) := fun h => absurd ((c3 .m2side_or0 ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m2side_or1) := fun h => absurd ((c3 .m2side_or1 ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m2wk) := fun h => absurd ((c3 .m2wk ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m2mixL) := fun h => absurd ((c3 .m2mixL ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m2mixR) := fun h => absurd ((c3 .m2mixR ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m2comm) := fun h => absurd ((c3 .m2comm ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m2idem) := fun h => absurd ((c3 .m2idem ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m3) := fun h => absurd ((c3 .m3 ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m1R) := fun h => absurd ((c3 .m1R ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m1L) := fun h => absurd ((c3 .m1L ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .exch) := fun h => absurd ((c3 .exch ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m6R) := fun h => absurd ((c3 .m6R ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
example : ¬ Qc3 (sch .m6L) := fun h => absurd ((c3 .m6L ⟨nofun, nofun, nofun⟩).mp h) (by simp [neededNames])
-- c4: false
example : ¬ Qc4 := c4
-- c5: true, all five
example : Qc5Linear := c5_linear
example : Qc5Deletion := c5_deletion
example : Qc5Excision := c5_excision
example : Qc5Transport := c5_transport
example : Qc5Raw := c5_raw
-- c6: true for all nine pairs
example : Qc6 .left .left := c6 .left .left
example : Qc6 .left .right := c6 .left .right
example : Qc6 .left .both := c6 .left .both
example : Qc6 .right .left := c6 .right .left
example : Qc6 .right .right := c6 .right .right
example : Qc6 .right .both := c6 .right .both
example : Qc6 .both .left := c6 .both .left
example : Qc6 .both .right := c6 .both .right
example : Qc6 .both .both := c6 .both .both
-- c7, c8: true
example : Qc7 := c7
example : Qc8 := c8
-- d1: no finite family (negative verdict), d2, d3: true
example : G3p.Qd1None := G3p.d1
example : G3p.Qd2 := G3p.d2
example : G3p.Qd3 := G3p.d3

end PWS.LKStar.G12

#print axioms PWS.LKStar.G12.a1
#print axioms PWS.LKStar.G12.a2
#print axioms PWS.LKStar.G12.a3
#print axioms PWS.LKStar.G12.a4
#print axioms PWS.LKStar.G12.a6
#print axioms PWS.LKStar.G12.a7
#print axioms PWS.LKStar.G12.a8
#print axioms PWS.LKStar.G12.b1_weakening
#print axioms PWS.LKStar.G12.b1_contraction
#print axioms PWS.LKStar.G12.b1_or
#print axioms PWS.LKStar.G12.b2
#print axioms PWS.LKStar.G12.b3
#print axioms PWS.LKStar.G12.b4_sound
#print axioms PWS.LKStar.G12.b4_total
#print axioms PWS.LKStar.G12.c1
#print axioms PWS.LKStar.G12.c1_weak
#print axioms PWS.LKStar.G12.c2_termination
#print axioms PWS.LKStar.G12.c2_confluence
#print axioms PWS.LKStar.G12.c3
#print axioms PWS.LKStar.G12.c3_part
#print axioms PWS.LKStar.G12.c4
#print axioms PWS.LKStar.G12.c5_linear
#print axioms PWS.LKStar.G12.c5_deletion
#print axioms PWS.LKStar.G12.c5_excision
#print axioms PWS.LKStar.G12.c5_transport
#print axioms PWS.LKStar.G12.c5_raw
#print axioms PWS.LKStar.G12.c6
#print axioms PWS.LKStar.G12.c7
#print axioms PWS.LKStar.G12.c8
#print axioms PWS.LKStar.G12.G3p.d1
#print axioms PWS.LKStar.G12.G3p.d2
#print axioms PWS.LKStar.G12.G3p.d3
#print axioms PWS.LKStar.G12.Outer.count_cut
#print axioms PWS.LKStar.G12.Outer.run_bound
#print axioms PWS.LKStar.G12.Outer.result_bound
#print axioms PWS.LKStar.G12.Outer.eliminate_bound
#print axioms PWS.LKStar.G12.Outer.peak
#print axioms PWS.LKStar.G12.Outer.early_peak
#print axioms PWS.LKStar.G12.Outer.maximal
#print axioms PWS.LKStar.G12.Outer.Pair.cut
#print axioms PWS.LKStar.G12.Outer.Pair.run
#print axioms PWS.LKStar.G12.Outer.pumping
#print axioms PWS.LKStar.G12.Outer.double_run
#print axioms PWS.LKStar.G12.Outer.doubling
#print axioms PWS.LKStar.G12.Outer.one_sided
#print axioms PWS.LKStar.G12.Outer.empty_host
#print axioms PWS.LKStar.G12.Outer.silent_step
#print axioms PWS.LKStar.G12.Outer.balanced
#print axioms PWS.LKStar.G12.Outer.free_greatest
#print axioms PWS.LKStar.G12.Outer.strict_of_gap
#print axioms PWS.LKStar.G12.Outer.strict_final
#print axioms PWS.LKStar.G12.Outer.Reserve.transfer
#print axioms PWS.LKStar.G12.Outer.reserve_literal
#print axioms PWS.LKStar.G12.Outer.reserve_or
#print axioms PWS.LKStar.G12.Outer.reserve_and
#print axioms PWS.LKStar.G12.Outer.reserve_step
#print axioms PWS.LKStar.G12.Outer.rigid_start
#print axioms PWS.LKStar.G12.Outer.rigid_meets
#print axioms PWS.LKStar.G12.Outer.rigid_open
#print axioms PWS.LKStar.G12.Outer.or_low
#print axioms PWS.LKStar.G12.Outer.or_high
#print axioms PWS.LKStar.G12.Outer.and_low
#print axioms PWS.LKStar.G12.Outer.and_high
#print axioms PWS.LKStar.G12.Outer.second_or
#print axioms PWS.LKStar.G12.Outer.second_and
#print axioms PWS.LKStar.G12.Outer.initial_gap
#print axioms PWS.LKStar.G12.Outer.initial_strict
#print axioms PWS.LKStar.G12.Outer.peel_context
#print axioms PWS.LKStar.G12.Outer.resolve
#print axioms PWS.LKStar.G12.Outer.Ahead.reduceOr
#print axioms PWS.LKStar.G12.Outer.Ahead.reduceAnd
#print axioms PWS.LKStar.G12.Outer.Ahead.finish
#print axioms PWS.LKStar.G12.Outer.blend_off
#print axioms PWS.LKStar.G12.Outer.blend_resolved
#print axioms PWS.LKStar.G12.Outer.resolve_lax
#print axioms PWS.LKStar.G12.Outer.bypass_iff
#print axioms PWS.LKStar.G12.Outer.copy_extra
#print axioms PWS.LKStar.G12.Outer.compatible
#print axioms PWS.LKStar.G12.Outer.necessary_insert
#print axioms PWS.LKStar.G12.Outer.resolved_insert
#print axioms PWS.LKStar.G12.Outer.literal_marked
#print axioms PWS.LKStar.G12.Outer.Missing.ahead
#print axioms PWS.LKStar.G12.Outer.focus_step
#print axioms PWS.LKStar.G12.Outer.feeds_projection
#print axioms PWS.LKStar.G12.Outer.focus_or_low
#print axioms PWS.LKStar.G12.Outer.focus_or_high
#print axioms PWS.LKStar.G12.Outer.focus_and_low
#print axioms PWS.LKStar.G12.Outer.focus_and_high
#print axioms PWS.LKStar.G12.Outer.focus_second_or
#print axioms PWS.LKStar.G12.Outer.focus_second_and
#print axioms PWS.LKStar.G12.Outer.first_focus
#print axioms PWS.LKStar.G12.Outer.initial_missing
#print axioms PWS.LKStar.G12.Outer.Ahead.exactTag
#print axioms PWS.LKStar.G12.Outer.literal_avoid
#print axioms PWS.LKStar.G12.Outer.block_of_loss
#print axioms PWS.LKStar.G12.Outer.Block.used
#print axioms PWS.LKStar.G12.Outer.Matched.embeds
#print axioms PWS.LKStar.G12.Outer.Matched.late
#print axioms PWS.LKStar.G12.Outer.Matched.early
#print axioms PWS.LKStar.G12.Outer.Block.active
#print axioms PWS.LKStar.G12.Outer.carry_or_loss
#print axioms PWS.LKStar.G12.Outer.prepared
#print axioms PWS.LKStar.G12.Outer.force_loss
#print axioms PWS.LKStar.G12.Outer.insensitive_loss
#print axioms PWS.LKStar.G12.Outer.choice_outside
#print axioms PWS.LKStar.G12.Outer.escape_beyond
#print axioms PWS.LKStar.G12.Outer.active_projection
#print axioms PWS.LKStar.G12.Outer.last_insert
#print axioms PWS.LKStar.G12.Outer.last_literal
#print axioms PWS.LKStar.G12.Outer.loss_has_other
#print axioms PWS.LKStar.G12.Fibres.match_iff
#print axioms PWS.LKStar.G12.Fibres.order_of_path
#print axioms PWS.LKStar.G12.Fibres.path_of_order
#print axioms PWS.LKStar.G12.Fibres.saturates_iff
#print axioms PWS.LKStar.G12.Fibres.timing_iff
#print axioms PWS.LKStar.G12.Fibres.numbering
#print axioms PWS.LKStar.G12.Fibres.mem_terms
#print axioms PWS.LKStar.G12.Fibres.deficient_iff
#print axioms PWS.LKStar.G12.Fibres.Note.reaches_level
#print axioms PWS.LKStar.G12.Fibres.mem_words
#print axioms PWS.LKStar.G12.Fibres.Delay.test
#print axioms PWS.LKStar.G12.Fibres.Delay.timing
#print axioms PWS.LKStar.G12.Fibres.Linked.test
#print axioms PWS.LKStar.G12.Fibres.Linked.timing

/- Follow the type and value of every referenced declaration, including
the constructors of inductive definitions. Sorting makes the output diffable. -/
open Lean in
private def printCriterion (root : Name) : CoreM Unit := do
  let env ← getEnv
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if !seen.contains n then
      seen := seen.insert n
      if let some info := env.find? n then
        for next in info.getUsedConstantsAsSet do
          if !seen.contains next then pending := next :: pending
  IO.println s!"Constants of {root} ({seen.toList.length})"
  for n in seen.toList.mergeSort (fun a b => Name.quickLt a b) do
    IO.println s!"  {n}"

run_cmd Lean.Elab.Command.liftCoreM <| printCriterion ``PWS.LKStar.G12.Fibres.Timing
#print axioms PWS.LKStar.G12.Outer.Prescription.force
#print axioms PWS.LKStar.G12.Outer.guarded_insert
#print axioms PWS.LKStar.G12.Outer.loss_bypass
#print axioms PWS.LKStar.G12.Probes.Represents.forces
#print axioms PWS.LKStar.G12.Probes.corner_iff
#print axioms PWS.LKStar.G12.Probes.twins_iff
#print axioms PWS.LKStar.G12.Probes.tiled_iff
#print axioms PWS.LKStar.G12.Probes.accept
#print axioms PWS.LKStar.G12.Probes.example_closed
#print axioms PWS.LKStar.G12.Probes.mandatory_iff
#print axioms PWS.LKStar.G12.Probes.spectrum_iff
#print axioms PWS.LKStar.G12.Probes.spectrum_forces
#print axioms PWS.LKStar.G12.Probes.numbered_terms
#print axioms PWS.LKStar.G12.Probes.realizes_iff
#print axioms PWS.LKStar.G12.Probes.readsAt_iff
#print axioms PWS.LKStar.G12.Probes.detect_iff
#print axioms PWS.LKStar.G12.Probes.recognized_iff
#print axioms PWS.LKStar.G12.Probes.detect_word
#print axioms PWS.LKStar.G12.Probes.covers_iff
#print axioms PWS.LKStar.G12.Probes.exact_iff

run_cmd Lean.Elab.Command.liftCoreM <| printCriterion ``PWS.LKStar.G12.Probes.Exact
#print axioms PWS.LKStar.G12.Probes.Scale.exact
#print axioms PWS.LKStar.G12.Probes.Scale.intersect
#print axioms PWS.LKStar.G12.Probes.scale_of_evidence
#print axioms PWS.LKStar.G12.Probes.select_mem
#print axioms PWS.LKStar.G12.Probes.row_ok
#print axioms PWS.LKStar.G12.Probes.check_spec
#print axioms PWS.LKStar.G12.Probes.certify_scale
#print axioms PWS.LKStar.G12.Probes.trial_scale
#print axioms PWS.LKStar.G12.Probes.context_scale
#print axioms PWS.LKStar.G12.Probes.twice_scale
#print axioms PWS.LKStar.G12.Probes.identity_scale
#print axioms PWS.LKStar.G12.Probes.gap_scale
#print axioms PWS.LKStar.G12.Probes.lost_scale
#print axioms PWS.LKStar.G12.Probes.context_agreement
#print axioms PWS.LKStar.G12.Probes.twice_agreement
#print axioms PWS.LKStar.G12.Probes.identity_agreement
#print axioms PWS.LKStar.G12.Probes.gap_agreement
#print axioms PWS.LKStar.G12.Probes.lost_agreement
#print axioms PWS.LKStar.G12.Probes.sample_agreement
#print axioms PWS.LKStar.G12.Probes.small_agreement
#print axioms PWS.LKStar.G12.Probes.intersect_iff
#print axioms PWS.LKStar.G12.Probes.partly_iff
#print axioms PWS.LKStar.G12.Probes.context_contact
#print axioms PWS.LKStar.G12.Probes.twice_contact
#print axioms PWS.LKStar.G12.Probes.identity_contact
#print axioms PWS.LKStar.G12.Probes.gap_contact
#print axioms PWS.LKStar.G12.Probes.lost_contact
#print axioms PWS.LKStar.G12.Probes.sample_contact
#print axioms PWS.LKStar.G12.Probes.small_contact

run_cmd Lean.Elab.Command.liftCoreM <| printCriterion ``PWS.LKStar.G12.Probes.Intersect
#print axioms PWS.LKStar.G12.Outer.Coloured.transfer
#print axioms PWS.LKStar.G12.Outer.Everywhere.project
#print axioms PWS.LKStar.G12.Outer.Everywhere.opened
#print axioms PWS.LKStar.G12.Outer.Everywhere.conjoin
#print axioms PWS.LKStar.G12.Outer.colour_copy
#print axioms PWS.LKStar.G12.Outer.insert_colours
#print axioms PWS.LKStar.G12.Outer.Everywhere.insert
#print axioms PWS.LKStar.G12.Outer.Permanent.literal
#print axioms PWS.LKStar.G12.Outer.Permanent.reduceOr
#print axioms PWS.LKStar.G12.Outer.Permanent.reduceAnd
#print axioms PWS.LKStar.G12.Outer.Permanent.finish
#print axioms PWS.LKStar.G12.Outer.Permanent.next
#print axioms PWS.LKStar.G12.Outer.Permanent.not_peak
#print axioms PWS.LKStar.G12.Outer.peak_choice
