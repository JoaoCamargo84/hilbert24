import ProofsWithoutSyntax

/-! # Audit of G13

Run with `lake env lean scripts/classical_propositional/audit_g13.lean`. The sections follow the declaration groups in
`docs/classical/propositional/verification.md`. The remaining questions are collected in `OPEN_QUESTIONS.md`. -/

/-! ## A1: least subfamilies -/
#print axioms PWS.LKStar.G13.Trim.linear_least
#print axioms PWS.LKStar.Syn.mixless_least
#print axioms PWS.LKStar.Units.Structural.G13.Fam.linear_least
#print axioms PWS.LKStar.Units.Structural.G13.Fam.mixless_least
#print axioms PWS.LKStar.Units.Structural.G13.Fam.linear_needed
#print axioms PWS.LKStar.Units.Structural.G13.Fam.mixless_needed
#print axioms PWS.LKStar.Units.Structural.G13.Fam.linear_constant
#print axioms PWS.LKStar.Units.Structural.G13.Fam.mixless_constant
#print axioms PWS.LKStar.Units.Structural.G13.Fam.linear_out
#print axioms PWS.LKStar.Units.Structural.G13.Fam.mixless_out
#print axioms PWS.LKStar.Syn.raw_eight
#print axioms PWS.LKStar.Syn.raw_ten
#print axioms PWS.LKStar.Units.Structural.Syn.raw_twelve

/-! ## A2: least size bounds -/
#print axioms PWS.LKStar.Syn.linear_size
#print axioms PWS.LKStar.Syn.mixless_size
#print axioms PWS.LKStar.Units.Structural.G13.Fam.linear_size
#print axioms PWS.LKStar.Units.Structural.G13.Fam.mixless_size

/-! ## A4, parts 1 and 3: raw schemes -/
#print axioms PWS.LKStar.Weak.Full.RawScheme.merge_step
#print axioms PWS.LKStar.Syn.united_presents
#print axioms PWS.LKStar.Syn.raw_size
#print axioms PWS.LKStar.Syn.raw_number
#print axioms PWS.LKStar.Units.Structural.Weak.Full.RawScheme.merge_step
#print axioms PWS.LKStar.Units.Structural.Syn.united_presents
#print axioms PWS.LKStar.Units.Structural.Syn.raw_size
#print axioms PWS.LKStar.Units.Structural.Syn.raw_number

/-! ## B1: near schemas -/
#print axioms PWS.LKStar.Syn.exch_not_near
#print axioms PWS.LKStar.Syn.others_near
#print axioms PWS.LKStar.Syn.near_incomplete
#print axioms PWS.LKStar.Units.Structural.Syn.exch_not_near
#print axioms PWS.LKStar.Units.Structural.Syn.others_near
#print axioms PWS.LKStar.Units.Structural.G13.RawDown.near_incomplete

/-! ## C1: necessity of the marked moves -/
#print axioms PWS.LKStar.G13.c1
#print axioms PWS.LKStar.G13.c1_base

/-! ## D1: termination and confluence -/
#print axioms PWS.LKStar.G13.ww_loop
#print axioms PWS.LKStar.G13.endless
#print axioms PWS.LKStar.G13.endless_cycle
#print axioms PWS.LKStar.Weak.Full.church_rosser
#print axioms PWS.LKStar.Weak.Full.confluent_modulo

/-! ## E1: conjecture 1 and its correction -/
#print axioms PWS.LKStar.G13.conjecture1_false
#print axioms PWS.LKStar.G13.clean_iff
#print axioms PWS.LKStar.G13.e1
#print axioms PWS.LKStar.G13.e1_invariant
#print axioms PWS.LKStar.G13.separate_table

/-! ## E2: contracted cut formulas -/
#print axioms PWS.LKStar.G13.e2_same
#print axioms PWS.LKStar.G13.e2_common
#print axioms PWS.LKStar.G13.e2_same_invariant
#print axioms PWS.LKStar.G13.e2_common_invariant
#print axioms PWS.LKStar.G13.has_sheet
#print axioms PWS.LKStar.G13.e2_single
#print axioms PWS.LKStar.G13.e2_single_common
#print axioms PWS.LKStar.G13.e2_pure
#print axioms PWS.LKStar.G13.e2_pure_common
#print axioms PWS.LKStar.G13.crossed_not_exact

/-! ## E4: time of collection -/
#print axioms PWS.LKStar.G13.e4
#print axioms PWS.LKStar.G13.e4_invariant
#print axioms PWS.LKStar.G13.has_table
#print axioms PWS.LKStar.G13.e4_unused
#print axioms PWS.LKStar.G13.e4_one
#print axioms PWS.LKStar.G13.e4_literal

/-! ## F1: side rules and cuts -/
#print axioms PWS.LKStar.G13.f1_full
#print axioms PWS.LKStar.G13.f1_weak
#print axioms PWS.LKStar.Units.G13.f1_full
#print axioms PWS.LKStar.Units.G13.f1_weak

/-! ## G1: the nine shortcuts -/
#print axioms PWS.LKStar.G13.g1
#print axioms PWS.LKStar.G13.g1_mixless

/-! ## H1 and H2 -/
#print axioms PWS.LKStar.G13.N1.lemmaN1
#print axioms PWS.LKStar.G13.N1.theoremN
#print axioms PWS.LKStar.Weak.Full.RawWidths.width
#print axioms PWS.LKStar.Weak.Full.Directed.least
#print axioms PWS.LKStar.Weak.Full.Directed.least_weak

/-! ## I1: cuts on all Annals proofs -/
#print axioms PWS.LKStar.Units.Structural.G13.Total.reduce_defined
#print axioms PWS.LKStar.Units.Structural.G13.Total.repair_terminates
#print axioms PWS.LKStar.Units.Structural.G13.Total.repair_normal
#print axioms PWS.LKStar.Units.Structural.G13.Total.total_relation
#print axioms PWS.LKStar.Units.Structural.G13.Total.weak_total_relation
#print axioms PWS.LKStar.Units.Structural.G13.Total.cut_only
#print axioms PWS.LKStar.Units.Structural.G13.Total.weakCut_only
#print axioms PWS.LKStar.Units.Structural.G13.Total.cases_total
#print axioms PWS.LKStar.Units.Structural.G13.Total.cases_not_local
#print axioms PWS.LKStar.Units.Structural.G13.Total.fork_result

/-! ## I2: the fragment without weakening -/
#print axioms PWS.LKStar.Units.Structural.G13.Whole.image_iff
#print axioms PWS.LKStar.Units.Structural.G13.Whole.strict_iff
#print axioms PWS.LKStar.Units.Structural.G13.Whole.strict_narrow
#print axioms PWS.LKStar.Units.Structural.G13.Whole.strict_cut
#print axioms PWS.LKStar.Units.Structural.G13.Whole.strict_fair
#print axioms PWS.LKStar.Units.Structural.G13.Whole.strict_weak
#print axioms PWS.LKStar.Units.Structural.G13.Whole.hollow_cut_fair
#print axioms PWS.LKStar.Units.Structural.G13.Whole.hollow_weak_fair
#print axioms PWS.LKStar.Units.Structural.G13.Whole.strict_full
#print axioms PWS.LKStar.Units.Structural.G13.Whole.strict_weakly
#print axioms PWS.LKStar.Units.Structural.G13.Whole.Mixed.not_closed
#print axioms PWS.LKStar.Units.Structural.G13.Whole.Rule.not_closed

/-! ## I3: Hughes's procedure -/
#print axioms PWS.LKStar.G13.Proc.hughes_step
#print axioms PWS.LKStar.G13.Proc.hughes_eager
#print axioms PWS.LKStar.G13.Proc.terminates
#print axioms PWS.LKStar.Units.Structural.G13.Proc.eliminate_iff
#print axioms PWS.LKStar.Units.Structural.G13.Proc.rules_agree
#print axioms PWS.LKStar.Units.Structural.G13.Proc.early_agreement
#print axioms PWS.LKStar.Units.Structural.G13.Proc.early_fair
#print axioms PWS.LKStar.Units.Structural.G13.Proc.early_hollow
#print axioms PWS.LKStar.Units.Structural.G13.Proc.thin_iff
#print axioms PWS.LKStar.Units.Structural.G13.Proc.early_weak
#print axioms PWS.LKStar.Units.Structural.G13.Proc.strong_agree
#print axioms PWS.LKStar.Units.Structural.G13.Proc.i3
#print axioms PWS.LKStar.Units.Structural.G13.Proc.Copied.not_kept
#print axioms PWS.LKStar.Units.Structural.G13.Proc.Copied.differs
#print axioms PWS.LKStar.Units.Structural.G13.Proc.Weakened.differs

/-! ## I4: McKinley's reductions -/
#print axioms PWS.LKStar.Units.Structural.G13.Net.Step.good
#print axioms PWS.LKStar.Units.Structural.G13.Net.Act.ends
#print axioms PWS.LKStar.Units.Structural.G13.Net.Act.stops_iff
#print axioms PWS.LKStar.Units.Structural.G13.Net.correct_iff
#print axioms PWS.LKStar.Units.Structural.G13.Net.good_iff
#print axioms PWS.LKStar.Units.Structural.G13.Net.i4
#print axioms PWS.LKStar.Units.Structural.G13.Net.i4_results
#print axioms PWS.LKStar.Units.Structural.G13.Net.i4_plain
#print axioms PWS.LKStar.Units.Structural.G13.Net.Copied.arbitrary_subnets
