import ProofsWithoutSyntax

/-! Axiom audit for the questions left open in G10. Only `propext`, `Classical.choice` and
`Quot.sound` may appear. -/

/-! The six lemmas of docs/classical/propositional/cut-steps-and-derivations.md, restated over states with units. -/

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open scoped Classical
open PWS.LKStar.Units.Image (Annals)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen PWS.LKStar.Units.Structural.Gentzen.Graft
open PWS.LKStar.Units.Structural.Perm (Addr)
open PWS.LKStar.Units.Structural.Elementary (Panel Batch)

example {A : Formula} {L M : Seq} {a b : Code} : Free a (A::L) → Free b (A.dual::M) →
    ∃ x l y m, Rep a (x::l) ∧ Rep b (y::m) ∧ y.ty = x.ty.dual ∧ x.ty = A ∧
      Match (.cut A L M a b) (.cut (rank x.ty) x l y m) (look l) (look m) := match_start

example {j : Label} {c c' : Ctl} {a : Panel} {U V : Gentzen.Mask} : Go j c c' → Match c a U V →
    ∃ i b, i ≤ debt a ∧ Answer Beat j i a b ∧ Match c' b U V := forward_bounded

example {j : Label} {c : Ctl} {a b : Panel} {U V : Gentzen.Mask} : Beat j a b → Match c a U V →
    Lively b → Reply j c b U V := reflect

example {r : Code} {a : Panel} {U V : Gentzen.Mask} : Match (.done r) a U V →
    ∃ n l k, n ≤ debt a ∧ Quiet Beat n a (.val l k) ∧ Rep r (l ++ k) ∧ Within l U ∧
      Within k V := exit_left

example {b : Batch} {o : Bool} {xs ys : List Addr} {k : Label} {c c' : Ctl}
    {r : Finset b.L.Hit} : Go k c c' → Cast b o xs ys c r → Vital c' →
    (k ≠ .plug ∧ Cast b o xs ys c' r) ∨
      (k = .plug ∧ ∃ i ∈ r, Cast b o xs ys c' (r.erase i)) := Cast.forward

example {b : Batch} {o : Bool} {xs ys : List Addr} {c : Ctl} {r : Finset b.L.Hit}
    {i : b.L.Hit} : Cast b o xs ys c r → i ∈ r →
    ∃ u a a', Run Fair u c a ∧ .plug ∉ u ∧ u.count .silent ≤ 1 ∧ Fair .plug a a' ∧
      Cast b o xs ys a' (r.erase i) := fun h m => h.reach m

end PWS.LKStar.Units.Structural.Stepwise

-- Contexts that are not inspected
#print axioms PWS.LKStar.Opaque.Shift.rebracket
#print axioms PWS.LKStar.Opaque.Shift.view_push
#print axioms PWS.LKStar.Opaque.Shift.shallow_apart
#print axioms PWS.LKStar.Opaque.Shift.conjecture_false
-- Finite families: transport
#print axioms PWS.LKStar.Weak.Full.piY_mixes
#print axioms PWS.LKStar.Weak.Full.gc_piY_mixes
#print axioms PWS.LKStar.Weak.Full.free_incomplete
#print axioms PWS.LKStar.Weak.Full.mixfree_incomplete
#print axioms PWS.LKStar.Units.Structural.FromFree.full_iso
#print axioms PWS.LKStar.Units.Structural.FromFree.full_law
#print axioms PWS.LKStar.Units.Structural.FromFree.law_m4idAt
#print axioms PWS.LKStar.Units.Structural.FromFree.erasure_law
#print axioms PWS.LKStar.Units.Structural.FromFree.plain_full
#print axioms PWS.LKStar.Units.Structural.FromFree.proves_back
#print axioms PWS.LKStar.Units.Structural.FromFree.plug_back
#print axioms PWS.LKStar.Units.Structural.FromFree.fill_back
#print axioms PWS.LKStar.Units.Structural.FromFree.step_back
#print axioms PWS.LKStar.Units.Structural.FromFree.rotation_back
#print axioms PWS.LKStar.Units.Structural.FromFree.erasure_back
#print axioms PWS.LKStar.Units.Structural.FromFree.basic_back
#print axioms PWS.LKStar.Units.Structural.FromFree.gen_back
#print axioms PWS.LKStar.Units.Structural.FromFree.move_back
#print axioms PWS.LKStar.Units.Structural.FromFree.path_back
#print axioms PWS.LKStar.Units.Structural.FromFree.units_incomplete
#print axioms PWS.LKStar.Units.Structural.FromFree.units_free_incomplete
-- Finite families: marks without the empty proof
#print axioms PWS.LKStar.Syn.mixless_length
#print axioms PWS.LKStar.Syn.mixless_linear
#print axioms PWS.LKStar.Syn.mixless_starFree
#print axioms PWS.LKStar.Syn.mixless_bounded
#print axioms PWS.LKStar.Syn.mixless_step
#print axioms PWS.LKStar.Syn.mixless_sound
#print axioms PWS.LKStar.Syn.mixless_presents
#print axioms PWS.LKStar.Syn.mixless_free_presents
#print axioms PWS.LKStar.Units.Structural.Syn.root_count
#print axioms PWS.LKStar.Units.Structural.Syn.gap
#print axioms PWS.LKStar.Units.Structural.Syn.step_count
#print axioms PWS.LKStar.Units.Structural.Syn.ends_iso
#print axioms PWS.LKStar.Units.Structural.Syn.no_path
#print axioms PWS.LKStar.Units.Structural.Syn.not_presents
#print axioms PWS.LKStar.Units.Structural.Syn.not_free_presents
-- Finite families: exchange of stored addresses
#print axioms PWS.LKStar.Weak.Marked.Raw.MF.kill_copy
#print axioms PWS.LKStar.Weak.Marked.Raw.MF.kill_one
#print axioms PWS.LKStar.Weak.Marked.Raw.MF.kill_all
#print axioms PWS.LKStar.Weak.Marked.Raw.MF.kill_rule
#print axioms PWS.LKStar.Weak.Marked.Raw.MF.kill_rotation
#print axioms PWS.LKStar.Weak.Marked.Raw.MF.kill_path
#print axioms PWS.LKStar.Weak.Marked.Raw.MF.kill_steps
#print axioms PWS.LKStar.Weak.Full.Raw.mixfree_complete
#print axioms PWS.LKStar.Syn.mixlessRaw_length
#print axioms PWS.LKStar.Syn.mixlessRaw_size
#print axioms PWS.LKStar.Syn.mixless_raw_presentation
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.end_exists
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.live_lax
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.lax_moved
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.iso_dead
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.swap_sound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.excise_general
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.excise_sound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.excise_single
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.leafy_root
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.kill_copy
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.kill_one
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.kill_truth_copy
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.kill_truth
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.kill_all
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.kill_rule
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.kill_rotation
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.kill_path
#print axioms PWS.LKStar.Units.Structural.Weak.Marked.Raw.kill_steps
#print axioms PWS.LKStar.Units.Structural.Weak.Full.plug_concl_cancel
#print axioms PWS.LKStar.Units.Structural.Weak.Full.LocalMove.gen
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.RawRoot.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.RawMove.sound
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.raw_of_step
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.lift_raw
#print axioms PWS.LKStar.Units.Structural.Weak.Full.Raw.raw_complete
#print axioms PWS.LKStar.Units.Structural.Weak.Full.hubIso_of_full
#print axioms PWS.LKStar.Units.Structural.Weak.Full.RawScheme.Step.iso
#print axioms PWS.LKStar.Units.Structural.Syn.rawSchemas_raw
#print axioms PWS.LKStar.Units.Structural.Syn.rawSchemas_bounded
#print axioms PWS.LKStar.Units.Structural.Syn.rawSchemas_root
#print axioms PWS.LKStar.Units.Structural.Syn.rawSchemas_sound
#print axioms PWS.LKStar.Units.Structural.Syn.rawFamily_size
#print axioms PWS.LKStar.Units.Structural.Syn.raw_application
#print axioms PWS.LKStar.Units.Structural.Syn.raw_path_iso
#print axioms PWS.LKStar.Units.Structural.Syn.raw_presentation
#print axioms PWS.LKStar.Units.Structural.Syn.raw_mixfree_presentation
#print axioms PWS.LKStar.Units.Structural.Syn.rawFamily_length
-- Single steps with units
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.vital
#print axioms PWS.LKStar.Units.Structural.Stepwise.fair_of_return
#print axioms PWS.LKStar.Units.Structural.Stepwise.fair_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.match_start
#print axioms PWS.LKStar.Units.Structural.Stepwise.solve_of_run
#print axioms PWS.LKStar.Units.Structural.Stepwise.run_of_solve
#print axioms PWS.LKStar.Units.Structural.Stepwise.Sits.flat
#print axioms PWS.LKStar.Units.Structural.Stepwise.Sits.plan
#print axioms PWS.LKStar.Units.Structural.Stepwise.Plan.send
#print axioms PWS.LKStar.Units.Structural.Stepwise.Plan.blank
#print axioms PWS.LKStar.Units.Structural.Stepwise.cast_left
#print axioms PWS.LKStar.Units.Structural.Stepwise.cast_right
#print axioms PWS.LKStar.Units.Structural.Stepwise.cast_dropL
#print axioms PWS.LKStar.Units.Structural.Stepwise.cast_dropR
#print axioms PWS.LKStar.Units.Structural.Stepwise.cast_open_left
#print axioms PWS.LKStar.Units.Structural.Stepwise.cast_open_right
#print axioms PWS.LKStar.Units.Structural.Stepwise.install_shows
#print axioms PWS.LKStar.Units.Structural.Stepwise.forward_tree
#print axioms PWS.LKStar.Units.Structural.Stepwise.Around.fill
#print axioms PWS.LKStar.Units.Structural.Stepwise.Around.go
#print axioms PWS.LKStar.Units.Structural.Stepwise.Around.beat
#print axioms PWS.LKStar.Units.Structural.Stepwise.Around.comp
#print axioms PWS.LKStar.Units.Structural.Stepwise.Around.forward
#print axioms PWS.LKStar.Units.Structural.Stepwise.Around.reflect
#print axioms PWS.LKStar.Units.Structural.Stepwise.fire_children
#print axioms PWS.LKStar.Units.Structural.Stepwise.nest_run
#print axioms PWS.LKStar.Units.Structural.Stepwise.Nest.progress
#print axioms PWS.LKStar.Units.Structural.Stepwise.nest_phase
#print axioms PWS.LKStar.Units.Structural.Stepwise.turn_under
#print axioms PWS.LKStar.Units.Structural.Stepwise.admit_under
#print axioms PWS.LKStar.Units.Structural.Stepwise.trek_under
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.transfer
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.transfer_settled
#print axioms PWS.LKStar.Units.Structural.Stepwise.shift_transfer
#print axioms PWS.LKStar.Units.Structural.Stepwise.some_ready
#print axioms PWS.LKStar.Units.Structural.Stepwise.Cast.unheard
#print axioms PWS.LKStar.Units.Structural.Stepwise.reflect_tree
#print axioms PWS.LKStar.Units.Structural.Stepwise.Beat.tick
#print axioms PWS.LKStar.Units.Structural.Stepwise.beat_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.Redex.debt
#print axioms PWS.LKStar.Units.Structural.Stepwise.Beat.debt
#print axioms PWS.LKStar.Units.Structural.Stepwise.Quiet.bound
#print axioms PWS.LKStar.Units.Structural.Stepwise.core_at
#print axioms PWS.LKStar.Units.Structural.Stepwise.Follows.fill
#print axioms PWS.LKStar.Units.Structural.Stepwise.scene_return
#print axioms PWS.LKStar.Units.Structural.Stepwise.scene_equation
#print axioms PWS.LKStar.Units.Structural.Stepwise.Redex.book
#print axioms PWS.LKStar.Units.Structural.Stepwise.Beat.book
#print axioms PWS.LKStar.Units.Structural.Stepwise.book_steps
#print axioms PWS.LKStar.Units.Structural.Stepwise.book_typed
#print axioms PWS.LKStar.Units.Structural.Stepwise.book_unique
#print axioms PWS.LKStar.Units.Structural.Stepwise.Cast.vital
#print axioms PWS.LKStar.Units.Structural.Stepwise.Cast.forward
#print axioms PWS.LKStar.Units.Structural.Stepwise.Cast.reach
#print axioms PWS.LKStar.Units.Structural.Stepwise.Cast.settle
#print axioms PWS.LKStar.Units.Structural.Stepwise.Cast.value
#print axioms PWS.LKStar.Units.Structural.Stepwise.leafed_tree
#print axioms PWS.LKStar.Units.Structural.Stepwise.shown_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.solid
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.damaged
#print axioms PWS.LKStar.Units.Structural.Stepwise.Around.silent
#print axioms PWS.LKStar.Units.Structural.Stepwise.settled_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.Faded.empty_fragment
#print axioms PWS.LKStar.Units.Structural.Stepwise.Turn.erase
#print axioms PWS.LKStar.Units.Structural.Stepwise.Edge.rows
#print axioms PWS.LKStar.Units.Structural.Stepwise.Edge.chart
#print axioms PWS.LKStar.Units.Structural.Stepwise.open_literal
#print axioms PWS.LKStar.Units.Structural.Stepwise.answer_literal
#print axioms PWS.LKStar.Units.Structural.Stepwise.Fine.typed
#print axioms PWS.LKStar.Units.Structural.Stepwise.Go.fine
#print axioms PWS.LKStar.Units.Structural.Stepwise.Go.implements
#print axioms PWS.LKStar.Units.Structural.Stepwise.sweep_live
#print axioms PWS.LKStar.Units.Structural.Stepwise.reads_live
#print axioms PWS.LKStar.Units.Structural.Stepwise.Returns.lively
#print axioms PWS.LKStar.Units.Structural.Stepwise.Returns.proper
#print axioms PWS.LKStar.Units.Structural.Stepwise.kept_of_returns
#print axioms PWS.LKStar.Units.Structural.Stepwise.kept_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.forward_run
#print axioms PWS.LKStar.Units.Structural.Stepwise.reflect_run
#print axioms PWS.LKStar.Units.Structural.Stepwise.exit_left
#print axioms PWS.LKStar.Units.Structural.Stepwise.exit_right
#print axioms PWS.LKStar.Units.Structural.Stepwise.complete_left
#print axioms PWS.LKStar.Units.Structural.Stepwise.complete_right
#print axioms PWS.LKStar.Units.Structural.Stepwise.returns_together
#print axioms PWS.LKStar.Units.Structural.Stepwise.turn_stays
#print axioms PWS.LKStar.Units.Structural.Stepwise.settle_stays
#print axioms PWS.LKStar.Units.Structural.Stepwise.settled_stays
#print axioms PWS.LKStar.Units.Structural.Stepwise.trek_stays
#print axioms PWS.LKStar.Units.Structural.Stepwise.shift_stays
#print axioms PWS.LKStar.Units.Structural.Stepwise.scope_stays
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.active
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.settled
#print axioms PWS.LKStar.Units.Structural.Stepwise.close_pending
#print axioms PWS.LKStar.Units.Structural.Stepwise.phase_works
#print axioms PWS.LKStar.Units.Structural.Stepwise.journal_works
#print axioms PWS.LKStar.Units.Structural.Stepwise.Sweep.count
#print axioms PWS.LKStar.Units.Structural.Stepwise.calculate_count
#print axioms PWS.LKStar.Units.Structural.Stepwise.rep_total
#print axioms PWS.LKStar.Units.Structural.Stepwise.run_count
#print axioms PWS.LKStar.Units.Structural.Stepwise.Turned.eight
#print axioms PWS.LKStar.Units.Structural.Stepwise.Turned.twelve
#print axioms PWS.LKStar.Units.Structural.Stepwise.Turned.outside
#print axioms PWS.LKStar.Units.Structural.Stepwise.Turned.no_solve
#print axioms PWS.LKStar.Units.Structural.Stepwise.no_unrestricted
#print axioms PWS.LKStar.Units.Structural.Stepwise.Firm.paint
#print axioms PWS.LKStar.Units.Structural.Stepwise.firm_code
#print axioms PWS.LKStar.Units.Structural.Stepwise.Firm.rename
#print axioms PWS.LKStar.Units.Structural.Stepwise.Holds.firm
#print axioms PWS.LKStar.Units.Structural.Stepwise.Path.paint
#print axioms PWS.LKStar.Units.Structural.Stepwise.path_of
#print axioms PWS.LKStar.Units.Structural.Stepwise.close_ex
#print axioms PWS.LKStar.Units.Structural.Stepwise.match_mix
#print axioms PWS.LKStar.Units.Structural.Stepwise.close_mix
#print axioms PWS.LKStar.Units.Structural.Stepwise.match_tensor
#print axioms PWS.LKStar.Units.Structural.Stepwise.close_tensor
#print axioms PWS.LKStar.Units.Structural.Stepwise.match_turn
#print axioms PWS.LKStar.Units.Structural.Stepwise.close_turn
#print axioms PWS.LKStar.Units.Structural.Stepwise.match_seal
#print axioms PWS.LKStar.Units.Structural.Stepwise.close_seal
#print axioms PWS.LKStar.Units.Structural.Stepwise.Holds.carry
#print axioms PWS.LKStar.Units.Structural.Stepwise.Good.carry
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.carry
#print axioms PWS.LKStar.Units.Structural.Stepwise.Renaming.of_same
#print axioms PWS.LKStar.Units.Structural.Stepwise.Cast.carry
#print axioms PWS.LKStar.Units.Structural.Stepwise.supports_alike
#print axioms PWS.LKStar.Units.Structural.Stepwise.supports_of_program
#print axioms PWS.LKStar.Units.Structural.Stepwise.program_of_supports
#print axioms PWS.LKStar.Units.Structural.Stepwise.reflect_trek
#print axioms PWS.LKStar.Units.Structural.Stepwise.Journal.each
#print axioms PWS.LKStar.Units.Structural.Stepwise.Journal.trace
#print axioms PWS.LKStar.Units.Structural.Stepwise.Journal.program
#print axioms PWS.LKStar.Units.Structural.Stepwise.Journal.runs
#print axioms PWS.LKStar.Units.Structural.Stepwise.journal_of_program
#print axioms PWS.LKStar.Units.Structural.Stepwise.journal_of_trace
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.vital_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.ends_vital
#print axioms PWS.LKStar.Units.Structural.Stepwise.Level.ends
#print axioms PWS.LKStar.Units.Structural.Stepwise.Level.closed
#print axioms PWS.LKStar.Units.Structural.Stepwise.Literal.check
#print axioms PWS.LKStar.Units.Structural.Stepwise.no_level
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.fit
#print axioms PWS.LKStar.Units.Structural.Stepwise.Redex.proper
#print axioms PWS.LKStar.Units.Structural.Stepwise.Beat.proper
#print axioms PWS.LKStar.Units.Structural.Stepwise.Go.keeps
#print axioms PWS.LKStar.Units.Structural.Stepwise.Redex.lost
#print axioms PWS.LKStar.Units.Structural.Stepwise.Beat.lost
#print axioms PWS.LKStar.Units.Structural.Stepwise.match_exact
#print axioms PWS.LKStar.Units.Structural.Stepwise.Exact.between
#print axioms PWS.LKStar.Units.Structural.Stepwise.Exact.returns
#print axioms PWS.LKStar.Units.Structural.Stepwise.Exact.closed
#print axioms PWS.LKStar.Units.Structural.Stepwise.empty_part
#print axioms PWS.LKStar.Units.Structural.Stepwise.Sample.facts
#print axioms PWS.LKStar.Units.Structural.Stepwise.no_exact
#print axioms PWS.LKStar.Units.Structural.Stepwise.no_exact_entry
#print axioms PWS.LKStar.Units.Structural.Stepwise.no_exact_between
#print axioms PWS.LKStar.Units.Structural.Stepwise.held_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.no_exact_held
#print axioms PWS.LKStar.Units.Structural.Stepwise.endless
#print axioms PWS.LKStar.Units.Structural.Stepwise.route_fixed
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.entry
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.fine
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.panel
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.ranked
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.lively
#print axioms PWS.LKStar.Units.Structural.Stepwise.meets_rest
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.vital
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.lively
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.ready
#print axioms PWS.LKStar.Units.Structural.Stepwise.survivor_rename
#print axioms PWS.LKStar.Units.Structural.Stepwise.book_recolour
#print axioms PWS.LKStar.Units.Structural.Stepwise.reads_recolour
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.alpha
#print axioms PWS.LKStar.Units.Structural.Stepwise.Sided.renaming
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.renamed
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.redrawn
#print axioms PWS.LKStar.Units.Structural.Stepwise.drawn_rename
#print axioms PWS.LKStar.Units.Structural.Stepwise.Nest.step
#print axioms PWS.LKStar.Units.Structural.Stepwise.Nest.walk
#print axioms PWS.LKStar.Units.Structural.Stepwise.Nest.comp
#print axioms PWS.LKStar.Units.Structural.Stepwise.packet_nest
#print axioms PWS.LKStar.Units.Structural.Stepwise.sound_split
#print axioms PWS.LKStar.Units.Structural.Stepwise.sound_right
#print axioms PWS.LKStar.Units.Structural.Stepwise.sound_left
#print axioms PWS.LKStar.Units.Structural.Stepwise.sound_tensor
#print axioms PWS.LKStar.Units.Structural.Stepwise.follow_ready
#print axioms PWS.LKStar.Units.Structural.Stepwise.root_blocked
#print axioms PWS.LKStar.Units.Structural.Stepwise.fixed_blocked
#print axioms PWS.LKStar.Units.Structural.Stepwise.lost_of
#print axioms PWS.LKStar.Units.Structural.Stepwise.lost_class
#print axioms PWS.LKStar.Units.Structural.Stepwise.lost_class_exists
#print axioms PWS.LKStar.Units.Structural.Stepwise.sites_length
#print axioms PWS.LKStar.Units.Structural.Stepwise.sites_nodup
#print axioms PWS.LKStar.Units.Structural.Stepwise.sites_stack
#print axioms PWS.LKStar.Units.Structural.Stepwise.claims_cover
#print axioms PWS.LKStar.Units.Structural.Stepwise.claims_disjoint
#print axioms PWS.LKStar.Units.Structural.Stepwise.owners_nodup
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.owners
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.owned
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.cuts
#print axioms PWS.LKStar.Units.Structural.Stepwise.Go.load
#print axioms PWS.LKStar.Units.Structural.Stepwise.Run.load
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.run
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.once
#print axioms PWS.LKStar.Units.Structural.Stepwise.Path.reach
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.reach
#print axioms PWS.LKStar.Units.Structural.Stepwise.Path.finish
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.finish
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.settle
#print axioms PWS.LKStar.Units.Structural.Stepwise.meets_papers
#print axioms PWS.LKStar.Units.Structural.Stepwise.meets_leaf
#print axioms PWS.LKStar.Units.Structural.Stepwise.meets_final
#print axioms PWS.LKStar.Units.Structural.Stepwise.meets_start
#print axioms PWS.LKStar.Units.Structural.Stepwise.schedule_forward
#print axioms PWS.LKStar.Units.Structural.Stepwise.schedule_backward
#print axioms PWS.LKStar.Units.Structural.Stepwise.some_assembly
#print axioms PWS.LKStar.Units.Structural.Stepwise.recovered
#print axioms PWS.LKStar.Units.Structural.Stepwise.no_edge
#print axioms PWS.LKStar.Units.Structural.Stepwise.reflect_cut
#print axioms PWS.LKStar.Units.Structural.Stepwise.reflect_send
#print axioms PWS.LKStar.Units.Structural.Stepwise.reflect_main
#print axioms PWS.LKStar.Units.Structural.Stepwise.reflect
#print axioms PWS.LKStar.Units.Structural.Stepwise.Shift.erase
#print axioms PWS.LKStar.Units.Structural.Stepwise.shift_inside
#print axioms PWS.LKStar.Units.Structural.Stepwise.shift_start
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.shares
#print axioms PWS.LKStar.Units.Structural.Stepwise.Cast.shares
#print axioms PWS.LKStar.Units.Structural.Stepwise.Meets.claims
#print axioms PWS.LKStar.Units.Structural.Stepwise.forward_cut
#print axioms PWS.LKStar.Units.Structural.Stepwise.forward_send
#print axioms PWS.LKStar.Units.Structural.Stepwise.match_pair
#print axioms PWS.LKStar.Units.Structural.Stepwise.forward_main
#print axioms PWS.LKStar.Units.Structural.Stepwise.match_second
#print axioms PWS.LKStar.Units.Structural.Stepwise.match_resume
#print axioms PWS.LKStar.Units.Structural.Stepwise.forward_resume
#print axioms PWS.LKStar.Units.Structural.Stepwise.forward
#print axioms PWS.LKStar.Units.Structural.Stepwise.forward_bounded
#print axioms PWS.LKStar.Units.Structural.Stepwise.rep_bits
#print axioms PWS.LKStar.Units.Structural.Stepwise.rep_same
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.same
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.sockets
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.wrong_socket
#print axioms PWS.LKStar.Units.Structural.Stepwise.free_row
#print axioms PWS.LKStar.Units.Structural.Stepwise.rep_of_view
#print axioms PWS.LKStar.Units.Structural.Stepwise.convert_of
#print axioms PWS.LKStar.Units.Structural.Stepwise.display
#print axioms PWS.LKStar.Units.Structural.Stepwise.run_walk
#print axioms PWS.LKStar.Units.Structural.Stepwise.run_progress
#print axioms PWS.LKStar.Units.Structural.Stepwise.forward_trek
#print axioms PWS.LKStar.Units.Structural.Stepwise.trek_of_act
#print axioms PWS.LKStar.Units.Structural.Stepwise.trek_of_program
#print axioms PWS.LKStar.Units.Structural.Stepwise.trek_of_step
#print axioms PWS.LKStar.Units.Structural.Stepwise.trek_of_trace
#print axioms PWS.LKStar.Units.Structural.Stepwise.trace_of_trek
#print axioms PWS.LKStar.Units.Structural.Stepwise.vital_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.vital
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.pending
#print axioms PWS.LKStar.Units.Structural.Stepwise.ax_idle
#print axioms PWS.LKStar.Units.Structural.Stepwise.ax_left
#print axioms PWS.LKStar.Units.Structural.Stepwise.ax_right
#print axioms PWS.LKStar.Units.Structural.Stepwise.one_idle
#print axioms PWS.LKStar.Units.Structural.Stepwise.Trail.forward
#print axioms PWS.LKStar.Units.Structural.Stepwise.elim_of_run
#print axioms PWS.LKStar.Units.Structural.Stepwise.program_of_trek
#print axioms PWS.LKStar.Units.Structural.Stepwise.Match.returns
#print axioms PWS.LKStar.Units.Structural.Stepwise.returns_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.ends_iff
#print axioms PWS.LKStar.Units.Structural.Stepwise.quiet_keeps
#print axioms PWS.LKStar.Units.Structural.Stepwise.progress
#print axioms PWS.LKStar.Units.Structural.Stepwise.Go.idle
#print axioms PWS.LKStar.Units.Structural.Stepwise.genuine
#print axioms PWS.LKStar.Units.Structural.Stepwise.genuine_phase
#print axioms PWS.LKStar.Units.Structural.Derivation.Seat.Faces.forward
#print axioms PWS.LKStar.Units.Structural.Derivation.Seat.Faces.reflect
#print axioms PWS.LKStar.Units.Structural.Derivation.Seat.Faces.exit
#print axioms PWS.LKStar.Units.Structural.Derivation.Seat.Faces.back
#print axioms PWS.LKStar.Units.Structural.Derivation.Rim.split
#print axioms PWS.LKStar.Units.Structural.Derivation.Rim.act
#print axioms PWS.LKStar.Units.Structural.Derivation.Act.rim
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.Reads.unique
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.Suits.shown
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.Suits.reads
#print axioms PWS.LKStar.Units.Structural.Derivation.Half.Suits.equate
#print axioms PWS.LKStar.Units.Structural.Derivation.Rim.find_half
#print axioms PWS.LKStar.Units.Structural.Derivation.Rim.find_code
#print axioms PWS.LKStar.Units.Structural.Derivation.Move.erase
#print axioms PWS.LKStar.Units.Structural.Derivation.meet_start
#print axioms PWS.LKStar.Units.Structural.Derivation.Meet.same_cut
#print axioms PWS.LKStar.Units.Structural.Derivation.Meet.forward
#print axioms PWS.LKStar.Units.Structural.Derivation.Meet.reflect
#print axioms PWS.LKStar.Units.Structural.Derivation.Meet.forward_trek
#print axioms PWS.LKStar.Units.Structural.Derivation.Meet.reflect_trek
#print axioms PWS.LKStar.Units.Structural.Derivation.Meet.returns
#print axioms PWS.LKStar.Units.Structural.Derivation.trek_of_act
#print axioms PWS.LKStar.Units.Structural.Derivation.trek_of_program
#print axioms PWS.LKStar.Units.Structural.Derivation.run_of_trek
#print axioms PWS.LKStar.Units.Structural.Derivation.allow_of_return
#print axioms PWS.LKStar.Units.Structural.Derivation.admit_of_return
#print axioms PWS.LKStar.Units.Structural.Derivation.follows_steps
#print axioms PWS.LKStar.Units.Structural.Derivation.follows_moves
#print axioms PWS.LKStar.Units.Structural.Derivation.checkpoints
#print axioms PWS.LKStar.Units.Structural.Derivation.Move.under
#print axioms PWS.LKStar.Units.Structural.Derivation.Draw.under
#print axioms PWS.LKStar.Units.Structural.Derivation.Admit.under
#print axioms PWS.LKStar.Units.Structural.Derivation.Allow.under
#print axioms PWS.LKStar.Units.Structural.Derivation.Meet.under
#print axioms PWS.LKStar.Units.Structural.Derivation.busy_progress
#print axioms PWS.LKStar.Units.Structural.Derivation.rest_progress
#print axioms PWS.LKStar.Units.Structural.Derivation.finite_maximal
#print axioms PWS.LKStar.Units.Structural.Derivation.evaluated_stops
#print axioms PWS.LKStar.Units.Structural.Derivation.endless
#print axioms PWS.LKStar.Units.Structural.Derivation.diverges
