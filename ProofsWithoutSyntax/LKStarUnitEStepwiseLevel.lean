import ProofsWithoutSyntax.LKStarUnitEStepwiseLimits
import ProofsWithoutSyntax.LKStarUnitEStepwiseAdequate

/-! # The same limit for a literal phase

Here the graph can always finish. It only installs pending copies. The
strategy can still copy a mark to a blank socket and lose its return.
So the condition has to be put on the syntactic side. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Elementary (Panel Batch)

variable {c c' : Ctl} {u v : List Label} {U V : Mask} {a : Panel} {b : Batch}
  {R : Ctl → Finset b.L.Hit → Prop} {r s : Finset b.L.Hit}

/-- No socket is marked while the cut formula is truth. The other side of
such a cut is falsum, which has no proof term to copy. The strategy never
opens such a packet, but the relation alone does not exclude it. -/
def Unmarked : Ctl → Prop
  | .send A _ _ w _ => A = top → ∀ B, (B,true) ∉ w
  | .ex _ _ c | .wk _ c | .par c | .ctr c | .turn _ _ c | .wait _ _ _ _ _ _ c
  | .seal _ _ _ _ c => Unmarked c
  | .mix _ _ _ a b | .tensor _ _ _ a b | .fire _ _ _ _ _ a b => Unmarked a ∧ Unmarked b
  | _ => True

/-- On related pairs the checks on marks of the syntax and the one of G8d
agree. All of them read the present state and nothing else. -/
theorem Match.vital_iff (h : Match c a U V) : (Vital c ∧ Unmarked c) ↔ a.proper := by
  refine ⟨fun o => ?_,fun o => ⟨h.vital o,?_⟩⟩
  · induction h with
    | done bk rd hr u v =>
      exact ((returns_together (.done bk rd hr u v)).mp ⟨[],_,.nil _⟩).proper
    | cut => trivial
    | @send _ _ _ _ w _ _ _ α _ _ hp e hc =>
      subst e
      obtain ⟨⟨q,k,t,g,j⟩,n⟩ := o
      have e : ctx (input α) = source (pattern α) := Stepwise.ctx_whole (α:=α)
      rw [← e] at t g
      have k := (hp.change t).clean ⟨_,g⟩
      rw [(g.unique k.light).2] at j
      exact ⟨fun x m => ⟨hc _ (List.mem_map.mpr ⟨_,m,rfl⟩),(marks_bits (α:=α)).mp j _ m rfl⟩,
        fun t x m => n t x.ty (List.mem_map.mpr ⟨_,m,rfl⟩)⟩
    | ex _ _ _ _ _ i | wk _ _ i | par _ _ i | ctr _ _ i | turn _ _ _ i => exact i o
    | wait _ _ _ _ _ _ _ _ _ i | «seal» _ _ _ _ _ i => exact i o
    | mix _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ i j =>
      exact ⟨i ⟨o.1.1,o.2.1⟩,j ⟨o.1.2,o.2.2⟩⟩
    | fire _ _ _ _ _ _ _ _ _ _ _ i j => exact ⟨i ⟨o.1.1,o.2.1⟩,j ⟨o.1.2,o.2.2⟩⟩
  · induction h with
    | done | cut => trivial
    | send _ e =>
      subst e
      intro t B m
      obtain ⟨⟨x,b⟩,k,e⟩ := List.mem_map.mp m
      cases e
      exact o.2 t x k
    | ex _ _ _ _ _ i | wk _ _ i | par _ _ i | ctr _ _ i | turn _ _ _ i => exact i o
    | wait _ _ _ _ _ _ _ _ _ i | «seal» _ _ _ _ _ i => exact i o
    | mix _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ i j => exact ⟨i o.1,j o.2⟩
    | fire _ _ _ _ _ _ _ _ _ _ _ i j => exact ⟨i o.1,j o.2⟩

/-- So the checks decide which states have a completed run. -/
theorem ends_vital (h : Match c a U V) : Ends c ↔ Vital c ∧ Unmarked c :=
  (ends_iff h).trans h.vital_iff.symm

/-- The least that a correspondence would have to satisfy when a phase
is a box of pending copies. No condition on names is imposed. -/
structure Level (b : Batch) (R : Ctl → Finset b.L.Hit → Prop) : Prop where
  forward : ∀ {j c c' r}, R c r → Go j c c' → ∃ r' ⊆ r, R c' r'
  reflect : ∀ {c r i}, R c r → i ∈ r → ∃ v c', Run Go v c c' ∧ R c' (r.erase i)
  right : ∀ {c}, R c ∅ → Ends c

/-- A related state has a return. Install the pending copies one by one
and read the answers. -/
theorem Level.ends (E : Level b R) (h : R c r) : Ends c := by
  induction r using Finset.strongInduction generalizing c with
  | H r ih =>
    by_cases e : r = ∅
    · subst e; exact E.right h
    · obtain ⟨i,m⟩ := Finset.nonempty_iff_ne_empty.mpr e
      obtain ⟨v,c',g,h'⟩ := E.reflect h m
      obtain ⟨w,d,g'⟩ := ih _ (Finset.erase_ssubset m) h'
      exact ⟨_,d,g.trans g'⟩

/-- So every state that the strategy reaches from a related one has a
return, if all its moves are to be simulated. -/
theorem Level.closed (E : Level b R) (h : R c r) (g : Run Go u c c') : Ends c' := by
  induction g generalizing r with
  | nil => exact E.ends h
  | cons e _ i =>
    obtain ⟨_,_,h'⟩ := E.forward h e
    exact i h'

namespace Literal

open PWS.LKStar.Units.Structural.Compound.Examples (pn pp)

abbrev X := lit 0 false

/-- A contraction whose first copy was weakened, against an axiom. -/
abbrev first : Code := .ctr (.wk X (.ax 0))
abbrev second : Code := .ex .swap (.ax 0)
abbrev start : Ctl := .cut X [X.dual] [X] first second

/-- After the contraction both copies are marked, the blank one too. -/
abbrev stuck : Ctl :=
  .send X [X] second [(X,true),(X,true),(X.dual,false)] (.wk X (.ax 0))

lemma rep_ax : Rep (.ax 0) [pp 0,pn 0] := (Paint.ax 0 0).rep (Sound.ax 0 0)
lemma rep_first : Rep first [pp 0,pn 0] := (rep_ax.wk X).ctr (.left (pp 0))
lemma rep_second : Rep second [pn 0,pp 0] := rep_ax.ex .swap

lemma light : Light first [X,X.dual] [true,true] := .ctr (.wk X (.ax 0))

lemma run : Run Go [.take true,.split] start stuck := by
  have p : LitHead first (X::[X.dual]) := ⟨_,light⟩
  have q : LitHead second (X.dual::[X]) := ⟨[true],.ex .swap (.ax 0)⟩
  refine .cons (.left p q trivial) (.cons ?_ (.nil _))
  exact .split (w:=[(X.dual,false)]) ⟨_,light⟩

lemma entry : Match start (.cut (rank X) (pp 0) [pn 0] (pn 0) [pp 0])
    (look [pn 0]) (look [pp 0]) := .entry rep_first rep_second rfl

lemma match_stuck : ∃ a V, Match stuck a (look [pn 0]) V ∧ ¬ a.proper := by
  refine ⟨.send 0 X (pn 0) [pp 0] [(gap X,true),(pp 0,true),(pn 0,false)],look [pp 0],
    .send (rep_ax.wk X) rfl (by simp [Charged]) rep_second rfl trivial le_rfl
      (source_look (l:=[pp 0])).symm (within_look _) (within_look _),fun o => ?_⟩
  exact (proper_true.mp o.1).1.2 rfl

lemma stuck_fails : ¬ Ends stuck := by
  obtain ⟨a,V,h,n⟩ := match_stuck
  exact fun e => n ((ends_iff h).mp e)

/-- The entry itself has a completed run. Only this path is lost. -/
lemma start_ends : Ends start := (ends_iff entry).mpr trivial

/-- The check on marks rejects exactly the state that cannot return. -/
theorem check : ¬ Vital stuck := by
  obtain ⟨a,V,h,n⟩ := match_stuck
  exact fun e => n (h.vital_iff.mp ⟨e,fun t => by cases t⟩)

end Literal

/-- No relation between states and pending copies satisfies the three
clauses at this entry, for any box. -/
theorem no_level (b : Batch) {R : Ctl → Finset b.L.Hit → Prop} (E : Level b R)
    (r : Finset b.L.Hit) : ¬ R Literal.start r :=
  fun h => Literal.stuck_fails (E.closed h Literal.run)

end PWS.LKStar.Units.Structural.Stepwise
