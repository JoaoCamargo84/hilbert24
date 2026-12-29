import ProofsWithoutSyntax.LKStarDerivationUnitRotate
import ProofsWithoutSyntax.LKStarUnitEStepwiseTour

/-! # One cut between its checkpoints, with units

Both premises of a cut have been evaluated to graphs. A `Seat` gives
addresses to their occurrences. The graph calculus of G8d then works at
this cut alone, and the sequent side runs the machine of G8f on the two
cut-free premises. `Faces` relates the two present states. Nothing here
mentions the derivation around the cut. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Drop Drops Plain Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.CutTree (Node)
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Readout Open Nonliteral Inside Local)
open PWS.LKStar.Units.Structural.Stepwise (Ctl Fine Go Fair Beat Match Cast Label Sign Vital Lively
  Follow Hush Trek seen plain Sided firstMove Quiet Answer look Shows shows_iff)

variable {A : Formula} {L M : Seq} {a b p q r : Code} {c c' : Ctl} {k : Label} {l : Sign Place}

/-- A cut between two present graphs. The lists fix the order of the
occurrences that remain. -/
structure Seat where
  l : Node
  r : Node
  Ω : ASeq
  i : Addr
  j : Addr
  A : Formula
  xs : List Addr
  ys : List Addr
  L : Seq
  M : Seq
  frame : Frame l.Γ r.Γ Ω i j A
  left : Boundary l.Γ (i::xs) (A::L)
  right : Boundary r.Γ (j::ys) (A.dual::M)
  out : Boundary Ω (xs ++ ys) (L ++ M)

namespace Seat

variable {s : Seat} {x y : Option Box}

lemma target (s : Seat) : Target s.Ω := ⟨s.out.inc,finite_of_enum s.out.enum⟩

/-- The cut with two codes at its premises, as a cut of G8f. -/
def core (s : Seat) (ha : Free a (s.A::s.L)) (hb : Free b (s.A.dual::s.M)) :
    Stepwise.Core Unit :=
  ⟨(),_,_,_,s.i,s.j,s.A,s.frame,s.out.inc,s.xs,s.ys,s.L,s.M,s.left.print ha,s.right.print hb,
    s.left,s.right,s.out⟩

/-- The two codes print the two graphs. -/
structure Prints (s : Seat) (a b : Code) : Prop where
  ha : Free a (s.A::s.L)
  hb : Free b (s.A.dual::s.M)
  first : (s.left.print ha).cp.toData.Iso s.l.X.toData
  second : (s.right.print hb).cp.toData.Iso s.r.X.toData

lemma Prints.edge (h : Prints s a b) :
    Stepwise.Edge s.l s.r s.Ω (s.core h.ha h.hb) a b :=
  ⟨s.frame,⟨_,rfl,h.first⟩,⟨_,rfl,h.second⟩,h.ha,h.hb,.refl _,.refl _⟩

lemma Prints.changeL (h : Prints s a b) (e : Convert (s.A::s.L) a p) : Prints s p b :=
  ⟨e.dst,h.hb,iso_trans (iso_symm (related_iff.mp (e.path s.left))) h.first,h.second⟩

lemma Prints.changeR (h : Prints s a b) (e : Convert (s.A.dual::s.M) b q) : Prints s a q :=
  ⟨h.ha,e.dst,h.first,iso_trans (iso_symm (related_iff.mp (e.path s.right))) h.second⟩

/-! ## The two systems at the cut -/

/-- Moves of the graph calculus. Before the box is open there is none. -/
inductive Stroke (s : Seat) : Sign Place → Option Box → Option Box → Prop
  | literal {o : Bool} {b : Batch} : Sided s.i s.j o s.A s.l s.r s.Ω b →
      Stroke s (.work (firstMove b o)) none (some (.copies b Finset.univ))
  | compound {a : Panel} : Open s.i s.j s.A s.l s.r s.Ω (.chart s.xs s.ys a) →
      Stroke s .tau none (some (.chart s.xs s.ys a))
  | copy {b : Batch} {r : Finset b.L.Hit} {i : b.L.Hit} : i ∈ r →
      Stroke s (.work .plug) (some (.copies b r)) (some (.copies b (r.erase i)))
  | beat {xs ys : List Addr} {a c : Panel} {k : Label} : Beat k a c →
      Stroke s (plain k) (some (.chart xs ys a)) (some (.chart xs ys c))

/-- The local check of G8f. Every packet of a compound box has a hit. -/
def alive : Option Box → Prop
  | some (.chart _ _ a) => Lively a
  | _ => True

/-- Moves of the graph that pass the check. -/
def Touch (s : Seat) (l : Sign Place) (x y : Option Box) : Prop := Stroke s l x y ∧ alive y

/-- Moves of the sequent side that pass the check for literal cuts. -/
def Play (A : Formula) (l : Sign Place) (c c' : Ctl) : Prop :=
  ∃ k, l = seen A k ∧ Go k c c' ∧ (¬ Nonliteral A → Vital c')

/-! ## The relation -/

inductive Faces (s : Seat) : Ctl → Option Box → Prop
  | aim {a b : Code} : Prints s a b → Faces s (.cut s.A s.L s.M a b) none
  | chart {c : Ctl} {a : Panel} {U W : Mask} : Nonliteral s.A → Match c a U W →
      source U = s.L → source W = s.M → Faces s c (some (.chart s.xs s.ys a))
  | copies {c : Ctl} {o : Bool} {b : Batch} {r : Finset b.L.Hit} :
      Sided s.i s.j o s.A s.l s.r s.Ω b → Cast b o s.xs s.ys c r →
      Faces s c (some (.copies b r))

lemma Faces.alive (h : Faces s c x) : alive x := by
  cases h with
  | chart _ h => exact h.lively
  | _ => trivial

lemma Faces.vital (h : Faces s c x) (n : ¬ Nonliteral s.A) : Vital c := by
  cases h with
  | aim => trivial
  | chart o => exact (n o).elim
  | copies _ h => exact h.vital

lemma beats {n : ℕ} {a d : Panel} {U W : Mask} {xs ys : List Addr} (h : Quiet Beat n a d)
    (g : Match c a U W) :
    Hush (Touch s) (some (.chart xs ys a)) (some (.chart xs ys d)) := by
  induction h with
  | nil => exact .refl
  | cons e _ i =>
    have g := Stepwise.quiet_keeps e rfl g
    exact (i g).head (show Touch _ _ _ _ from ⟨.beat e,g.lively⟩)

/-- One move of the sequent side. The hypothesis is the check for a
literal cut. -/
theorem Faces.forward (h : Faces s c x) (g : Go k c c') (ok : ¬ Nonliteral s.A → Vital c') :
    ∃ y, Follow (Touch s) (seen s.A k) x y ∧ Faces s c' y := by
  cases h with
  | @aim a b h =>
    by_cases w : k = .silent
    · subst w
      rw [Stepwise.seen_silent]
      cases g with
      | exposeL e => exact ⟨_,.idle _,.aim (h.changeL e)⟩
      | exposeR e => exact ⟨_,.idle _,.aim (h.changeR e)⟩
    by_cases n : Nonliteral s.A
    · obtain ⟨R,t⟩ := h.edge.chart n
      obtain ⟨_,_,p,q,_,z,hp,hq⟩ := h.edge.rows t
      obtain ⟨_,b',t',z'⟩ := Stepwise.forward g z
      rw [Stepwise.seen_plain n]
      cases t' with
      | idle => exact (w rfl).elim
      | move q' e =>
        exact ⟨_,.move (.head (show Touch _ _ _ _ from ⟨.compound t,z.lively⟩) (beats q' z))
          ⟨.beat e,z'.lively⟩,.chart n z' hp hq⟩
    · have ed := h.edge
      obtain ⟨d,β,si,fi,ca⟩ := Stepwise.open_literal ed.frame ed.first ed.second s.left s.right
        n ed.left ed.right g w
      have si : Sided s.i s.j d s.A s.l s.r s.Ω β := si
      rw [Stepwise.seen_loud n (fi ▸ Stepwise.firstMove_loud β d),← fi]
      exact ⟨_,.move .refl ⟨.literal si,trivial⟩,.copies si ca⟩
  | chart n z hp hq =>
    obtain ⟨_,b,t,z'⟩ := Stepwise.forward g z
    rw [Stepwise.seen_plain n]
    cases t with
    | idle => exact ⟨_,.idle _,.chart n z' hp hq⟩
    | move q e => exact ⟨_,.move (beats q z) ⟨.beat e,z'.lively⟩,.chart n z' hp hq⟩
  | copies si ca =>
    have n := si.literal
    rcases ca.forward g (ok n) with ⟨p,ca'⟩|⟨p,i,m,ca'⟩
    · rw [ca.unseen g n p]
      exact ⟨_,.idle _,.copies si ca'⟩
    · rw [Stepwise.seen_loud n (.inr (.inl p)),p]
      exact ⟨_,.move .refl ⟨.copy m,trivial⟩,.copies si ca'⟩

/-! ## The other direction -/

lemma play_quiet (n : Nonliteral A) {m : ℕ} (h : Quiet Go m c c') : Hush (Play A) c c' := by
  induction h with
  | nil => exact .refl
  | cons e _ i =>
    exact i.head (show Play _ _ _ _ from
      ⟨_,(Stepwise.seen_silent A).symm,e,fun o => (o n).elim⟩)

lemma play_answer (n : Nonliteral A) {m : ℕ} (h : Answer Go k m c c') :
    Follow (Play A) (plain k) c c' := by
  cases h with
  | idle => exact .idle _
  | move q e =>
    exact .move (play_quiet n q) ⟨_,(Stepwise.seen_plain n _).symm,e,fun o => (o n).elim⟩

lemma play_run {w : List Label} (h : Stepwise.Run Fair w c c')
    (q : ∀ k ∈ w, (seen A k : Sign Place) = .tau) : Hush (Play A) c c' := by
  induction h with
  | nil => exact .refl
  | cons e _ i =>
    exact (i fun k m => q k (List.mem_cons_of_mem _ m)).head (show Play _ _ _ _ from
      ⟨_,(q _ (List.mem_cons_self ..)).symm,e.1,fun _ => e.2⟩)

/-- One move of the graph. The check is the one for compound boxes. -/
theorem Faces.reflect (h : Faces s c x) (g : Touch s l x y) :
    ∃ c', Follow (Play s.A) l c c' ∧ Faces s c' y := by
  obtain ⟨g,ok⟩ := g
  cases g with
  | literal si =>
    cases h with
    | aim h =>
      have ed := h.edge
      obtain ⟨w,c,c',ru,q,_,fi,ca⟩ := Stepwise.answer_literal ed.first ed.second s.left s.right
        ed.left ed.right si
      exact ⟨_,.move (play_run ru fun k m => by rw [q k m]; exact Stepwise.seen_silent _)
        ⟨_,(Stepwise.seen_loud si.literal (Stepwise.firstMove_loud _ _)).symm,fi.1,fun _ => fi.2⟩,
        .copies si ca⟩
  | compound t =>
    cases h with
    | aim h =>
      have n : Nonliteral s.A := by cases t; assumption
      obtain ⟨_,_,p,q,_,z,hp,hq⟩ := h.edge.rows t
      exact ⟨_,.idle _,.chart n z hp hq⟩
  | copy me =>
    cases h with
    | copies si ca =>
      have n := si.literal
      obtain ⟨w,a,a',ru,p,_,fi,ca'⟩ := ca.reach me
      obtain ⟨q,_⟩ := ca.unheard (E:=Place) ru n p
      exact ⟨_,.move (play_run ru q)
        ⟨_,(Stepwise.seen_loud n (.inr (.inl rfl))).symm,fi.1,fun _ => fi.2⟩,.copies si ca'⟩
  | beat e =>
    cases h with
    | chart n z hp hq =>
      obtain ⟨_,_,_,t,z'⟩ := Stepwise.reflect e z ok
      exact ⟨_,play_answer n t,.chart n z' hp hq⟩

lemma Play.fine (h : Play A l c c') (f : Fine c L M) : Fine c' L M := by
  obtain ⟨_,_,g,_⟩ := h
  exact g.fine f

lemma hush_fine (h : Hush (Play A) c c') (f : Fine c L M) : Fine c' L M := by
  induction h with
  | refl => exact f
  | tail _ g i => exact Play.fine g i

/-! ## Return -/

/-- The sequent side has returned. The graph returns by silent moves with
a graph that the finished code prints. -/
theorem Faces.exit (h : Faces s (.done p) x) (w : Free p (s.L ++ s.M)) :
    ∃ y, Hush (Touch s) x (some y) ∧ Faces s (.done p) (some y) ∧
      ∃ U : Annals s.Ω, Readout y U ∧ Shows (s.out.print w) U := by
  cases h with
  | chart n z hp hq =>
    obtain ⟨_,p,q,_,qu,rp,u,v⟩ := Stepwise.exit_left z
    exact ⟨_,beats qu z,.chart n (Stepwise.quiet_match qu z) hp hq,
      Stepwise.chart_shows rp s.out w (by rw [ctx_app,u.types,v.types,hp,hq]) rfl⟩
  | copies si ca =>
    exact ⟨_,.refl,.copies si ca,Stepwise.cast_shows ca si.out s.out w rfl⟩

/-- The graph can be read. The sequent side returns by silent moves with
a code that prints the graph read. -/
theorem Faces.back {o : Box} {U : Annals s.Ω} (h : Faces s c (some o)) (g : Readout o U)
    (f : Fine c s.L s.M) : ∃ (p : Code) (w : Free p (s.L ++ s.M)), Hush (Play s.A) c (.done p) ∧
      Faces s (.done p) (some o) ∧ Shows (s.out.print w) U := by
  cases h with
  | chart n z hp hq =>
    obtain ⟨p,q,rfl⟩ := Stepwise.readout_value g
    obtain ⟨r,rfl,rp,u,v⟩ := z.val
    cases f with
    | done w =>
      exact ⟨_,w,.refl,.chart n z hp hq,Stepwise.chart_seen g rfl s.out w
        (by rw [ctx_app,u.types,v.types,hp,hq]) rp⟩
  | copies si ca =>
    have n := si.literal
    obtain rfl := Stepwise.readout_empty g
    obtain ⟨w,p,np,ru,ca'⟩ := ca.settle
    obtain ⟨q,_⟩ := ca.unheard (E:=Place) ru n np
    have ru := play_run ru q
    have w' : Free p (s.L ++ s.M) := by cases hush_fine ru f; assumption
    exact ⟨_,w',ru,.copies si ca',Stepwise.cast_seen ca' g rfl s.out w'⟩

end Seat

end PWS.LKStar.Units.Structural.Derivation
