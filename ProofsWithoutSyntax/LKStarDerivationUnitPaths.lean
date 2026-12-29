import ProofsWithoutSyntax.LKStarDerivationUnitTreks
import ProofsWithoutSyntax.LKStarDerivationUnitLaws
import ProofsWithoutSyntax.LKStarUnitEStepwiseLimits

/-! # All paths of single steps, with units

The normalization theorem gives one strategy for every schedule. Here are
the statements about all paths. Completed phases always terminate, and a
run of phases that cannot be continued has reached a cut-free derivation.
A finite path of the graph calculus that cannot be continued ends at an
evaluated derivation. Its result is a value of the given derivation, and
the cuts that it opened form a schedule. No check is assumed.

Single steps need not terminate. As soon as a cut on a compound formula
has a vertex at each of its two ports, the graph calculus has an infinite
path. Every state on this path passes the local check. -/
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
open PWS.LKStar.Units.Structural.Stepwise (Beat Label Sign Lively Follow Hush Trek plain Nest
  entered)

variable {A : Formula} {K L M : Seq} {p q r : Code} {F : Figure ℕ} {h h' : Half} {π : Place}
  {l : Sign Place} {g g' : Sketch} {u : List (Sign Place)} {σ : List Place}
  {wl : Bool}

/-! ## Finite paths of the graph calculus -/

/-- At every cut between two graphs the calculus can start. -/
lemma Seat.some_start (s : Seat) : ∃ l x, s.Stroke l none (some x) := by
  by_cases n : Nonliteral s.A
  · obtain ⟨x,m,v,o⟩ := present_head s.l.target.inc s.left.enum s.l.ok
    obtain ⟨y,k,w,o'⟩ := present_head s.r.target.inc s.right.enum s.r.ok
    exact ⟨_,_,.compound (.compound n s.frame s.left.enum s.right.enum v
      (Elementary.indexed_of_sound o) w (Elementary.indexed_of_sound o'))⟩
  · obtain ⟨Z,k⟩ := reduce_total s.frame s.l.target s.r.target s.out.inc s.l.ok s.r.ok
    obtain ⟨b,_,o,_⟩ := (Elementary.raw_iff s.frame).mpr k
    cases o with
    | literal i =>
      obtain ⟨_,i⟩ := Stepwise.sided_iff.mp i
      exact ⟨_,_,.literal i⟩
    | compound m => exact (n m).elim

/-- The states in the middle of a cut come from an opened box. -/
def Sketch.arises : Sketch → Prop
  | .rest _ => True
  | .busy _ s x => ∀ b, x = some b → (∃ U : Annals s.Ω, b = .graph U) ∨
      ∃ c, Open s.i s.j s.A s.l s.r s.Ω c ∧ Relation.ReflTransGen Inside c b

lemma Draw.arises (d : Draw wl l g g') (h : g.arises) : g'.arises := by
  cases d with
  | enter => exact fun _ e => by cases e
  | leave => trivial
  | work C s d =>
    rintro b rfl
    cases d with
    | literal i => exact .inr ⟨_,.literal (Stepwise.sided_iff.mpr ⟨_,i⟩),.refl⟩
    | compound i => exact .inr ⟨_,i,.refl⟩
    | copy m =>
      rcases h _ rfl with ⟨_,e⟩|⟨c,o,w⟩
      · cases e
      · exact .inr ⟨c,o,w.tail (.copy m)⟩
    | beat e =>
      rcases h _ rfl with ⟨_,e⟩|⟨c,o,w⟩
      · cases e
      · exact .inr ⟨c,o,w.tail (.tick e.tick)⟩
  | read | merge => rintro b ⟨⟩; exact .inl ⟨_,rfl⟩

lemma arises_of_trek (t : Trek (Draw wl) u g g') (h : g.arises) : g'.arises := by
  induction t with
  | nil => exact h
  | cons d _ i => exact i (d.arises h)

/-- **In the middle of a cut the graph calculus can always go on.** -/
theorem busy_progress {C : Rim Half} {s : Seat} {x : Option Box}
    (h : (Sketch.busy C s x).arises) : ∃ l g', Draw wl l (.busy C s x) g' := by
  cases x with
  | none =>
    obtain ⟨_,_,d⟩ := s.some_start
    exact ⟨_,_,.work C s d⟩
  | some b =>
    rcases h b rfl with ⟨U,rfl⟩|⟨c,o,w⟩
    · by_cases k : wl = true → Plain U
      · exact ⟨_,_,.leave C s k (.refl _)⟩
      · push Not at k
        obtain ⟨Z,d⟩ := Units.Image.drop_exists k.2
        exact ⟨_,_,.merge C s k.1 d⟩
    rcases Elementary.inside_progress o w with d|⟨_,k⟩
    · obtain ⟨U,z⟩ := o.readout s.target.inc w d
      exact ⟨_,_,.read C s z⟩
    · cases k with
      | copy m => exact ⟨_,_,.work C s (.copy m)⟩
      | tick k =>
        obtain ⟨_,k⟩ := Stepwise.beat_iff.mp k
        exact ⟨_,_,.work C s (.beat k)⟩

/-- A state on a path from p that is not in the middle of a cut has a
further move, or it is evaluated. -/
theorem rest_progress (t : LK p K) (h : Half.Run wl (.start p) σ h') :
    (∃ l g', Draw wl l (.rest h') g') ∨ ∃ F, h'.Reads K F := by
  obtain ⟨q,r,f⟩ := boundaries.1 h' h
  have tq := r.typed t
  by_cases z : q.cuts = 0
  · have w := tq.free_iff.mpr z
    obtain ⟨F,s⟩ := shown_total w
    exact .inr ⟨F,f.reads w s⟩
  · obtain ⟨π,k⟩ := some_ready z
    obtain ⟨_,a⟩ := k.act (w:=wl) tq
    obtain ⟨C,A,L,M,a,b,r,_,rfl,_,c⟩ := a.rim
    obtain ⟨g,d,_⟩ := (Meet.rest tq f.suits).forward
      ⟨⟨_,.enter C c.left c.right⟩,fun _ => trivial⟩
    cases d with
    | move q d =>
      rcases q.cases_head with e|⟨_,e,_⟩
      · subst e; exact .inl ⟨_,_,d.1⟩
      · exact .inl ⟨_,_,e.1⟩

/-- **Every finite path that cannot be continued reaches a value.** The
path starts at the given derivation and uses arbitrary moves of the graph
calculus. The cuts that it opened form a legal schedule. -/
theorem finite_maximal (t : LK p K) (w : Trek (Draw wl) u (.rest (Half.start p)) g)
    (k : ∀ l g', ¬ Draw wl l g g') :
    ∃ h F, g = .rest h ∧ h.Reads K F ∧ Legal (places p) (entered u) ∧ Value wl p K F := by
  cases g with
  | busy C s x =>
    obtain ⟨l,g',d⟩ := busy_progress (arises_of_trek w trivial)
    exact (k l g' d).elim
  | rest h =>
    have run := run_of_trek w
    rcases rest_progress t run with ⟨l,g',d⟩|⟨F,r⟩
    · exact (k l g' d).elim
    · obtain ⟨a,b⟩ := (follows_value t).mp ⟨h,run,r⟩
      exact ⟨h,F,rfl,r,a,b⟩

/-- An evaluated derivation has no move, so these are all the ends. -/
theorem evaluated_stops (r : h.Reads K F) (l : Sign Place) (g' : Sketch) :
    ¬ Draw wl l (.rest h) g' := by
  intro d
  generalize e : Sketch.rest h = g at d
  cases d with
  | enter C s a b => cases e; exact Rim.no_reads C r
  | work | read | merge | leave => cases e

/-! ## An infinite path -/

/-- There is an infinite path from this state. -/
def Endless {α : Type*} (R : α → α → Prop) (a : α) : Prop :=
  ∃ g : ℕ → α, g 0 = a ∧ ∀ i, R (g i) (g (i+1))

lemma Endless.cons {α : Type*} {R : α → α → Prop} {a b : α} (e : R a b) (h : Endless R b) :
    Endless R a := by
  obtain ⟨g,rfl,k⟩ := h
  exact ⟨fun | 0 => a | i+1 => g i,rfl,fun | 0 => e | i+1 => k i⟩

/-- A move of the graph calculus that passes the check. -/
def Goes (wl : Bool) (g g' : Sketch) : Prop := ∃ l, Allow wl l g g'

lemma rank_succ (A : Formula) : ∃ k, rank A = k+1 := ⟨_,(Nat.succ_pred_eq_of_pos (rank_pos A)).symm⟩

lemma positive_side (A : Formula) : Positive A ∨ Positive A.dual := by
  cases A <;> simp [Positive,Formula.dual]

lemma shown_live {x : Slot} {l : Rows} {a : Code} (h : Rep a (x::l)) (s : Shown a F)
    (v : ∃ v, (F.spot v).1 = 0) : x.val ≠ none := by
  refine live_head h fun G k => ?_
  obtain ⟨e,_,_,m⟩ := s.unique k
  obtain ⟨v,z⟩ := v
  exact ⟨e v,by rw [m,z]⟩

/-- A packet with a live mark can be exchanged with the identity forever. -/
lemma packet_endless (C : Rim Half) (s : Seat) (f : Panel → Panel)
    (up : ∀ {k a b}, Beat k a b → Beat k (f a) (f b)) (keep : ∀ a, Lively (f a) ↔ Lively a)
    (n : ℕ) (x y : Slot) (l m : Rows) (h : x.val ≠ none) :
    Endless (Goes wl)
      (.busy C s (some (.chart s.xs s.ys (f (.send n x.ty y m ((x,true)::quiet l)))))) := by
  obtain ⟨g,z,b,_,w⟩ := Stepwise.endless n x.ty y m ((x,true)::quiet l)
  refine ⟨fun i => .busy C s (some (.chart s.xs s.ys (f (g i)))),by dsimp only; rw [z],
    fun i => ?_⟩
  refine ⟨_,.work C s (.beat (up (b i))),?_⟩
  refine (keep _).mpr ((w _).mpr ?_)
  rw [input_cons]
  cases x with
  | gap => exact (h rfl).elim
  | hit => exact List.cons_ne_nil _ _

/-- **Single steps need not terminate.** Let a derivation have a cut on a
compound formula between two cut-free premises, with a vertex at each of
the two ports. Then its graph calculus has an infinite path, and every
state on this path passes the local check. -/
theorem endless {C : Rim Code} {a b : Code} {G : Figure ℕ} (n : Nonliteral A)
    (ha : Free a (A::L)) (hb : Free b (A.dual::M)) (sa : Shown a F) (v : ∃ v, (F.spot v).1 = 0)
    (sb : Shown b G) (w : ∃ v, (G.spot v).1 = 0) :
    Endless (Goes wl) (.rest (Half.start (C.fill (.cut A a b)))) := by
  obtain ⟨C',h₁,h₂,e,_,c,d⟩ := C.find_half (Half.suits_start (C.fill (.cut A a b)))
  obtain ⟨s,rfl,rfl,rfl,o⟩ := some_seat ha hb
  rw [e]
  refine .cons ⟨_,.enter C' s (c.reads ha ((shown_iff s.left ha).mpr o.first))
    (d.reads hb ((shown_iff s.right hb).mpr o.second)),trivial⟩ ?_
  obtain ⟨P,t⟩ := o.edge.chart n
  obtain ⟨x,y,l,m,rfl,z,_⟩ := o.edge.rows t
  refine .cons ⟨_,.work C' s (.compound t),trivial⟩ ?_
  cases z with
  | cut ra rb hx hy _ _ _ _ _ =>
    have lx := shown_live ra sa v
    have ly := shown_live rb sb w
    have hx : x.ty = s.A := hx
    have hy : y.ty = s.A.dual := hy
    obtain ⟨k,hk⟩ : ∃ k, rank x.ty = k+1 := rank_succ _
    rw [hk]
    have pos : Positive x.ty ∨ Positive y.ty := by rw [hy,hx]; exact positive_side s.A
    rcases pos with pos|pos
    · refine .cons ⟨_,.work C' s (.beat (.root (.left lx ly pos))),?_⟩
        (packet_endless C' s id id (fun _ => .rfl) k x y l m lx)
      change live (input _) ≠ []
      rw [input_cons]
      cases x with
      | gap => exact (lx rfl).elim
      | hit => exact List.cons_ne_nil _ _
    · refine .cons ⟨_,.work C' s (.beat (.root (.right lx ly pos))),?_⟩
        (packet_endless C' s (.one .swap) .one (fun _ => .rfl) k y x m l ly)
      change live (input _) ≠ []
      rw [input_cons]
      cases y with
      | gap => exact (ly rfl).elim
      | hit => exact List.cons_ne_nil _ _

/-- For example, a cut on `¬0 ∨ 0` between its two shortest proofs. -/
theorem diverges : ∃ (p : Code) (K : Seq), LK p K ∧ Endless (Goes wl) (.rest (Half.start p)) := by
  have ha : Free (.par (.ax 0)) [disj (lit 0 false) (lit 0 true)] := .par (.ax 0)
  have hx : Free (.ex .swap (.ax 0)) [lit 0 true,lit 0 false] := .ex .swap (.ax 0)
  have hb : Free (.tensor 1 (.ex .swap (.ax 0)) (.ax 0))
      (conj (lit 0 true) (lit 0 false)::([lit 0 false] ++ [lit 0 true])) := .tensor hx (.ax 0)
  have sx := shown_ax 0
  have sy := sx.ex (.ax 0) .swap
  have one : ∃ v, (Figure.link.spot v).1 = 0 := ⟨false,rfl⟩
  have two : ∃ v, ((Figure.link.move (moved .swap 2)).spot v).1 = 0 := ⟨true,rfl⟩
  have full := sy.whole sx hx (.ax 0) two one
  have fin : Finite ((Figure.link.move (moved .swap 2)).fuse 1 .link).V :=
    inferInstanceAs (Finite (Bool ⊕ Bool))
  obtain ⟨e,_,_,k⟩ := (Figure.core_iff.mpr full).symm
  exact ⟨_,_,.cut _ trivial ha.admitCuts hb.admitCuts,endless (C:=.here) (fun _ _ e => by cases e)
    ha hb (sx.par (.ax 0)) ⟨false,rfl⟩ (sy.tensor sx hx (.ax 0))
    ⟨e (.inl true),congrArg Prod.fst (k _)⟩⟩

end PWS.LKStar.Units.Structural.Derivation
