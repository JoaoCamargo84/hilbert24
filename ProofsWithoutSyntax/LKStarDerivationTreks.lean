import ProofsWithoutSyntax.LKStarDerivationSteps

/-! # Runs of single steps

The one-move theorems are applied along runs that may stop anywhere. A
run from checkpoint to checkpoint is a schedule on both sides, and the
two local checks never remove a completed run. So the graph evaluation
along a schedule follows from the single steps.

Further rules can be put around a related pair at any time, also in the
middle of a cut. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Derivation

open PWS.LKStar.Formula
open Image hiding hit blanks ends
open Compound Cell
open Gentzen
open Perm (Addr ASeq)
open CutTree (Node)
open Elementary (Panel Batch Box Readout Open Nonliteral Inside Local)
open Stepwise (Ctl Fine Go Fair Beat Match Cast Label Sign Vital Lively Follow Hush Trek
  seen plain Nest audible entered)
open Seat (Faces Touch Play)

variable {A : Formula} {K L M N : Seq} {a b p q r : Code} {c c' : Ctl} {k : Label}
  {l : Sign Place} {F G H : Figure ℕ} {h h' h₁ h₂ : Half} {π : Place} {f : Bool}
  {x y : Stage} {g g' : Sketch} {u v : List (Sign Place)} {σ : List Place}

/-! ## Both directions along runs -/

theorem Meet.forward_trek (m : Meet K x g) (h : Trek Admit u x y) :
    ∃ v g', Trek Allow v g g' ∧ audible v = audible u ∧ Meet K y g' := by
  induction h generalizing g with
  | nil => exact ⟨[],g,.nil _,rfl,m⟩
  | cons e _ i =>
    obtain ⟨_,t,m⟩ := m.forward e
    obtain ⟨v,p,q⟩ := t.trek
    obtain ⟨v',_,p',q',m⟩ := i m
    exact ⟨v ++ v',_,p.trans p',by rw [Stepwise.audible_app,q,q',← Stepwise.audible_cons],m⟩

theorem Meet.reflect_trek (m : Meet K x g) (h : Trek Allow u g g') :
    ∃ v y, Trek Admit v x y ∧ audible v = audible u ∧ Meet K y g' := by
  induction h generalizing x with
  | nil => exact ⟨[],x,.nil _,rfl,m⟩
  | cons e _ i =>
    obtain ⟨_,t,m⟩ := m.reflect e
    obtain ⟨v,p,q⟩ := t.trek
    obtain ⟨v',_,p',q',m⟩ := i m
    exact ⟨v ++ v',_,p.trans p',by rw [Stepwise.audible_app,q,q',← Stepwise.audible_cons],m⟩

lemma Meet.rest_left (m : Meet K (.rest p) g) : ∃ h, g = .rest h ∧ LK p K ∧ h.Suits p := by
  cases m with | rest t s => exact ⟨_,rfl,t,s⟩

lemma Meet.rest_right (m : Meet K x (.rest h)) : ∃ p, x = .rest p ∧ LK p K ∧ h.Suits p := by
  cases m with | rest t s => exact ⟨_,rfl,t,s⟩

/-- **Return.** In the middle of a cut the derivation can reach its next
checkpoint exactly if the graph can. -/
theorem Meet.returns (m : Meet K x g) :
    (∃ u p, Trek Admit u x (.rest p)) ↔ ∃ v h, Trek Allow v g (.rest h) := by
  constructor
  · rintro ⟨u,p,t⟩
    obtain ⟨v,_,t,_,m⟩ := m.forward_trek t
    obtain ⟨h,rfl,_⟩ := m.rest_left
    exact ⟨v,h,t⟩
  · rintro ⟨v,h,t⟩
    obtain ⟨u,_,t,_,m⟩ := m.reflect_trek t
    obtain ⟨p,rfl,_⟩ := m.rest_right
    exact ⟨u,p,t⟩

/-! ## Completed phases of the derivation -/

lemma play_trek (C : Rim Code) (A : Formula) (L M : Seq) {w : List Label}
    (h : Stepwise.Run Fair w c c') :
    Trek Admit (w.map (seen A)) (.busy C A L M c) (.busy C A L M c') := by
  induction h with
  | nil => exact .nil _
  | cons e _ i => exact .cons ⟨⟨_,.work C A L M e.1⟩,fun _ => e.2⟩ i

lemma entered_play (A : Formula) (w : List Label) :
    entered (w.map (seen A) : List (Sign Place)) = [] := by
  induction w with
  | nil => rfl
  | cons k w i => rw [List.map_cons,Stepwise.entered_seen,i]

/-- Every completed phase is a run of single steps at the same cut. -/
theorem trek_of_act (t : Act π p q) :
    ∃ u, Trek Admit u (.rest p) (.rest q) ∧ entered u = [π] := by
  obtain ⟨C,A,L,M,a,b,r,rfl,rfl,rfl,c⟩ := t.rim
  obtain ⟨w,s,t,e⟩ := (cutoff_iff_run c.left c.right).mp c
  refine ⟨_,.cons ⟨⟨_,.enter C c.left c.right⟩,fun _ => trivial⟩ ((play_trek C A L M t).trans
    (.cons ⟨⟨_,.leave C A e.src⟩,trivial⟩ (.cons ⟨⟨_,.eqn C e⟩,trivial⟩ (.nil _)))),?_⟩
  simp [entered_play]

theorem trek_of_program (t : Program p σ q) :
    ∃ u, Trek Admit u (.rest p) (.rest q) ∧ entered u = σ := by
  induction t with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons a _ i =>
    obtain ⟨u,t,e⟩ := trek_of_act a
    obtain ⟨v,t',e'⟩ := i
    exact ⟨_,t.trans t',by rw [Stepwise.entered_app,e,e']; rfl⟩

/-! ## Completed runs of the graph -/

/-- The box o can be reached from the present state of the cut. -/
def Seat.Leads (s : Seat) : Option Box → Box → Prop
  | none,o => ∃ b, Open s.i s.j s.A s.l s.r s.Ω b ∧ Relation.ReflTransGen Inside b o
  | some b,o => Relation.ReflTransGen Inside b o

lemma Seat.Leads.back {s : Seat} {z w : Option Box} {o : Box} (h : s.Leads w o)
    (t : s.Stroke l z w) : s.Leads z o := by
  cases t with
  | literal i => exact ⟨_,.literal (Stepwise.sided_iff.mpr ⟨_,i⟩),h⟩
  | compound i => exact ⟨_,i,h⟩
  | copy m => exact .head (.copy m) h
  | beat e => exact .head (.tick e.tick) h

lemma Seat.Leads.alive {s : Seat} {z : Option Box} {o : Box} {n : Node} (h : s.Leads z o)
    (r : Readout o n) : Seat.alive z := by
  cases z with
  | none => trivial
  | some b =>
    cases b with
    | copies => trivial
    | chart xs ys a =>
      obtain ⟨_,rfl,t⟩ := Elementary.from_chart (show Relation.ReflTransGen Inside _ _ from h)
      cases r with
      | compound => exact Stepwise.Returns.lively ⟨_,_,t⟩

/-- What a run that ends at a checkpoint does from a given state. -/
def Traces (g : Sketch) (σ : List Place) (h' : Half) : Prop :=
  match g with
  | .rest h => Half.Run h σ h'
  | .busy C s z => ∃ (o : Box) (Z : Annals s.Ω) (u : Target s.Ω) (v : JoinOK Z) (H : Figure ℕ),
      s.Leads z o ∧ Readout o ⟨s.Ω,Z,u,v⟩ ∧ H.Iso (.read (s.xs ++ s.ys) Z) ∧
      Half.Run (C.load (.done (s.L ++ s.M) H)) σ h'

lemma Rim.act_half (C : Rim Half) (a : Half.Act π h h') :
    Half.Act (C.place ++ π) (C.load h) (C.load h') := by
  induction C with
  | here => exact a
  | ex s _ i => exact i.ex s
  | wk A _ i => exact i.wk A
  | par _ i => exact i.par
  | ctr _ i => exact i.ctr
  | tensorL _ _ _ i => exact i.tensorL
  | tensorR _ _ _ i => exact i.tensorR
  | mixL _ _ _ i => exact i.mixL
  | mixR _ _ _ i => exact i.mixR
  | cutL _ _ _ i => exact i.cutL
  | cutR _ _ _ i => exact i.cutR

lemma traces_of_trek (t : Trek Draw u g g') (e : g' = .rest h') : Traces g (entered u) h' := by
  induction t with
  | nil => subst e; exact .nil
  | cons t _ i =>
    have i := i e
    cases t with
    | enter C s r₁ r₂ =>
      obtain ⟨o,Z,u,v,H,⟨b,j,w⟩,z,k,i⟩ := i
      obtain ⟨f,t⟩ := Local.reflect (o:=⟨s.Ω,Z,u,v⟩) ⟨b,o,j,w,z⟩
      have a := C.act_half (.here r₁ r₂ ⟨_,_,_,_,_,_,_,f,_,_,_,s.left,s.right,s.out,.refl _,.refl _,t,k⟩)
      rw [List.append_nil] at a
      exact .cons a i
    | work C s t =>
      obtain ⟨o,Z,u,v,H,j,z,k,run⟩ := i
      refine ⟨o,Z,u,v,H,j.back t,z,k,?_⟩
      cases t <;> simpa using run
    | leave C s z k => exact ⟨_,_,_,_,_,.refl,z,k,i⟩

/-- **A run of the graph between checkpoints is an evaluation along the
cuts that it opens.** No check is assumed. -/
theorem run_of_trek (t : Trek Draw u (.rest h) (.rest h')) : Half.Run h (entered u) h' :=
  traces_of_trek t rfl

/-! ## The checks lose nothing -/

/-- Every state on a completed run of the graph passes its check. -/
theorem allow_of_return (t : Trek Draw u g (.rest h')) : Trek Allow u g (.rest h') := by
  generalize e : Sketch.rest h' = g' at t
  induction t with
  | nil => exact .nil _
  | @cons _ _ _ d _ t w i =>
    refine .cons ⟨t,?_⟩ (i e)
    have j := traces_of_trek w e.symm
    cases d with
    | rest => trivial
    | busy C s z =>
      obtain ⟨_,_,_,_,_,j,z,_⟩ := j
      exact j.alive z

/-- What a run of all moves that ends at a checkpoint consists of. -/
def Completes (x : Stage) (u : List (Sign Place)) (q : Code) : Prop :=
  match x with
  | .rest p => Trek Admit u (.rest p) (.rest q)
  | .busy C A L M c => ∃ (w : List Label) (r : Code) (u' : List (Sign Place)),
      u = w.map (seen A) ++ .leave C.place::u' ∧ Stepwise.Run Go w c (.done r) ∧
      Free r (L ++ M) ∧ Trek Admit u' (.rest (C.fill r)) (.rest q)

lemma completes_of_trek (t : Trek (fun l x y => ∃ f, Move f l x y) u x y) (e : y = .rest q) :
    Completes x u q := by
  induction t with
  | nil => subst e; exact .nil _
  | cons t _ i =>
    have i := i e
    obtain ⟨_,t⟩ := t
    cases t with
    | eqn C k => exact .cons ⟨⟨_,.eqn C k⟩,trivial⟩ i
    | @enter C A L M a b ha hb =>
      obtain ⟨w,r,u',rfl,g,w',i⟩ := i
      obtain ⟨_,_,_,_,_,_,_,_,m⟩ := Stepwise.match_start ha hb
      have g := Stepwise.fair_of_return m g
      exact .cons ⟨⟨_,.enter C ha hb⟩,fun _ => trivial⟩ ((play_trek C A L M g).trans
        (.cons ⟨⟨_,.leave C A w'⟩,trivial⟩ i))
    | work C A L M g =>
      obtain ⟨w,r,u',rfl,g',w',i⟩ := i
      exact ⟨_::w,r,u',rfl,.cons g g',w',i⟩
    | leave C A w => exact ⟨[],_,_,rfl,.nil _,w,i⟩

/-- Every state on a completed run of the derivation passes its check. -/
theorem admit_of_return (t : Trek (fun l x y => ∃ f, Move f l x y) u (.rest p) (.rest q)) :
    Trek Admit u (.rest p) (.rest q) := completes_of_trek t rfl

/-! ## Schedules from single steps -/

/-- **The graph evaluation along σ consists of single steps.** -/
theorem follows_steps (t : LK p L) : Follows p σ L F ↔
    ∃ u h, Trek Allow u (.rest (Half.start p)) (.rest h) ∧ entered u = σ ∧ h.Reads L F := by
  constructor
  · intro f
    obtain ⟨q,r,w,s⟩ := follows_iff.mp f
    obtain ⟨u,r,e⟩ := trek_of_program r
    obtain ⟨v,_,r,o,m⟩ := (meet_start t).forward_trek r
    obtain ⟨h,rfl,_,k⟩ := m.rest_left
    exact ⟨v,h,r,(Stepwise.entered_eq o).trans e,k.reads w s⟩
  · rintro ⟨u,h,r,rfl,s⟩
    exact ⟨h,run_of_trek (r.map id fun e => e.1),s⟩

/-- **Correspondence from single steps.** The results of the evaluation
along σ are the figures of the cut-free derivations that single steps
reach, if they open the cuts in the order σ. -/
theorem follows_moves (t : LK p L) : Follows p σ L F ↔
    ∃ u q, Trek Admit u (.rest p) (.rest q) ∧ entered u = σ ∧ Free q L ∧ Shown q F := by
  constructor
  · intro f
    obtain ⟨q,r,w,s⟩ := follows_iff.mp f
    obtain ⟨u,r,e⟩ := trek_of_program r
    exact ⟨u,q,r,e,w,s⟩
  · rintro ⟨u,q,r,rfl,w,s⟩
    obtain ⟨v,_,r,o,m⟩ := (meet_start t).forward_trek r
    obtain ⟨h,rfl,_,k⟩ := m.rest_left
    refine (follows_steps t).mpr ⟨v,h,r,Stepwise.entered_eq o,k.reads w s⟩

/-- At every checkpoint of a run of the derivation the evaluation along
the same cuts has a state that suits it, and conversely. -/
theorem checkpoints (t : LK p K) :
    (∀ u q, Trek Admit u (.rest p) (.rest q) →
      ∃ h, Half.Run (.start p) (entered u) h ∧ h.Suits q) ∧
    ∀ u h, Trek Allow u (.rest (Half.start p)) (.rest h) →
      ∃ v q, Trek Admit v (.rest p) (.rest q) ∧ entered v = entered u ∧ h.Suits q := by
  constructor
  · intro u q r
    obtain ⟨v,_,r,o,m⟩ := (meet_start t).forward_trek r
    obtain ⟨h,rfl,_,k⟩ := m.rest_left
    exact ⟨h,Stepwise.entered_eq o ▸ run_of_trek (r.map id fun e => e.1),k⟩
  · intro u h r
    obtain ⟨v,_,r,o,m⟩ := (meet_start t).reflect_trek r
    obtain ⟨q,rfl,_,k⟩ := m.rest_right
    exact ⟨v,q,r,Stepwise.entered_eq o,k⟩

/-! ## Further rules around a state -/

namespace Rim

/-- Put a hole into the hole of another derivation. -/
def comp {α : Type*} : Rim α → Rim α → Rim α
  | .here,E => E
  | .ex s C,E => .ex s (C.comp E)
  | .wk A C,E => .wk A (C.comp E)
  | .par C,E => .par (C.comp E)
  | .ctr C,E => .ctr (C.comp E)
  | .tensorL n C q,E => .tensorL n (C.comp E) q
  | .tensorR n p C,E => .tensorR n p (C.comp E)
  | .mixL n C q,E => .mixL n (C.comp E) q
  | .mixR n p C,E => .mixR n p (C.comp E)
  | .cutL A C q,E => .cutL A (C.comp E) q
  | .cutR A p C,E => .cutR A p (C.comp E)

variable {C E : Rim Code} {C' E' : Rim Half}

lemma fill_comp (C E : Rim Code) (p : Code) : (C.comp E).fill p = C.fill (E.fill p) := by
  induction C with
  | here => rfl
  | _ => simp only [comp,fill, *]

lemma load_comp (C E : Rim Half) (h : Half) : (C.comp E).load h = C.load (E.load h) := by
  induction C with
  | here => rfl
  | _ => simp only [comp,load, *]

lemma place_comp {α : Type*} (C E : Rim α) : (C.comp E).place = C.place ++ E.place := by
  induction C with
  | here => rfl
  | _ => simp only [comp,place,List.cons_append, *]

lemma Fit.comp (e : Fit C' C) (d : Fit E' E) : Fit (C'.comp E') (C.comp E) := by
  induction e with
  | here => exact d
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | tensorL _ g i => exact .tensorL i g
  | tensorR g _ i => exact .tensorR g i
  | mixL _ g i => exact .mixL i g
  | mixR g _ i => exact .mixR g i
  | cutL _ g i => exact .cutL i g
  | cutR g _ i => exact .cutR g i

end Rim

def Stage.under (D : Rim Code) : Stage → Stage
  | .rest p => .rest (D.fill p)
  | .busy C A L M c => .busy (D.comp C) A L M c

def Sketch.under (D : Rim Half) : Sketch → Sketch
  | .rest h => .rest (D.load h)
  | .busy C s z => .busy (D.comp C) s z

/-- The place of a cut below further rules. All other names stay. -/
def below (π : Place) : Sign Place → Sign Place
  | .enter ρ => .enter (π ++ ρ)
  | .leave ρ => .leave (π ++ ρ)
  | l => l

lemma below_seen (π : Place) (A : Formula) (k : Label) : below π (seen A k) = seen A k := by
  unfold Stepwise.seen; split <;> rfl

lemma below_plain (π : Place) (k : Label) : below π (plain k) = plain k := by
  unfold Stepwise.plain; split <;> rfl

theorem Move.under (D : Rim Code) (m : Move f l x y) :
    Move f (below D.place l) (x.under D) (y.under D) := by
  cases m with
  | eqn C e =>
    simp only [Stage.under,← Rim.fill_comp]
    exact .eqn (D.comp C) e
  | enter C ha hb =>
    simp only [Stage.under,← Rim.fill_comp,below,← Rim.place_comp]
    exact .enter (D.comp C) ha hb
  | work C A L M g =>
    rw [below_seen]
    exact .work (D.comp C) A L M g
  | leave C A w =>
    simp only [Stage.under,← Rim.fill_comp,below,← Rim.place_comp]
    exact .leave (D.comp C) A w

theorem Draw.under (D : Rim Half) (m : Draw l g g') :
    Draw (below D.place l) (g.under D) (g'.under D) := by
  cases m with
  | enter C s r₁ r₂ =>
    simp only [Sketch.under,← Rim.load_comp,below,← Rim.place_comp]
    exact .enter (D.comp C) s r₁ r₂
  | work C s t =>
    have e : below D.place l = l := by cases t <;> first | rfl | exact below_plain ..
    rw [e]
    exact .work (D.comp C) s t
  | leave C s z k =>
    simp only [Sketch.under,← Rim.load_comp,below,← Rim.place_comp]
    exact .leave (D.comp C) s z k

theorem Admit.under (D : Rim Code) (m : Admit l x y) :
    Admit (below D.place l) (x.under D) (y.under D) :=
  ⟨⟨_,m.1.choose_spec.under D⟩,by cases y <;> exact m.2⟩

theorem Allow.under (D : Rim Half) (m : Allow l g g') :
    Allow (below D.place l) (g.under D) (g'.under D) :=
  ⟨m.1.under D,by cases g' <;> exact m.2⟩

/-- **A related pair stays related under every typed context.** The pair
can be in the middle of a cut. The context can have any rules and further
cuts, and its side premises only have to suit each other. -/
theorem Meet.under {D : Rim Code} {D' : Rim Half} (e : D'.Fit D) (n : Nest N K D.fill)
    (m : Meet N x g) : Meet K (x.under D) (g.under D') := by
  cases m with
  | rest t s => exact .rest (n.typed t) (e.fill s)
  | @busy C _ s c z e' n' f i =>
    refine .busy (e.comp e') ?_ f i
    have h : (D.comp C).fill = fun p => D.fill (C.fill p) := funext (D.fill_comp C)
    rw [h]
    exact n'.comp n

end PWS.LKStar.Derivation
