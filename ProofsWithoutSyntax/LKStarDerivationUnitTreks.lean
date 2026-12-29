import ProofsWithoutSyntax.LKStarDerivationUnitSteps

/-! # Runs of single steps, with units

The one-move theorems are applied along runs that may stop anywhere. A
run from checkpoint to checkpoint is a schedule on both sides, and the
two local checks never remove a completed run. So the graph evaluation
along a schedule follows from the single steps.

Further rules can be put around a related pair at any time, also in the
middle of a cut. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Batch Box Readout Open Nonliteral Inside Local
  Prunes)
open PWS.LKStar.Units.Structural.Stepwise (Ctl Fine Go Fair Beat Match Cast Label Sign Vital Lively
  Follow Hush Trek seen plain Nest audible entered Shows shows_iff)
open Seat (Faces Touch Play)

variable {A : Formula} {K L M N : Seq} {a b p q r : Code} {c c' : Ctl} {k : Label}
  {l : Sign Place} {F G H : Figure ℕ} {h h' h₁ h₂ : Half} {π : Place} {f wl : Bool}
  {x y : Stage} {g g' : Sketch} {u v : List (Sign Place)} {σ : List Place}

/-! ## Both directions along runs -/

theorem Meet.forward_trek (m : Meet K x g) (h : Trek (Admit wl) u x y) :
    ∃ v g', Trek (Allow wl) v g g' ∧ audible v = audible u ∧ Meet K y g' := by
  induction h generalizing g with
  | nil => exact ⟨[],g,.nil _,rfl,m⟩
  | cons e _ i =>
    obtain ⟨_,t,m⟩ := m.forward e
    obtain ⟨v,p,q⟩ := t.trek
    obtain ⟨v',_,p',q',m⟩ := i m
    exact ⟨v ++ v',_,p.trans p',by rw [Stepwise.audible_app,q,q',← Stepwise.audible_cons],m⟩

theorem Meet.reflect_trek (m : Meet K x g) (h : Trek (Allow wl) u g g') :
    ∃ v y, Trek (Admit wl) v x y ∧ audible v = audible u ∧ Meet K y g' := by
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
    (∃ u p, Trek (Admit wl) u x (.rest p)) ↔ ∃ v h, Trek (Allow wl) v g (.rest h) := by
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
    Trek (Admit wl) (w.map (seen A)) (.busy C A L M c) (.busy C A L M c') := by
  induction h with
  | nil => exact .nil _
  | cons e _ i => exact .cons ⟨⟨_,.work C A L M e.1⟩,fun _ => e.2⟩ i

lemma entered_play (A : Formula) (w : List Label) :
    entered (w.map (seen A) : List (Sign Place)) = [] := by
  induction w with
  | nil => rfl
  | cons k w i => rw [List.map_cons,Stepwise.entered_seen,i]

/-- The end of a phase as single moves. -/
lemma neat_trek (C : Rim Code) (A : Formula) {L M : Seq}
    (h : Relation.ReflTransGen (Tame wl (L ++ M)) p q) :
    ∃ u, Trek (Admit wl) u (.settle C A L M p) (.settle C A L M q) ∧ entered u = [] := by
  induction h with
  | refl => exact ⟨[],.nil _,rfl⟩
  | tail _ t i =>
    obtain ⟨u,i,n⟩ := i
    rcases t with t|⟨g,t,k⟩
    · exact ⟨_,i.trans (.cons ⟨⟨_,.tidy C A t⟩,trivial⟩ (.nil _)),by simp [n]⟩
    · exact ⟨_,i.trans (.cons ⟨⟨_,.merge C A g t k⟩,trivial⟩ (.nil _)),by simp [n]⟩

/-- Every completed phase is a run of single steps at the same cut. -/
theorem trek_of_act (t : Act wl π p q) :
    ∃ u, Trek (Admit wl) u (.rest p) (.rest q) ∧ entered u = [π] := by
  obtain ⟨C,A,L,M,a,b,r,rfl,rfl,rfl,ha,hb,s,k,n⟩ := t.rim
  obtain ⟨w,s',t,e⟩ := Stepwise.run_of_solve ha hb k
  obtain ⟨v,t',z⟩ := neat_trek (wl:=wl) C A n.path
  refine ⟨_,.cons ⟨⟨_,.enter C ha hb⟩,fun _ => trivial⟩ ((play_trek C A L M t).trans
    (.cons ⟨⟨_,.read C A e.src⟩,trivial⟩ (.cons ⟨⟨_,.tidy C A e⟩,trivial⟩ (t'.trans
      (.cons ⟨⟨_,.leave C A n.slim⟩,trivial⟩ (.nil _)))))),?_⟩
  simp [entered_play,z]

theorem trek_of_program (t : Program wl p σ q) :
    ∃ u, Trek (Admit wl) u (.rest p) (.rest q) ∧ entered u = σ := by
  induction t with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons a _ i =>
    obtain ⟨u,t,e⟩ := trek_of_act a
    obtain ⟨v,t',e'⟩ := i
    exact ⟨_,t.trans t',by rw [Stepwise.entered_app,e,e']; rfl⟩

/-! ## Completed runs of the graph -/

/-- The graph Z can be reached from the present state of the cut. -/
def Seat.Leads (wl : Bool) (s : Seat) (Z : Annals s.Ω) : Option Box → Prop
  | none => ∃ b, Open s.i s.j s.A s.l s.r s.Ω b ∧ Elementary.Leads wl Z b
  | some b => Elementary.Leads wl Z b

lemma leads_head {Ω : ASeq} {Z : Annals Ω} {b c : Box} (k : Inside b c)
    (h : Elementary.Leads wl Z c) : Elementary.Leads wl Z b := by
  cases h with
  | graph => cases k
  | box i r d => exact .box (i.head k) r d

lemma leads_read {Ω : ASeq} {U Z : Annals Ω} {b : Box} (k : Readout b U)
    (h : Elementary.Leads wl Z (.graph U)) : Elementary.Leads wl Z b := by
  cases h with
  | graph d => exact .box .refl k d
  | box i r => cases Elementary.graph_stuck i; exact (Elementary.not_read r).elim

lemma leads_drop {Ω : ASeq} {U V Z : Annals Ω} (g : wl = true) (k : Drop U V)
    (h : Elementary.Leads wl Z (.graph V)) : Elementary.Leads wl Z (.graph U) := by
  cases h with
  | graph d => exact .graph (d.head ⟨g,k⟩)
  | box i r => cases Elementary.graph_stuck i; exact (Elementary.not_read r).elim

lemma Seat.Leads.back {s : Seat} {Z : Annals s.Ω} {z w : Option Box} (h : s.Leads wl Z w)
    (t : s.Stroke l z w) : s.Leads wl Z z := by
  cases t with
  | literal i => exact ⟨_,.literal (Stepwise.sided_iff.mpr ⟨_,i⟩),h⟩
  | compound i => exact ⟨_,i,h⟩
  | copy m => exact leads_head (.copy m) h
  | beat e => exact leads_head (.tick e.tick) h

lemma Seat.Leads.alive {s : Seat} {Z : Annals s.Ω} {z : Option Box} (h : s.Leads wl Z z) :
    Seat.alive z := by
  cases z with
  | none => trivial
  | some b =>
    cases b with
    | copies | graph => trivial
    | chart xs ys a =>
      cases show Elementary.Leads wl Z _ from h with
      | box i r =>
        obtain ⟨_,rfl,t⟩ := Elementary.from_chart i
        obtain ⟨_,_,rfl⟩ := Stepwise.readout_value r
        exact Stepwise.Returns.lively ⟨_,_,t⟩

/-- A graph reached from the start is a result of the calculus. -/
lemma Seat.Leads.rule {s : Seat} {Z : Annals s.Ω} (h : s.Leads wl Z none)
    (g : wl = true → Plain Z) : Elementary.rule wl s.frame s.l.X s.r.X Z := by
  obtain ⟨b,o,h⟩ := h
  refine (Elementary.local_iff s.frame).mp ?_
  cases h with
  | graph => cases o
  | box i r d => exact ⟨_,⟨_,_,o,i,r⟩,d,g⟩

/-- What a run that ends at a checkpoint does from a given state. -/
def Traces (wl : Bool) (g : Sketch) (σ : List Place) (h' : Half) : Prop :=
  match g with
  | .rest h => Half.Run wl h σ h'
  | .busy C s z => ∃ (Z : Annals s.Ω) (H : Figure ℕ),
      s.Leads wl Z z ∧ (wl = true → Plain Z) ∧ H.Iso (.read (s.xs ++ s.ys) Z) ∧
      Half.Run wl (C.load (.done (s.L ++ s.M) H)) σ h'

lemma Rim.act_half (C : Rim Half) (a : Half.Act wl π h h') :
    Half.Act wl (C.place ++ π) (C.load h) (C.load h') := by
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

lemma traces_of_trek (t : Trek (Draw wl) u g g') (e : g' = .rest h') : Traces wl g (entered u) h' := by
  induction t with
  | nil => subst e; exact .nil
  | cons t _ i =>
    have i := i e
    cases t with
    | enter C s r₁ r₂ =>
      obtain ⟨Z,H,j,z,k,i⟩ := i
      have a := C.act_half (.here r₁ r₂
        ⟨_,_,_,_,_,_,_,s.frame,_,_,_,s.left,s.right,s.out,.refl _,.refl _,j.rule z,k⟩)
      rw [List.append_nil] at a
      exact .cons a i
    | work C s t =>
      obtain ⟨Z,H,j,z,k,run⟩ := i
      refine ⟨Z,H,j.back t,z,k,?_⟩
      cases t <;> simpa using run
    | read C s r =>
      obtain ⟨Z,H,j,z,k,run⟩ := i
      exact ⟨Z,H,leads_read r j,z,k,run⟩
    | merge C s g d =>
      obtain ⟨Z,H,j,z,k,run⟩ := i
      exact ⟨Z,H,leads_drop g d j,z,k,run⟩
    | leave C s z k => exact ⟨_,_,.graph .refl,z,k,i⟩

/-- **A run of the graph between checkpoints is an evaluation along the
cuts that it opens.** No check is assumed. -/
theorem run_of_trek (t : Trek (Draw wl) u (.rest h) (.rest h')) : Half.Run wl h (entered u) h' :=
  traces_of_trek t rfl

/-! ## The checks lose nothing -/

/-- Every state on a completed run of the graph passes its check. -/
theorem allow_of_return (t : Trek (Draw wl) u g (.rest h')) : Trek (Allow wl) u g (.rest h') := by
  generalize e : Sketch.rest h' = g' at t
  induction t with
  | nil => exact .nil _
  | @cons _ _ _ d _ t w i =>
    refine .cons ⟨t,?_⟩ (i e)
    have j := traces_of_trek w e.symm
    cases d with
    | rest => trivial
    | busy C s z =>
      obtain ⟨_,_,j,_⟩ := j
      exact j.alive

/-- What a run of all moves that ends at a checkpoint consists of. -/
def Completes (wl : Bool) (x : Stage) (u : List (Sign Place)) (q : Code) : Prop :=
  match x with
  | .busy C A L M c => ∃ (w : List Label) (r : Code) (u' : List (Sign Place)),
      u = w.map (seen A) ++ .read C.place::u' ∧ Stepwise.Run Go w c (.done r) ∧
      Free r (L ++ M) ∧ Trek (Admit wl) u' (.settle C A L M r) (.rest q)
  | x => Trek (Admit wl) u x (.rest q)

lemma completes_of_trek (t : Trek (fun l x y => ∃ f, Move wl f l x y) u x y) (e : y = .rest q) :
    Completes wl x u q := by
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
        (.cons ⟨⟨_,.read C A w'⟩,trivial⟩ i))
    | work C A L M g =>
      obtain ⟨w,r,u',rfl,g',w',i⟩ := i
      exact ⟨_::w,r,u',rfl,.cons g g',w',i⟩
    | read C A w => exact ⟨[],_,_,rfl,.nil _,w,i⟩
    | tidy C A k => exact .cons ⟨⟨_,.tidy C A k⟩,trivial⟩ i
    | merge C A g k c => exact .cons ⟨⟨_,.merge C A g k c⟩,trivial⟩ i
    | leave C A g => exact .cons ⟨⟨_,.leave C A g⟩,trivial⟩ i

/-- Every state on a completed run of the derivation passes its check. -/
theorem admit_of_return (t : Trek (fun l x y => ∃ f, Move wl f l x y) u (.rest p) (.rest q)) :
    Trek (Admit wl) u (.rest p) (.rest q) := completes_of_trek t rfl

/-! ## Schedules from single steps -/

/-- **The graph evaluation along σ consists of single steps.** -/
theorem follows_steps (t : LK p L) : Follows wl p σ L F ↔
    ∃ u h, Trek (Allow wl) u (.rest (Half.start p)) (.rest h) ∧ entered u = σ ∧ h.Reads L F := by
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
theorem follows_moves (t : LK p L) : Follows wl p σ L F ↔
    ∃ u q, Trek (Admit wl) u (.rest p) (.rest q) ∧ entered u = σ ∧ Free q L ∧ Shown q F := by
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
    (∀ u q, Trek (Admit wl) u (.rest p) (.rest q) →
      ∃ h, Half.Run wl (.start p) (entered u) h ∧ h.Suits q) ∧
    ∀ u h, Trek (Allow wl) u (.rest (Half.start p)) (.rest h) →
      ∃ v q, Trek (Admit wl) v (.rest p) (.rest q) ∧ entered v = entered u ∧ h.Suits q := by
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
  | .settle C A L M r => .settle (D.comp C) A L M r

def Sketch.under (D : Rim Half) : Sketch → Sketch
  | .rest h => .rest (D.load h)
  | .busy C s z => .busy (D.comp C) s z

/-- The place of a cut below further rules. All other names stay. -/
def below (π : Place) : Sign Place → Sign Place
  | .enter ρ => .enter (π ++ ρ)
  | .read ρ => .read (π ++ ρ)
  | .leave ρ => .leave (π ++ ρ)
  | l => l

lemma below_seen (π : Place) (A : Formula) (k : Label) : below π (seen A k) = seen A k := by
  unfold Stepwise.seen; split <;> rfl

lemma below_plain (π : Place) (k : Label) : below π (plain k) = plain k := by
  unfold Stepwise.plain; split <;> rfl

theorem Move.under (D : Rim Code) (m : Move wl f l x y) :
    Move wl f (below D.place l) (x.under D) (y.under D) := by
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
  | read C A w =>
    simp only [Stage.under,below,← Rim.place_comp]
    exact .read (D.comp C) A w
  | tidy C A e => exact .tidy (D.comp C) A e
  | merge C A g e c => exact .merge (D.comp C) A g e c
  | leave C A w =>
    simp only [Stage.under,← Rim.fill_comp,below,← Rim.place_comp]
    exact .leave (D.comp C) A w

theorem Draw.under (D : Rim Half) (m : Draw wl l g g') :
    Draw wl (below D.place l) (g.under D) (g'.under D) := by
  cases m with
  | enter C s r₁ r₂ =>
    simp only [Sketch.under,← Rim.load_comp,below,← Rim.place_comp]
    exact .enter (D.comp C) s r₁ r₂
  | work C s t =>
    have e : below D.place l = l := by cases t <;> first | rfl | exact below_plain ..
    rw [e]
    exact .work (D.comp C) s t
  | read C s z =>
    simp only [Sketch.under,below,← Rim.place_comp]
    exact .read (D.comp C) s z
  | merge C s g d => exact .merge (D.comp C) s g d
  | leave C s z k =>
    simp only [Sketch.under,← Rim.load_comp,below,← Rim.place_comp]
    exact .leave (D.comp C) s z k

theorem Admit.under (D : Rim Code) (m : Admit wl l x y) :
    Admit wl (below D.place l) (x.under D) (y.under D) :=
  ⟨⟨_,m.1.choose_spec.under D⟩,by cases y <;> exact m.2⟩

theorem Allow.under (D : Rim Half) (m : Allow wl l g g') :
    Allow wl (below D.place l) (g.under D) (g'.under D) :=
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
  | @settle C _ s r U e' n' w i =>
    refine .settle (e.comp e') ?_ w i
    have h : (D.comp C).fill = fun p => D.fill (C.fill p) := funext (D.fill_comp C)
    rw [h]
    exact n'.comp n

end PWS.LKStar.Units.Structural.Derivation
