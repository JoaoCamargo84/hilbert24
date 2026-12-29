import ProofsWithoutSyntax.LKStarDerivationUnitRim

/-! # Single steps in an arbitrary derivation, with units

Between two checkpoints one ready cut of the derivation is active. Its
premises are cut free, and any rules of the derivation can surround it.
`Stage` is the present state of the sequent side and `Sketch` that of the
graph side. `Meet` relates them through every such context.

A ready cut of the derivation is a ready cut of the evaluated derivation
and conversely. So here both directions hold without a hypothesis on the
order of the cuts. -/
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
  Follow Hush Trek seen plain Nest audible entered Shows shows_iff)
open Seat (Faces Touch Play)

variable {A : Formula} {K L M N : Seq} {a b p q r : Code} {c c' : Ctl} {k : Label}
  {l : Sign Place} {F G H : Figure ℕ} {h h' h₁ h₂ : Half} {π : Place} {f wl : Bool}

/-! ## Contexts on both sides -/

namespace Rim

/-- The same rules on the way to the hole, and side premises that suit. -/
inductive Fit : Rim Half → Rim Code → Prop
  | here : Fit .here .here
  | ex (s : Shuffle) {C' : Rim Half} {C : Rim Code} : Fit C' C → Fit (.ex s C') (.ex s C)
  | wk (A : Formula) {C' : Rim Half} {C : Rim Code} : Fit C' C → Fit (.wk A C') (.wk A C)
  | par {C' : Rim Half} {C : Rim Code} : Fit C' C → Fit (.par C') (.par C)
  | ctr {C' : Rim Half} {C : Rim Code} : Fit C' C → Fit (.ctr C') (.ctr C)
  | tensorL {n : ℕ} {C' : Rim Half} {C : Rim Code} {h : Half} {q : Code} :
      Fit C' C → h.Suits q → Fit (.tensorL n C' h) (.tensorL n C q)
  | tensorR {n : ℕ} {C' : Rim Half} {C : Rim Code} {h : Half} {q : Code} :
      h.Suits q → Fit C' C → Fit (.tensorR n h C') (.tensorR n q C)
  | mixL {n : ℕ} {C' : Rim Half} {C : Rim Code} {h : Half} {q : Code} :
      Fit C' C → h.Suits q → Fit (.mixL n C' h) (.mixL n C q)
  | mixR {n : ℕ} {C' : Rim Half} {C : Rim Code} {h : Half} {q : Code} :
      h.Suits q → Fit C' C → Fit (.mixR n h C') (.mixR n q C)
  | cutL {A : Formula} {C' : Rim Half} {C : Rim Code} {h : Half} {q : Code} :
      Fit C' C → h.Suits q → Fit (.cutL A C' h) (.cutL A C q)
  | cutR {A : Formula} {C' : Rim Half} {C : Rim Code} {h : Half} {q : Code} :
      h.Suits q → Fit C' C → Fit (.cutR A h C') (.cutR A q C)

variable {C : Rim Code} {C' : Rim Half}

lemma Fit.place (e : Fit C' C) : C'.place = C.place := by
  induction e with
  | here => rfl
  | ex _ _ i | wk _ _ i | par _ i | ctr _ i => exact i
  | tensorL _ _ i | mixL _ _ i | cutL _ _ i | tensorR _ _ i | mixR _ _ i | cutR _ _ i =>
    simp only [Rim.place,i]

lemma Fit.fill (e : Fit C' C) (s : h.Suits p) : (C'.load h).Suits (C.fill p) := by
  induction e with
  | here => exact s
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | tensorL _ g i => exact .tensor i g
  | tensorR g _ i => exact .tensor g i
  | mixL _ g i => exact .mix i g
  | mixR g _ i => exact .mix g i
  | cutL _ g i => exact .cut i g
  | cutR g _ i => exact .cut g i

lemma no_cut (C : Rim Code) (t : Free (C.fill (.cut A a b)) K) : False := by
  have n := C.fill_cuts (.cut A a b) (.ax 0)
  rw [t.zero] at n
  simp only [Code.cuts] at n
  omega

lemma no_reads (C : Rim Half) (r : (C.load (.cut A h₁ h₂)).Reads K F) : False := by
  induction C generalizing K F with
  | here => cases r
  | ex _ _ i => cases r with | ex _ r => exact i r
  | wk _ _ i => cases r with | wk _ r => exact i r
  | par _ i => cases r with | par r => exact i r
  | ctr _ i => cases r with | ctr r => exact i r
  | tensorL _ _ _ i => cases r with | tensor r _ => exact i r
  | tensorR _ _ _ i => cases r with | tensor _ r => exact i r
  | mixL _ _ _ i => cases r with | mix r _ => exact i r
  | mixR _ _ _ i => cases r with | mix _ r => exact i r
  | cutL => cases r
  | cutR => cases r

/-- A cut of the derivation is a cut of the evaluated derivation. -/
theorem find_half (C : Rim Code) (s : h.Suits (C.fill (.cut A a b))) :
    ∃ (C' : Rim Half) (h₁ h₂ : Half), h = C'.load (.cut A h₁ h₂) ∧ Fit C' C ∧
      h₁.Suits a ∧ h₂.Suits b := by
  induction C generalizing h with
  | here =>
    cases s with
    | free _ t => exact (no_cut .here t).elim
    | cut s g => exact ⟨.here,_,_,rfl,.here,s,g⟩
  | ex o C i =>
    cases s with
    | free _ t => exact (no_cut (.ex o C) t).elim
    | ex _ s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.ex o C',_,_,rfl,.ex o e,u,v⟩
  | wk B C i =>
    cases s with
    | free _ t => exact (no_cut (.wk B C) t).elim
    | wk _ s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.wk B C',_,_,rfl,.wk B e,u,v⟩
  | par C i =>
    cases s with
    | free _ t => exact (no_cut (.par C) t).elim
    | par s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.par C',_,_,rfl,.par e,u,v⟩
  | ctr C i =>
    cases s with
    | free _ t => exact (no_cut (.ctr C) t).elim
    | ctr s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.ctr C',_,_,rfl,.ctr e,u,v⟩
  | tensorL n C o i =>
    cases s with
    | free _ t => exact (no_cut (.tensorL n C o) t).elim
    | tensor s g =>
      obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.tensorL n C' _,_,_,rfl,.tensorL e g,u,v⟩
  | tensorR n o C i =>
    cases s with
    | free _ t => exact (no_cut (.tensorR n o C) t).elim
    | tensor g s =>
      obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.tensorR n _ C',_,_,rfl,.tensorR g e,u,v⟩
  | mixL n C o i =>
    cases s with
    | free _ t => exact (no_cut (.mixL n C o) t).elim
    | mix s g => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.mixL n C' _,_,_,rfl,.mixL e g,u,v⟩
  | mixR n o C i =>
    cases s with
    | free _ t => exact (no_cut (.mixR n o C) t).elim
    | mix g s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.mixR n _ C',_,_,rfl,.mixR g e,u,v⟩
  | cutL B C o i =>
    cases s with
    | free _ t => exact (no_cut (.cutL B C o) t).elim
    | cut s g => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.cutL B C' _,_,_,rfl,.cutL e g,u,v⟩
  | cutR B o C i =>
    cases s with
    | free _ t => exact (no_cut (.cutR B o C) t).elim
    | cut g s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.cutR B _ C',_,_,rfl,.cutR g e,u,v⟩

/-- Conversely a cut that is still to be evaluated is a cut of the
derivation. -/
theorem find_code (C' : Rim Half) (s : (C'.load (.cut A h₁ h₂)).Suits p) :
    ∃ (C : Rim Code) (a b : Code), p = C.fill (.cut A a b) ∧ Fit C' C ∧
      h₁.Suits a ∧ h₂.Suits b := by
  induction C' generalizing p with
  | here =>
    cases s with
    | free r => cases r
    | cut s g => exact ⟨.here,_,_,rfl,.here,s,g⟩
  | ex o C i =>
    cases s with
    | free r => exact (no_reads (.ex o C) r).elim
    | ex _ s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.ex o C',_,_,rfl,.ex o e,u,v⟩
  | wk B C i =>
    cases s with
    | free r => exact (no_reads (.wk B C) r).elim
    | wk _ s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.wk B C',_,_,rfl,.wk B e,u,v⟩
  | par C i =>
    cases s with
    | free r => exact (no_reads (.par C) r).elim
    | par s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.par C',_,_,rfl,.par e,u,v⟩
  | ctr C i =>
    cases s with
    | free r => exact (no_reads (.ctr C) r).elim
    | ctr s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.ctr C',_,_,rfl,.ctr e,u,v⟩
  | tensorL n C o i =>
    cases s with
    | free r => exact (no_reads (.tensorL n C o) r).elim
    | tensor s g =>
      obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.tensorL n C' _,_,_,rfl,.tensorL e g,u,v⟩
  | tensorR n o C i =>
    cases s with
    | free r => exact (no_reads (.tensorR n o C) r).elim
    | tensor g s =>
      obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.tensorR n _ C',_,_,rfl,.tensorR g e,u,v⟩
  | mixL n C o i =>
    cases s with
    | free r => exact (no_reads (.mixL n C o) r).elim
    | mix s g => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.mixL n C' _,_,_,rfl,.mixL e g,u,v⟩
  | mixR n o C i =>
    cases s with
    | free r => exact (no_reads (.mixR n o C) r).elim
    | mix g s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.mixR n _ C',_,_,rfl,.mixR g e,u,v⟩
  | cutL B C o i =>
    cases s with
    | free r => cases r
    | cut s g => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.cutL B C' _,_,_,rfl,.cutL e g,u,v⟩
  | cutR B o C i =>
    cases s with
    | free r => cases r
    | cut g s => obtain ⟨C',_,_,rfl,e,u,v⟩ := i s; exact ⟨.cutR B _ C',_,_,rfl,.cutR g e,u,v⟩

end Rim

/-! ## The two systems -/

/-- A derivation, or a derivation in which one ready cut is being reduced. -/
inductive Stage
  | rest (p : Code)
  | busy (C : Rim Code) (A : Formula) (L M : Seq) (c : Ctl)
  /- The strategy has returned, and truth axioms can still be merged. -/
  | settle (C : Rim Code) (A : Formula) (L M : Seq) (r : Code)

/-- The present expression. -/
def Stage.code : Stage → Code
  | .rest p => p
  | .busy C _ _ _ c => C.fill c.code
  | .settle C _ _ _ r => C.fill r

/-- The conclusion never changes. -/
def Stage.Proves (K : Seq) : Stage → Prop
  | .rest p => LK p K
  | .busy C _ L M c => Nest (L ++ M) K C.fill ∧ Fine c L M
  | .settle C _ L M r => Nest (L ++ M) K C.fill ∧ Free r (L ++ M)

/-- The check of G8f for literal cuts. -/
def Stage.vital : Stage → Prop
  | .busy _ A _ _ c => ¬ Nonliteral A → Vital c
  | _ => True

/-- Moves of the strategy. The parameter is true in LK*W, and the first
index is the direction flag. -/
inductive Move (wl : Bool) : Bool → Sign Place → Stage → Stage → Prop
  /- An ordinary equation between two cut-free subproofs. -/
  | eqn (C : Rim Code) {N : Seq} {p q : Code} : Convert N p q →
      Move wl false .tau (.rest (C.fill p)) (.rest (C.fill q))
  | enter (C : Rim Code) {A : Formula} {L M : Seq} {a b : Code} : Free a (A::L) →
      Free b (A.dual::M) → Move wl false (.enter C.place) (.rest (C.fill (.cut A a b)))
        (.busy C A L M (.cut A L M a b))
  | work (C : Rim Code) (A : Formula) (L M : Seq) {k : Label} {c c' : Ctl} : Go k c c' →
      Move wl k.flag (seen A k) (.busy C A L M c) (.busy C A L M c')
  | read (C : Rim Code) (A : Formula) {L M : Seq} {r : Code} : Free r (L ++ M) →
      Move wl false (.read C.place) (.busy C A L M (.done r)) (.settle C A L M r)
  | tidy (C : Rim Code) (A : Formula) {L M : Seq} {q r : Code} : Convert (L ++ M) q r →
      Move wl false .tau (.settle C A L M q) (.settle C A L M r)
  /- One truth axiom is merged with a twin. -/
  | merge (C : Rim Code) (A : Formula) {L M : Seq} {q r : Code} : wl = true →
      Trim (L ++ M) q r → Clean q (L ++ M) →
      Move wl false .merge (.settle C A L M q) (.settle C A L M r)
  /- In LK*W the phase closes with a derivation of LK*W. -/
  | leave (C : Rim Code) (A : Formula) {L M : Seq} {r : Code} :
      (wl = true → Slim False r (L ++ M)) →
      Move wl false (.leave C.place) (.settle C A L M r) (.rest (C.fill r))

/-- An evaluated derivation, or one in which a graph cut is running. -/
inductive Sketch
  | rest (h : Half)
  | busy (C : Rim Half) (s : Seat) (x : Option Box)

def Sketch.lively : Sketch → Prop
  | .rest _ => True
  | .busy _ _ x => Seat.alive x

/-- Moves of the graph. A cut can start when its two premises have a
graph. The addresses of the seat are arbitrary. -/
inductive Draw (wl : Bool) : Sign Place → Sketch → Sketch → Prop
  | enter (C : Rim Half) (s : Seat) {h k : Half} :
      h.Reads (s.A::s.L) (.read (s.i::s.xs) s.l.X) →
      k.Reads (s.A.dual::s.M) (.read (s.j::s.ys) s.r.X) →
      Draw wl (.enter C.place) (.rest (C.load (.cut s.A h k))) (.busy C s none)
  | work (C : Rim Half) (s : Seat) {l : Sign Place} {x y : Option Box} : Seat.Stroke s l x y →
      Draw wl l (.busy C s x) (.busy C s y)
  | read (C : Rim Half) (s : Seat) {b : Box} {U : Annals s.Ω} : Readout b U →
      Draw wl (.read C.place) (.busy C s (some b)) (.busy C s (some (.graph U)))
  | merge (C : Rim Half) (s : Seat) {U Z : Annals s.Ω} : wl = true → Drop U Z →
      Draw wl .merge (.busy C s (some (.graph U))) (.busy C s (some (.graph Z)))
  | leave (C : Rim Half) (s : Seat) {Z : Annals s.Ω} {H : Figure ℕ} : (wl = true → Plain Z) →
      H.Iso (.read (s.xs ++ s.ys) Z) → Draw wl (.leave C.place) (.busy C s (some (.graph Z)))
        (.rest (C.load (.done (s.L ++ s.M) H)))

/-- Moves that pass the two local checks. -/
def Admit (wl : Bool) (l : Sign Place) (x y : Stage) : Prop := (∃ f, Move wl f l x y) ∧ y.vital
def Allow (wl : Bool) (l : Sign Place) (g g' : Sketch) : Prop := Draw wl l g g' ∧ g'.lively

/-- Every move is one typed step of G8e with the same flag, or one merge
of LK*W, or it changes only control data and leaves the derivation as it
is. -/
theorem Move.erase {x y : Stage} (m : Move wl f l x y) (t : x.Proves K) : y.Proves K ∧
    (Gentzen.Step f K x.code y.code ∨ (f = false ∧ wl = true ∧ Trim K x.code y.code) ∨
      (f = false ∧ x.code = y.code)) := by
  cases m with
  | eqn C e =>
    obtain ⟨N,a,c⟩ := C.split t
    obtain rfl := typed_unique e.src.admitCuts a
    exact ⟨c.typed e.dst.admitCuts,.inl (c.step (.eqn e))⟩
  | enter C ha hb =>
    obtain ⟨N,a,c⟩ := C.split t
    obtain rfl := typed_unique (.cut _ trivial ha.admitCuts hb.admitCuts) a
    exact ⟨⟨c,.cut ha hb⟩,.inr (.inr ⟨rfl,rfl⟩)⟩
  | work C A L M g =>
    refine ⟨⟨t.1,g.fine t.2⟩,?_⟩
    rcases g.implements t.2 with s|⟨u,e⟩
    · exact .inl (t.1.step s)
    · exact .inr (.inr ⟨u,congrArg C.fill e.symm⟩)
  | read C A w => exact ⟨⟨t.1,w⟩,.inr (.inr ⟨rfl,rfl⟩)⟩
  | tidy C A e => exact ⟨⟨t.1,e.dst⟩,.inl (t.1.step (.eqn e))⟩
  | merge C A g e c => exact ⟨⟨t.1,(e.clean.mp c).free⟩,.inr (.inl ⟨rfl,g,t.1.trim e⟩)⟩
  | leave C A => exact ⟨t.1.typed t.2.admitCuts,.inr (.inr ⟨rfl,rfl⟩)⟩

/-- One truth axiom fewer in the graph is one merge of the derivation. -/
lemma lift_drop {Γ : ASeq} {zs : List Addr} {N : Seq} (o : Boundary Γ zs N) (w : Free p N)
    {U Z : Annals Γ} (h : Shows (o.print w) U) (d : Drop U Z) : ∃ (a b : Code) (hb : Free b N),
      Convert N p a ∧ Trim N a b ∧ Clean a N ∧ Shows (o.print hb) Z := by
  obtain ⟨r,⟨xs,K,c,e,v,hc,he,x,t,y⟩,k⟩ := h.lift d
  obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm
    ((List.perm_ext_iff_of_nodup v.enum.1 o.enum.1).mpr
      fun z => (v.enum.2 z).trans (o.enum.2 z).symm)
  obtain rfl := (boundary_act v s).unique o
  have f : Clean (.ex s c) (s.act K) := ⟨_,hc.choose_spec.ex s⟩
  have g : Free (.ex s e) (s.act K) := .ex s he.free
  refine ⟨_,_,g,convert_of o w f.free ?_,.under (.ex s) t,f,?_⟩
  · rw [print_ex v hc.free f.free rfl]
    exact x
  · rw [print_ex v he.free g rfl]
    exact k.change y.symm

/-! ## The relation -/

inductive Meet (K : Seq) : Stage → Sketch → Prop
  | rest {h : Half} {p : Code} : LK p K → h.Suits p → Meet K (.rest p) (.rest h)
  | busy {C : Rim Code} {C' : Rim Half} {s : Seat} {c : Ctl} {x : Option Box} : C'.Fit C →
      Nest (s.L ++ s.M) K C.fill → Fine c s.L s.M → Faces s c x →
      Meet K (.busy C s.A s.L s.M c) (.busy C' s x)
  | settle {C : Rim Code} {C' : Rim Half} {s : Seat} {r : Code} {U : Annals s.Ω} : C'.Fit C →
      Nest (s.L ++ s.M) K C.fill → (w : Free r (s.L ++ s.M)) → Shows (s.out.print w) U →
      Meet K (.settle C s.A s.L s.M r) (.busy C' s (some (.graph U)))

variable {x y : Stage} {g g' : Sketch}

theorem meet_start (t : LK p K) : Meet K (.rest p) (.rest (Half.start p)) :=
  .rest t (Half.suits_start p)

lemma Meet.proves (m : Meet K x g) : x.Proves K := by
  cases m with
  | rest t => exact t
  | busy _ c f => exact ⟨c,f⟩
  | settle _ c w => exact ⟨c,w⟩

lemma Meet.vital (m : Meet K x g) : x.vital := by
  cases m with
  | rest => trivial
  | busy _ _ _ i => exact i.vital
  | settle => trivial

lemma Meet.lively (m : Meet K x g) : g.lively := by
  cases m with
  | rest => trivial
  | busy _ _ _ i => exact i.alive
  | settle => trivial

/-- Related states have the same conclusion and the same active cut. -/
theorem Meet.same_cut {C : Rim Code} {C' : Rim Half} {s : Seat} {z : Option Box}
    (m : Meet K (.busy C A L M c) (.busy C' s z)) :
    C'.place = C.place ∧ s.A = A ∧ s.L = L ∧ s.M = M := by
  cases m with | busy e => exact ⟨e.place,rfl,rfl,rfl⟩

/-- An addressed copy of two graphs. -/
lemma some_seat (ha : Free a (A::L)) (hb : Free b (A.dual::M)) : ∃ s : Seat, s.A = A ∧ s.L = L ∧
    s.M = M ∧ s.Prints a b := by
  obtain ⟨i,j,xs,ys,Γ,Δ,Ω,f,u,v,o⟩ := some_frame A L M
  exact ⟨⟨⟨Γ,(u.print ha).cp,⟨u.inc,finite_of_enum u.enum⟩,(u.print ha).joins⟩,
    ⟨Δ,(v.print hb).cp,⟨v.inc,finite_of_enum v.enum⟩,(v.print hb).joins⟩,Ω,i,j,A,xs,ys,L,M,f,u,v,o⟩,
    rfl,rfl,rfl,ha,hb,iso_refl _,iso_refl _⟩

lemma touches (C : Rim Half) (s : Seat) {o o' : Option Box} (t : Hush (Touch s) o o') :
    Hush (Allow wl) (.busy C s o) (.busy C s o') := by
  induction t with
  | refl => exact .refl
  | tail _ e i => exact i.tail (show Allow _ _ _ _ from ⟨.work C s e.1,e.2⟩)

lemma plays (C : Rim Code) (A : Formula) (L M : Seq) (t : Hush (Play A) c c') :
    Hush (Admit wl) (.busy C A L M c) (.busy C A L M c') := by
  induction t with
  | refl => exact .refl
  | tail _ e i =>
    obtain ⟨_,q,e,v⟩ := e
    exact i.tail (show Admit _ _ _ _ from ⟨⟨_,by rw [q]; exact .work C A L M e⟩,v⟩)

/-- **One move of the derivation.** The graph answers with a move of the
same name after silent moves, or does nothing if nothing is visible. -/
theorem Meet.forward (m : Meet K x g) (e : Admit wl l x y) :
    ∃ g', Follow (Allow wl) l g g' ∧ Meet K y g' := by
  have w := m.proves
  obtain ⟨⟨_,e⟩,ok⟩ := e
  have w' := (e.erase w).1
  cases e with
  | eqn C e =>
    cases m with
    | rest t s => exact ⟨_,.idle _,.rest w' (s.equate C t e)⟩
  | enter C ha hb =>
    cases m with
    | rest t z =>
      obtain ⟨C',h₁,h₂,rfl,e,u,v⟩ := C.find_half z
      obtain ⟨s,rfl,rfl,rfl,o⟩ := some_seat ha hb
      have r₁ := u.reads ha ((shown_iff s.left ha).mpr o.first)
      have r₂ := v.reads hb ((shown_iff s.right hb).mpr o.second)
      have d : Draw wl (.enter C.place) _ _ := e.place ▸ Draw.enter C' s r₁ r₂
      exact ⟨_,.move .refl ⟨d,trivial⟩,.busy e w'.1 w'.2 (.aim o)⟩
  | work C A L M go =>
    cases m with
    | busy e c f i =>
      obtain ⟨z,t,i⟩ := i.forward go ok
      refine ⟨_,?_,.busy e c w'.2 i⟩
      generalize seen _ _ = l at t
      cases t with
      | idle => exact .idle _
      | move q t => exact .move (touches _ _ q) ⟨.work _ _ t.1,t.2⟩
  | read C A u =>
    cases m with
    | busy e c f i =>
      obtain ⟨o,q,_,U,z,j⟩ := i.exit u
      have d : Draw wl (.read C.place) _ _ := e.place ▸ Draw.read _ _ z
      exact ⟨_,.move (touches _ _ q) ⟨d,trivial⟩,.settle e c u j⟩
  | tidy C A u =>
    cases m with
    | @settle _ _ s _ _ e c _ j =>
      exact ⟨_,.idle _,.settle e c u.dst (j.change (u.path s.out))⟩
  | merge C A g u k =>
    cases m with
    | @settle _ _ s _ _ e c _ j =>
      obtain ⟨Z,d,j⟩ := j.merge ⟨_,_,_,_,s.out,k,u.clean.mp k,.refl _,u,.refl _⟩
      exact ⟨_,.move .refl ⟨.merge _ _ g d,trivial⟩,.settle e c _ j⟩
  | leave C A u =>
    cases m with
    | @settle _ _ s _ U e c v j =>
      have d : Draw wl (.leave C.place) (.busy _ s (some (.graph U))) _ := e.place ▸
        Draw.leave _ _ (fun h => j.plain ((strict_iff s.out v).mpr (u h))) (.refl _)
      exact ⟨_,.move .refl ⟨d,trivial⟩,.rest w' (e.fill (.free (.done (.refl _)) v
        ((shown_iff s.out v).mpr (shows_iff.mp j))))⟩

/-- **One move of the graph.** The derivation answers with a move of the
same name after silent moves, or does nothing if nothing is visible. No
hypothesis on the order of the cuts is needed. -/
theorem Meet.reflect (m : Meet K x g) (e : Allow wl l g g') :
    ∃ y, Follow (Admit wl) l x y ∧ Meet K y g' := by
  obtain ⟨e,ok⟩ := e
  cases e with
  | enter C' s r₁ r₂ =>
    cases m with
    | rest t f =>
      obtain ⟨C,a,b,rfl,e,u,v⟩ := C'.find_code f
      obtain ⟨ha,o₁⟩ := u.shown r₁
      obtain ⟨hb,o₂⟩ := v.shown r₂
      have o : s.Prints a b := ⟨ha,hb,(shown_iff s.left ha).mp o₁,(shown_iff s.right hb).mp o₂⟩
      have mv := Move.enter (wl:=wl) C ha hb
      have w := (mv.erase (show Stage.Proves K (.rest _) from t)).1
      rw [e.place]
      exact ⟨_,.move .refl ⟨⟨_,mv⟩,fun _ => trivial⟩,.busy e w.1 w.2 (.aim o)⟩
  | work C' s t =>
    cases m with
    | @busy C _ _ _ _ e c f i =>
      obtain ⟨c',t,i⟩ := i.reflect ⟨t,ok⟩
      cases t with
      | idle => exact ⟨_,.idle _,.busy e c f i⟩
      | move q t =>
        have f' := Seat.Play.fine t (Seat.hush_fine q f)
        obtain ⟨_,rfl,go,v⟩ := t
        exact ⟨_,.move (plays C _ _ _ q) ⟨⟨_,.work C _ _ _ go⟩,v⟩,.busy e c f' i⟩
    | settle => cases t
  | read C' s z =>
    cases m with
    | @busy C _ _ _ _ e c f i =>
      obtain ⟨p,w,q,_,o⟩ := i.back z f
      rw [e.place]
      exact ⟨_,.move (plays C _ _ _ q) ⟨⟨_,.read C s.A w⟩,trivial⟩,.settle e c w o⟩
    | settle => exact (Stepwise.readout_graph z).elim
  | merge C' s g d =>
    cases m with
    | busy _ _ _ i => cases i
    | @settle C _ _ _ _ e c w j =>
      obtain ⟨a,b,v,x,t,k,j⟩ := lift_drop s.out w j d
      exact ⟨_,.move (.single ⟨⟨_,.tidy C s.A x⟩,trivial⟩) ⟨⟨_,.merge C s.A g t k⟩,trivial⟩,
        .settle e c v j⟩
  | @leave C' s U _ g j =>
    cases m with
    | busy _ _ _ i => cases i
    | @settle C _ _ _ _ e c w i =>
      rw [e.place]
      obtain ⟨b,v,x,y,k⟩ : ∃ b, ∃ v : Free b (s.L ++ s.M), Convert (s.L ++ s.M) _ b ∧
          (wl = true → Slim False b (s.L ++ s.M)) ∧ Shows (s.out.print v) U := by
        obtain ⟨r',x,y,k⟩ := i.strict g
        cases wl with
        | false => exact ⟨_,w,.refl w,fun h => (by cases h),i⟩
        | true =>
          obtain ⟨b,h,z⟩ := slim_paper (y rfl) s.out
          exact ⟨b,h.judges,convert_of s.out w h.judges (x.trans z),fun _ => h,k.change z⟩
      exact ⟨_,.move (.single ⟨⟨_,.tidy C s.A x⟩,trivial⟩) ⟨⟨_,.leave C s.A y⟩,trivial⟩,
        .rest (c.typed v.admitCuts) (e.fill (.free (.done (.refl _)) v
          (((shown_iff s.out v).mpr (shows_iff.mp k)).map j.symm)))⟩

end PWS.LKStar.Units.Structural.Derivation
