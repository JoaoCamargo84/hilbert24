import ProofsWithoutSyntax.LKStarDerivationUnitValue

/-! # The graph evaluation along a schedule, with units

A state of this evaluation is a derivation in which every subproof that
ended in an evaluated cut has been replaced by a graph. One step takes a
cut whose two premises contain no other cut, reads the two premise graphs
and writes one graph of the cut in its place. The definition mentions no
cut-free derivation.

At every boundary between two phases these states correspond to the
derivations that the strategic runs reach with the same schedule. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)

variable {A B C D : Formula} {F F' G G' H H' : Figure ℕ} {L M N : Seq} {p p' q q' r s : Code}
  {σ τ : List Place} {π ρ : Place} {w : Bool}

inductive Half
  | done (L : Seq) (F : Figure ℕ)
  | one
  | ax (a : ℕ)
  | ex (s : Shuffle) (h : Half)
  | wk (A : Formula) (h : Half)
  | par (h : Half)
  | ctr (h : Half)
  | tensor (n : ℕ) (h k : Half)
  | mix (n : ℕ) (h k : Half)
  | cut (A : Formula) (h k : Half)

namespace Half

variable {h h' k k' o : Half}

/-- Nothing has been evaluated yet. -/
def start : Code → Half
  | .one => .one
  | .ax a => .ax a
  | .ex s p => .ex s (start p)
  | .wk A p => .wk A (start p)
  | .par p => .par (start p)
  | .ctr p => .ctr (start p)
  | .tensor n p q => .tensor n (start p) (start q)
  | .mix n p q => .mix n (start p) (start q)
  | .cut A p q => .cut A (start p) (start q)

/-- The graph of a state without cuts. -/
inductive Reads : Half → Seq → Figure ℕ → Prop
  | done {L : Seq} {F H : Figure ℕ} : F.Iso H → Reads (.done L F) L H
  | one {H : Figure ℕ} : Figure.dot.Iso H → Reads .one [top] H
  | ax (a : ℕ) {H : Figure ℕ} : Figure.link.Iso H → Reads (.ax a) [lit a false,lit a true] H
  | ex (s : Shuffle) {h : Half} {L : Seq} {F H : Figure ℕ} : Reads h L F →
      (F.move (moved s L.length)).Iso H → Reads (.ex s h) (s.act L) H
  | wk (A : Formula) {h : Half} {L : Seq} {F H : Figure ℕ} : Reads h L F →
      (F.move (shift 1)).Iso H → Reads (.wk A h) (A::L) H
  | par {A B : Formula} {h : Half} {L : Seq} {F H : Figure ℕ} : Reads h (A::B::L) F →
      (F.move pair).Iso H → Reads (.par h) (disj A B::L) H
  | ctr {A : Formula} {h : Half} {L : Seq} {F H : Figure ℕ} : Reads h (A::A::L) F →
      (F.move fold).Iso H → Reads (.ctr h) (A::L) H
  | mix {h k : Half} {L M : Seq} {F G H : Figure ℕ} : Reads h L F → Reads k M G →
      (F.mix L.length G).Iso H → Reads (.mix L.length h k) (L ++ M) H
  | tensor {A B : Formula} {h k : Half} {L M : Seq} {F G H : Figure ℕ} :
      Reads h (A::L) F → Reads k (B::M) G →
      ((F.fuse L.length G).core (conj A B::(L ++ M))).Iso H →
      Reads (.tensor L.length h k) (conj A B::(L ++ M)) H

/-- Evaluate one cut. Its place is given by the turns at the rules with
two premises, as for derivations. -/
inductive Act (w : Bool) : Place → Half → Half → Prop
  | here {A : Formula} {L M : Seq} {h k : Half} {F G H : Figure ℕ} :
      Reads h (A::L) F → Reads k (A.dual::M) G → CutFigure w A L M F G H →
      Act w [] (.cut A h k) (.done (L ++ M) H)
  | ex (s : Shuffle) {π : Place} {h k : Half} : Act w π h k → Act w π (.ex s h) (.ex s k)
  | wk (A : Formula) {π : Place} {h k : Half} : Act w π h k → Act w π (.wk A h) (.wk A k)
  | par {π : Place} {h k : Half} : Act w π h k → Act w π (.par h) (.par k)
  | ctr {π : Place} {h k : Half} : Act w π h k → Act w π (.ctr h) (.ctr k)
  | mixL {n : ℕ} {π : Place} {h k o : Half} : Act w π h k → Act w (false::π) (.mix n h o) (.mix n k o)
  | mixR {n : ℕ} {π : Place} {h k o : Half} : Act w π h k → Act w (true::π) (.mix n o h) (.mix n o k)
  | tensorL {n : ℕ} {π : Place} {h k o : Half} :
      Act w π h k → Act w (false::π) (.tensor n h o) (.tensor n k o)
  | tensorR {n : ℕ} {π : Place} {h k o : Half} :
      Act w π h k → Act w (true::π) (.tensor n o h) (.tensor n o k)
  | cutL {A : Formula} {π : Place} {h k o : Half} :
      Act w π h k → Act w (false::π) (.cut A h o) (.cut A k o)
  | cutR {A : Formula} {π : Place} {h k o : Half} :
      Act w π h k → Act w (true::π) (.cut A o h) (.cut A o k)

inductive Run (w : Bool) : Half → List Place → Half → Prop
  | nil {h : Half} : Run w h [] h
  | cons {h k o : Half} {π : Place} {σ : List Place} : Act w π h k → Run w k σ o → Run w h (π::σ) o

/-! ## The comparison with derivations -/

/-- A state and a derivation of the same shape. Where the state has a
graph the derivation has a cut-free proof with this figure. -/
inductive Fits : Half → Code → Prop
  | done {L : Seq} {F : Figure ℕ} {p : Code} : Free p L → Shown p F → Fits (.done L F) p
  | one : Fits .one .one
  | ax (a : ℕ) : Fits (.ax a) (.ax a)
  | ex (s : Shuffle) {h : Half} {p : Code} : Fits h p → Fits (.ex s h) (.ex s p)
  | wk (A : Formula) {h : Half} {p : Code} : Fits h p → Fits (.wk A h) (.wk A p)
  | par {h : Half} {p : Code} : Fits h p → Fits (.par h) (.par p)
  | ctr {h : Half} {p : Code} : Fits h p → Fits (.ctr h) (.ctr p)
  | tensor {n : ℕ} {h k : Half} {p q : Code} :
      Fits h p → Fits k q → Fits (.tensor n h k) (.tensor n p q)
  | mix {n : ℕ} {h k : Half} {p q : Code} : Fits h p → Fits k q → Fits (.mix n h k) (.mix n p q)
  | cut {A : Formula} {h k : Half} {p q : Code} :
      Fits h p → Fits k q → Fits (.cut A h k) (.cut A p q)

lemma fits_start (p : Code) : Fits (start p) p := by
  induction p with
  | one => exact .one
  | ax a => exact .ax a
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | tensor _ _ _ i j => exact .tensor i j
  | mix _ _ _ i j => exact .mix i j
  | cut _ _ _ i j => exact .cut i j

theorem Reads.shown (r : Reads h L F) (f : Fits h p) : Free p L ∧ Shown p F := by
  induction r generalizing p with
  | done e => cases f with | done t s => exact ⟨t,s.map e⟩
  | one e => cases f; exact ⟨.one,shown_one.map e⟩
  | ax a e => cases f; exact ⟨.ax a,(shown_ax a).map e⟩
  | ex s _ e i => cases f with | ex _ f => exact ⟨.ex s (i f).1,((i f).2.ex (i f).1 s).map e⟩
  | wk A _ e i => cases f with | wk _ f => exact ⟨.wk A (i f).1,((i f).2.wk A).map e⟩
  | par _ e i => cases f with | par f => exact ⟨.par (i f).1,((i f).2.par (i f).1).map e⟩
  | ctr _ e i => cases f with | ctr f => exact ⟨.ctr (i f).1,((i f).2.ctr (i f).1).map e⟩
  | mix _ _ e i j =>
    cases f with
    | mix f g => exact ⟨.mix (i f).1 (j g).1,((i f).2.mix (j g).2 (i f).1).map e⟩
  | tensor _ _ e i j =>
    cases f with
    | tensor f g =>
      exact ⟨.tensor (i f).1 (j g).1,((i f).2.tensor (j g).2 (i f).1 (j g).1).map e⟩

theorem Fits.reads (f : Fits h p) (t : Free p L) (s : Shown p F) : Reads h L F := by
  induction f generalizing L F with
  | done t' s' => obtain rfl := typed_unique t t'; exact .done (s'.unique s)
  | one => cases t; exact .one (shown_one.unique s)
  | ax a => cases t; exact .ax a ((shown_ax a).unique s)
  | ex o _ i =>
    cases t with | ex _ t =>
    obtain ⟨_,e⟩ := shown_total t
    exact .ex o (i t e) ((e.ex t o).unique s)
  | wk A _ i =>
    cases t with | wk _ t =>
    obtain ⟨_,e⟩ := shown_total t
    exact .wk A (i t e) ((e.wk A).unique s)
  | par _ i =>
    cases t with | par t =>
    obtain ⟨_,e⟩ := shown_total t
    exact .par (i t e) ((e.par t).unique s)
  | ctr _ i =>
    cases t with | ctr t =>
    obtain ⟨_,e⟩ := shown_total t
    exact .ctr (i t e) ((e.ctr t).unique s)
  | mix _ _ i j =>
    cases t with | mix t u =>
    obtain ⟨_,e⟩ := shown_total t
    obtain ⟨_,g⟩ := shown_total u
    exact .mix (i t e) (j u g) ((e.mix g t).unique s)
  | tensor _ _ i j =>
    cases t with | tensor t u =>
    obtain ⟨_,e⟩ := shown_total t
    obtain ⟨_,g⟩ := shown_total u
    exact .tensor (i t e) (j u g) ((e.tensor g t u).unique s)
  | cut => cases t with | cut _ b => cases b

/-- A graph step is matched by a completed phase at the same cut. -/
theorem Act.lift (a : Act w π h k) (f : Fits h p) :
    ∃ q, Derivation.Act w π p q ∧ Fits k q := by
  induction a generalizing p with
  | here x y c =>
    cases f with | cut f g =>
    obtain ⟨t,s⟩ := x.shown f
    obtain ⟨u,w⟩ := y.shown g
    obtain ⟨r,d,e⟩ := (cut_shown t u s w).mp c
    exact ⟨r,.here d,.done d.free e⟩
  | ex s _ i => cases f with | ex _ f => obtain ⟨_,a,b⟩ := i f; exact ⟨_,a.ex s,b.ex s⟩
  | wk A _ i => cases f with | wk _ f => obtain ⟨_,a,b⟩ := i f; exact ⟨_,a.wk A,b.wk A⟩
  | par _ i => cases f with | par f => obtain ⟨_,a,b⟩ := i f; exact ⟨_,a.par,b.par⟩
  | ctr _ i => cases f with | ctr f => obtain ⟨_,a,b⟩ := i f; exact ⟨_,a.ctr,b.ctr⟩
  | mixL _ i => cases f with | mix f g => obtain ⟨_,a,b⟩ := i f; exact ⟨_,a.mixL,b.mix g⟩
  | mixR _ i => cases f with | mix f g => obtain ⟨_,a,b⟩ := i g; exact ⟨_,a.mixR,f.mix b⟩
  | tensorL _ i => cases f with | tensor f g => obtain ⟨_,a,b⟩ := i f; exact ⟨_,a.tensorL,b.tensor g⟩
  | tensorR _ i => cases f with | tensor f g => obtain ⟨_,a,b⟩ := i g; exact ⟨_,a.tensorR,f.tensor b⟩
  | cutL _ i => cases f with | cut f g => obtain ⟨_,a,b⟩ := i f; exact ⟨_,a.cutL,b.cut g⟩
  | cutR _ i => cases f with | cut f g => obtain ⟨_,a,b⟩ := i g; exact ⟨_,a.cutR,f.cut b⟩

lemma quiet (t : Free p L) (a : Derivation.Act w π p q) : False := by
  have m := a.ready.1
  rw [Judges.places t] at m
  cases m

/-- A completed phase is matched by a graph step at the same cut. -/
theorem project (a : Derivation.Act w π p q) (f : Fits h p) : ∃ k, Act w π h k ∧ Fits k q := by
  induction a generalizing h with
  | here c =>
    cases f with
    | done t => cases t with | cut _ b => cases b
    | cut f g =>
      obtain ⟨F,s⟩ := shown_total c.left
      obtain ⟨G,w⟩ := shown_total c.right
      obtain ⟨H,e⟩ := shown_total c.free
      exact ⟨_,.here (f.reads c.left s) (g.reads c.right w)
        ((cut_shown c.left c.right s w).mpr ⟨_,c,e⟩),.done c.free e⟩
  | ex s a i =>
    cases f with
    | done t => exact (quiet t (a.ex s)).elim
    | ex _ f => obtain ⟨_,b,c⟩ := i f; exact ⟨_,b.ex s,c.ex s⟩
  | wk A a i =>
    cases f with
    | done t => exact (quiet t (a.wk A)).elim
    | wk _ f => obtain ⟨_,b,c⟩ := i f; exact ⟨_,b.wk A,c.wk A⟩
  | par a i =>
    cases f with
    | done t => exact (quiet t a.par).elim
    | par f => obtain ⟨_,b,c⟩ := i f; exact ⟨_,b.par,c.par⟩
  | ctr a i =>
    cases f with
    | done t => exact (quiet t a.ctr).elim
    | ctr f => obtain ⟨_,b,c⟩ := i f; exact ⟨_,b.ctr,c.ctr⟩
  | mixL a i =>
    cases f with
    | done t => exact (quiet t a.mixL).elim
    | mix f g => obtain ⟨_,b,c⟩ := i f; exact ⟨_,b.mixL,c.mix g⟩
  | mixR a i =>
    cases f with
    | done t => exact (quiet t a.mixR).elim
    | mix f g => obtain ⟨_,b,c⟩ := i g; exact ⟨_,b.mixR,f.mix c⟩
  | tensorL a i =>
    cases f with
    | done t => exact (quiet t a.tensorL).elim
    | tensor f g => obtain ⟨_,b,c⟩ := i f; exact ⟨_,b.tensorL,c.tensor g⟩
  | tensorR a i =>
    cases f with
    | done t => exact (quiet t a.tensorR).elim
    | tensor f g => obtain ⟨_,b,c⟩ := i g; exact ⟨_,b.tensorR,f.tensor c⟩
  | cutL a i =>
    cases f with
    | done t => exact (quiet t a.cutL).elim
    | cut f g => obtain ⟨_,b,c⟩ := i f; exact ⟨_,b.cutL,c.cut g⟩
  | cutR a i =>
    cases f with
    | done t => exact (quiet t a.cutR).elim
    | cut f g => obtain ⟨_,b,c⟩ := i g; exact ⟨_,b.cutR,f.cut c⟩

theorem Run.lift (a : Run w h σ k) (f : Fits h p) : ∃ q, Program w p σ q ∧ Fits k q := by
  induction a generalizing p with
  | nil => exact ⟨p,.nil,f⟩
  | cons a _ i =>
    obtain ⟨_,b,g⟩ := a.lift f
    obtain ⟨q,c,g⟩ := i g
    exact ⟨q,.cons b c,g⟩

theorem project_run (a : Program w p σ q) (f : Fits h p) : ∃ k, Run w h σ k ∧ Fits k q := by
  induction a generalizing h with
  | nil => exact ⟨h,.nil,f⟩
  | cons a _ i =>
    obtain ⟨_,b,g⟩ := project a f
    obtain ⟨k,c,g⟩ := i g
    exact ⟨k,.cons b c,g⟩

end Half

/-! ## The evaluation of a pair (derivation, schedule) -/

/-- The graph results of p along σ. -/
def Follows (w : Bool) (p : Code) (σ : List Place) (L : Seq) (F : Figure ℕ) : Prop :=
  ∃ h, Half.Run w (.start p) σ h ∧ h.Reads L F

/-- **Both directions, for every list σ of cuts.** The graph evaluation
along σ ends with F exactly if a strategic run along σ ends in a cut-free
derivation with the figure F. -/
theorem follows_iff : Follows w p σ L F ↔ ∃ q, Program w p σ q ∧ Free q L ∧ Shown q F := by
  constructor
  · rintro ⟨h,a,r⟩
    obtain ⟨q,b,f⟩ := a.lift (Half.fits_start p)
    exact ⟨q,b,r.shown f⟩
  · rintro ⟨q,b,t,s⟩
    obtain ⟨h,a,f⟩ := Half.project_run b (Half.fits_start p)
    exact ⟨h,a,f.reads t s⟩

/-- The states after an initial part of a schedule correspond as well. -/
theorem boundaries : (∀ h, Half.Run w (.start p) σ h → ∃ q, Program w p σ q ∧ h.Fits q) ∧
    ∀ q, Program w p σ q → ∃ h, Half.Run w (.start p) σ h ∧ h.Fits q :=
  ⟨fun _ a => a.lift (Half.fits_start p),fun _ b => Half.project_run b (Half.fits_start p)⟩

/-- The evaluation along σ is defined exactly for the schedules of p, and
all schedules have the same results. -/
theorem follows_value (t : LK p L) :
    Follows w p σ L F ↔ Legal (places p) σ ∧ Value w p L F := by
  rw [follows_iff,value_iff t]
  constructor
  · rintro ⟨q,a,f,s⟩
    obtain ⟨l,n⟩ := (runs_iff t).mp ⟨a,f⟩
    exact ⟨l,q,n,s⟩
  · rintro ⟨l,q,n,s⟩
    obtain ⟨a,f⟩ := (runs_iff t).mpr ⟨l,n⟩
    exact ⟨q,a,f,s⟩

/-- **The correspondence over an addressed target.** -/
theorem scheduled_correspondence {Γ : PWS.LKStar.Units.Structural.Perm.ASeq}
    {zs : List PWS.LKStar.Units.Structural.Perm.Addr} (u : Boundary Γ zs L)
    {Z : PWS.LKStar.Units.Image.Annals Γ} : Follows w p σ L (.read zs Z) ↔
      ∃ (q : Code) (f : Free q L), Program w p σ q ∧ (u.print f).cp.toData.Iso Z.toData := by
  rw [follows_iff]
  constructor
  · rintro ⟨q,a,f,s⟩; exact ⟨q,f,a,(shown_iff u f).mp s⟩
  · rintro ⟨q,f,a,s⟩; exact ⟨q,a,f,(shown_iff u f).mpr s⟩

theorem follows_total (t : LK p L) (l : Legal (places p) σ) : ∃ F, Follows w p σ L F := by
  obtain ⟨F,v⟩ := value_total t
  exact ⟨F,(follows_value t).mpr ⟨l,v⟩⟩

end PWS.LKStar.Units.Structural.Derivation
