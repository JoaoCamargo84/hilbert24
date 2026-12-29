import ProofsWithoutSyntax.LKStarDerivationUnitSeat

/-! # Derivations with one hole, with units

A `Rim` is a derivation around one subproof. The side premises are codes
on the sequent side and evaluated derivations on the graph side. Any rule
can occur on the way to the hole. `Suits` compares a derivation with an
evaluated one, and unlike `Half.Fits` it allows ordinary equations in the
cut-free parts. -/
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
open PWS.LKStar.Units.Structural.Stepwise (Nest)

variable {A B : Formula} {F F' G G' H H' : Figure ℕ} {K L M N : Seq} {a b p p' q q' r : Code}
  {h h' k k' : Half} {π : Place} {w : Bool}

inductive Rim (α : Type*)
  | here
  | ex (s : Shuffle) (C : Rim α)
  | wk (A : Formula) (C : Rim α)
  | par (C : Rim α)
  | ctr (C : Rim α)
  | tensorL (n : ℕ) (C : Rim α) (q : α)
  | tensorR (n : ℕ) (p : α) (C : Rim α)
  | mixL (n : ℕ) (C : Rim α) (q : α)
  | mixR (n : ℕ) (p : α) (C : Rim α)
  | cutL (A : Formula) (C : Rim α) (q : α)
  | cutR (A : Formula) (p : α) (C : Rim α)

namespace Rim

/-- The turns at the rules with two premises. -/
def place {α : Type*} : Rim α → Place
  | .here => []
  | .ex _ C | .wk _ C | .par C | .ctr C => C.place
  | .tensorL _ C _ | .mixL _ C _ | .cutL _ C _ => false::C.place
  | .tensorR _ _ C | .mixR _ _ C | .cutR _ _ C => true::C.place

def fill : Rim Code → Code → Code
  | .here,t => t
  | .ex s C,t => .ex s (C.fill t)
  | .wk A C,t => .wk A (C.fill t)
  | .par C,t => .par (C.fill t)
  | .ctr C,t => .ctr (C.fill t)
  | .tensorL n C q,t => .tensor n (C.fill t) q
  | .tensorR n p C,t => .tensor n p (C.fill t)
  | .mixL n C q,t => .mix n (C.fill t) q
  | .mixR n p C,t => .mix n p (C.fill t)
  | .cutL A C q,t => .cut A (C.fill t) q
  | .cutR A p C,t => .cut A p (C.fill t)

def load : Rim Half → Half → Half
  | .here,t => t
  | .ex s C,t => .ex s (C.load t)
  | .wk A C,t => .wk A (C.load t)
  | .par C,t => .par (C.load t)
  | .ctr C,t => .ctr (C.load t)
  | .tensorL n C q,t => .tensor n (C.load t) q
  | .tensorR n p C,t => .tensor n p (C.load t)
  | .mixL n C q,t => .mix n (C.load t) q
  | .mixR n p C,t => .mix n p (C.load t)
  | .cutL A C q,t => .cut A (C.load t) q
  | .cutR A p C,t => .cut A p (C.load t)

variable {C : Rim Code} {C' : Rim Half}

/-- A typed derivation gives a type to its hole. -/
theorem split (C : Rim Code) (t : LK (C.fill p) K) :
    ∃ N, LK p N ∧ Nest N K C.fill := by
  induction C generalizing K with
  | here => exact ⟨_,t,.nil⟩
  | ex s C i => cases t with | ex _ t => obtain ⟨N,a,c⟩ := i t; exact ⟨N,a,c.snoc (.ex s)⟩
  | wk A C i => cases t with | wk _ t => obtain ⟨N,a,c⟩ := i t; exact ⟨N,a,c.snoc (.wk A)⟩
  | par C i => cases t with | par t => obtain ⟨N,a,c⟩ := i t; exact ⟨N,a,c.snoc .par⟩
  | ctr C i => cases t with | ctr t => obtain ⟨N,a,c⟩ := i t; exact ⟨N,a,c.snoc .ctr⟩
  | tensorL n C q i =>
    cases t with | tensor t u => obtain ⟨N,a,c⟩ := i t; exact ⟨N,a,c.snoc (.tensorL u)⟩
  | tensorR n p C i =>
    cases t with | tensor t u => obtain ⟨N,a,c⟩ := i u; exact ⟨N,a,c.snoc (.tensorR t)⟩
  | mixL n C q i =>
    cases t with | mix t u => obtain ⟨N,a,c⟩ := i t; exact ⟨N,a,c.snoc (.mixL u)⟩
  | mixR n p C i =>
    cases t with | mix t u => obtain ⟨N,a,c⟩ := i u; exact ⟨N,a,c.snoc (.mixR t)⟩
  | cutL A C q i =>
    cases t with | cut _ _ t u => obtain ⟨N,a,c⟩ := i t; exact ⟨N,a,c.snoc (.cutL u)⟩
  | cutR A p C i =>
    cases t with | cut _ _ t u => obtain ⟨N,a,c⟩ := i u; exact ⟨N,a,c.snoc (.cutR t)⟩

lemma fill_cuts (C : Rim Code) (p q : Code) :
    (C.fill p).cuts + q.cuts = (C.fill q).cuts + p.cuts := by
  induction C with
  | here => exact Nat.add_comm ..
  | _ => simp only [fill,Code.cuts]; omega

/-- A completed phase replaces one subproof. -/
theorem act (C : Rim Code) {s : Place} (a : Act w s p q) : Act w (C.place ++ s) (C.fill p) (C.fill q) := by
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

end Rim

/-- The context of a completed phase, with its place. -/
theorem Act.rim (a : Act w π p q) : ∃ (C : Rim Code) (A : Formula) (L M : Seq) (u v r : Code),
    C.place = π ∧ p = C.fill (.cut A u v) ∧ q = C.fill r ∧ Cutoff w A L M u v r := by
  induction a with
  | here c => exact ⟨.here,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | ex s _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.ex s C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | wk A _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.wk A C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | par _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.par C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | ctr _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.ctr C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | tensorL _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.tensorL _ C _,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | tensorR _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.tensorR _ _ C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | mixL _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.mixL _ C _,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | mixR _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.mixR _ _ C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | cutL _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.cutL _ C _,_,_,_,_,_,_,rfl,rfl,rfl,c⟩
  | cutR _ i =>
    obtain ⟨C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩ := i; exact ⟨.cutR _ _ C,_,_,_,_,_,_,rfl,rfl,rfl,c⟩

/-! ## The value of an evaluated derivation -/

namespace Half

lemma Reads.map (r : Reads h L F) (e : F.Iso G) : Reads h L G := by
  cases r with
  | done k => exact .done (k.trans e)
  | one k => exact .one (k.trans e)
  | ax a k => exact .ax a (k.trans e)
  | ex s r k => exact .ex s r (k.trans e)
  | wk A r k => exact .wk A r (k.trans e)
  | par r k => exact .par r (k.trans e)
  | ctr r k => exact .ctr r (k.trans e)
  | mix r s k => exact .mix r s (k.trans e)
  | tensor r s k => exact .tensor r s (k.trans e)

/-- A state without cuts has one sequent and one graph. -/
theorem Reads.unique (r : Reads h L F) (s : Reads h M G) : L = M ∧ F.Iso G := by
  induction r generalizing M G with
  | done e => cases s with | done k => exact ⟨rfl,e.symm.trans k⟩
  | one e => cases s with | one k => exact ⟨rfl,e.symm.trans k⟩
  | ax a e => cases s with | ax _ k => exact ⟨rfl,e.symm.trans k⟩
  | ex s _ e i =>
    cases s with | ex _ r k =>
    obtain ⟨rfl,j⟩ := i r
    exact ⟨rfl,e.symm.trans ((j.move _).trans k)⟩
  | wk A _ e i =>
    cases s with | wk _ r k =>
    obtain ⟨rfl,j⟩ := i r
    exact ⟨rfl,e.symm.trans ((j.move _).trans k)⟩
  | par _ e i =>
    cases s with | par r k =>
    obtain ⟨u,j⟩ := i r
    simp only [List.cons.injEq] at u
    obtain ⟨rfl,rfl,rfl⟩ := u
    exact ⟨rfl,e.symm.trans ((j.move _).trans k)⟩
  | ctr _ e i =>
    cases s with | ctr r k =>
    obtain ⟨u,j⟩ := i r
    simp only [List.cons.injEq] at u
    obtain ⟨rfl,_,rfl⟩ := u
    exact ⟨rfl,e.symm.trans ((j.move _).trans k)⟩
  | mix _ _ e i i' =>
    generalize u : Half.mix _ _ _ = o at s
    cases s with
    | mix r r' k =>
      obtain ⟨n,rfl,rfl⟩ := Half.mix.inj u
      obtain ⟨rfl,j⟩ := i r
      obtain ⟨rfl,j'⟩ := i' r'
      exact ⟨rfl,e.symm.trans ((j.mix j' _).trans k)⟩
    | _ => cases u
  | tensor _ _ e i i' =>
    generalize u : Half.tensor _ _ _ = o at s
    cases s with
    | tensor r r' k =>
      obtain ⟨n,rfl,rfl⟩ := Half.tensor.inj u
      obtain ⟨w,j⟩ := i r
      obtain ⟨w',j'⟩ := i' r'
      obtain ⟨rfl,rfl⟩ := List.cons.inj w
      obtain ⟨rfl,rfl⟩ := List.cons.inj w'
      exact ⟨rfl,e.symm.trans (((j.fuse j' _).core _).trans k)⟩
    | _ => cases u

/-! ## Comparison up to equations -/

/-- As `Fits`, but a part without cuts only has to have the same graph.
So this relation does not see an equation. -/
inductive Suits : Half → Code → Prop
  | free {h : Half} {p : Code} {L : Seq} {F : Figure ℕ} :
      Reads h L F → Free p L → Shown p F → Suits h p
  | ex (s : Shuffle) {h : Half} {p : Code} : Suits h p → Suits (.ex s h) (.ex s p)
  | wk (A : Formula) {h : Half} {p : Code} : Suits h p → Suits (.wk A h) (.wk A p)
  | par {h : Half} {p : Code} : Suits h p → Suits (.par h) (.par p)
  | ctr {h : Half} {p : Code} : Suits h p → Suits (.ctr h) (.ctr p)
  | tensor {n : ℕ} {h k : Half} {p q : Code} :
      Suits h p → Suits k q → Suits (.tensor n h k) (.tensor n p q)
  | mix {n : ℕ} {h k : Half} {p q : Code} :
      Suits h p → Suits k q → Suits (.mix n h k) (.mix n p q)
  | cut {A : Formula} {h k : Half} {p q : Code} :
      Suits h p → Suits k q → Suits (.cut A h k) (.cut A p q)

lemma Fits.suits (f : Fits h p) : Suits h p := by
  induction f with
  | done t s => exact .free (.done (.refl _)) t s
  | one => exact .free (.one (.refl _)) .one shown_one
  | ax a => exact .free (.ax a (.refl _)) (.ax a) (shown_ax a)
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut _ _ i j => exact .cut i j

lemma suits_start (p : Code) : Suits (start p) p := (fits_start p).suits

theorem Suits.shown (f : Suits h p) (r : Reads h L F) : Free p L ∧ Shown p F := by
  induction f generalizing L F with
  | free r' t s =>
    obtain ⟨rfl,e⟩ := r'.unique r
    exact ⟨t,s.map e⟩
  | ex s _ i => cases r with | ex _ r e => exact ⟨.ex s (i r).1,((i r).2.ex (i r).1 s).map e⟩
  | wk A _ i => cases r with | wk _ r e => exact ⟨.wk A (i r).1,((i r).2.wk A).map e⟩
  | par _ i => cases r with | par r e => exact ⟨.par (i r).1,((i r).2.par (i r).1).map e⟩
  | ctr _ i => cases r with | ctr r e => exact ⟨.ctr (i r).1,((i r).2.ctr (i r).1).map e⟩
  | mix _ _ i j =>
    cases r with
    | mix r s e => exact ⟨.mix (i r).1 (j s).1,((i r).2.mix (j s).2 (i r).1).map e⟩
  | tensor _ _ i j =>
    cases r with
    | tensor r s e =>
      exact ⟨.tensor (i r).1 (j s).1,((i r).2.tensor (j s).2 (i r).1 (j s).1).map e⟩
  | cut => cases r

theorem Suits.reads (f : Suits h p) (t : Free p L) (s : Shown p F) : Reads h L F := by
  induction f generalizing L F with
  | free r t' s' => obtain rfl := typed_unique t t'; exact r.map (s'.unique s)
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

/-- An equation inside the derivation is not seen. -/
theorem Suits.equate (C : Rim Code) (f : Suits h (C.fill p)) (t : LK (C.fill p) K)
    (e : Convert N p q) : Suits h (C.fill q) := by
  have key : ∀ (C : Rim Code) {L : Seq} {F : Figure ℕ}, Free (C.fill p) L → Shown (C.fill p) F →
      Free (C.fill q) L ∧ Shown (C.fill q) F := by
    intro C L F t s
    obtain ⟨N',a,c⟩ := C.split t.admitCuts
    obtain rfl := typed_unique e.src a
    have n := C.fill_cuts p q
    rw [e.src.zero,e.dst.zero,t.zero] at n
    have r := replace (w:=false) e c
    have g : Free (C.fill q) L := r.dst.free_iff.mpr (by omega)
    exact ⟨g,(value_free g).mp ((r.all F).mp ((value_free t).mpr s))⟩
  induction C generalizing h K with
  | here =>
    obtain ⟨F,s⟩ := shown_total e.src
    exact .free (f.reads e.src s) e.dst (((shown_equations e.src e.dst).mp e F).mp s)
  | ex s C i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.ex s C) t' s'; exact .free r g w
    | ex _ f => cases t with | ex _ t => exact .ex s (i f t)
  | wk A C i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.wk A C) t' s'; exact .free r g w
    | wk _ f => cases t with | wk _ t => exact .wk A (i f t)
  | par C i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.par C) t' s'; exact .free r g w
    | par f => cases t with | par t => exact .par (i f t)
  | ctr C i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.ctr C) t' s'; exact .free r g w
    | ctr f => cases t with | ctr t => exact .ctr (i f t)
  | tensorL n C o i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.tensorL n C o) t' s'; exact .free r g w
    | tensor f g => cases t with | tensor t _ => exact .tensor (i f t) g
  | tensorR n o C i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.tensorR n o C) t' s'; exact .free r g w
    | tensor f g => cases t with | tensor _ t => exact .tensor f (i g t)
  | mixL n C o i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.mixL n C o) t' s'; exact .free r g w
    | mix f g => cases t with | mix t _ => exact .mix (i f t) g
  | mixR n o C i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.mixR n o C) t' s'; exact .free r g w
    | mix f g => cases t with | mix _ t => exact .mix f (i g t)
  | cutL A C o i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.cutL A C o) t' s'; exact .free r g w
    | cut f g => cases t with | cut _ _ t _ => exact .cut (i f t) g
  | cutR A o C i =>
    cases f with
    | free r t' s' => obtain ⟨g,w⟩ := key (.cutR A o C) t' s'; exact .free r g w
    | cut f g => cases t with | cut _ _ _ t => exact .cut f (i g t)

end Half

end PWS.LKStar.Units.Structural.Derivation
