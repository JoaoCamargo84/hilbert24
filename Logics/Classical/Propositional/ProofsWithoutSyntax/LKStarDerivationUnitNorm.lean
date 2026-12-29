import ProofsWithoutSyntax.LKStarDerivationUnitSchedule

/-! # The results of a derivation do not depend on its schedule

`Norm w p q` says that q is obtained by evaluating the rules of p from the
top, with one completed phase at each cut. There is no schedule in this
relation. The complete runs with any one schedule reach exactly these q. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)

variable {A B : Formula} {L M K : Seq} {p q r s : Code} {π ρ : Place} {σ τ S : List Place}
  {w : Bool}

inductive Norm (w : Bool) : Code → Code → Prop
  | one : Norm w .one .one
  | ax (a : ℕ) : Norm w (.ax a) (.ax a)
  | ex (s : Shuffle) {p q : Code} : Norm w p q → Norm w (.ex s p) (.ex s q)
  | wk (A : Formula) {p q : Code} : Norm w p q → Norm w (.wk A p) (.wk A q)
  | par {p q : Code} : Norm w p q → Norm w (.par p) (.par q)
  | ctr {p q : Code} : Norm w p q → Norm w (.ctr p) (.ctr q)
  | mix {n : ℕ} {p q p' q' : Code} : Norm w p p' → Norm w q q' →
      Norm w (.mix n p q) (.mix n p' q')
  | tensor {n : ℕ} {p q p' q' : Code} : Norm w p p' → Norm w q q' →
      Norm w (.tensor n p q) (.tensor n p' q')
  | cut {A : Formula} {L M : Seq} {p q p' q' r : Code} : Norm w p p' → Norm w q q' →
      Cutoff w A L M p' q' r → Norm w (.cut A p q) r

theorem Norm.free (h : Norm w p q) (t : LK p L) : Free q L := by
  induction h generalizing L with
  | one => cases t; exact .one
  | ax => cases t; exact .ax _
  | ex s _ i => cases t with | ex _ t => exact .ex s (i t)
  | wk A _ i => cases t with | wk _ t => exact .wk A (i t)
  | par _ i => cases t with | par t => exact .par (i t)
  | ctr _ i => cases t with | ctr t => exact .ctr (i t)
  | mix _ _ i j => cases t with | mix t u => exact .mix (i t) (j u)
  | tensor _ _ i j => cases t with | tensor t u => exact .tensor (i t) (j u)
  | cut _ _ c i j =>
    cases t with
    | cut _ _ t u =>
      obtain ⟨-,e⟩ := List.cons.inj (typed_unique c.left (i t))
      obtain ⟨-,f⟩ := List.cons.inj (typed_unique c.right (j u))
      subst e; subst f
      exact c.free

theorem Norm.same (z : p.cuts = 0) : Norm w p p := by
  induction p with
  | one => exact .one
  | ax a => exact .ax a
  | ex s _ i => exact .ex s (i z)
  | wk A _ i => exact .wk A (i z)
  | par _ i => exact .par (i z)
  | ctr _ i => exact .ctr (i z)
  | mix _ _ _ i j => obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp z; exact .mix (i a) (j b)
  | tensor _ _ _ i j => obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp z; exact .tensor (i a) (j b)
  | cut => cases z

/-- A cut-free derivation is its own only result. -/
theorem Norm.idle (h : Norm w p q) (z : p.cuts = 0) : q = p := by
  induction h with
  | one | ax => rfl
  | ex s _ i => rw [i z]
  | wk A _ i => rw [i z]
  | par _ i => rw [i z]
  | ctr _ i => rw [i z]
  | mix _ _ i j => obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp z; rw [i a,j b]
  | tensor _ _ i j => obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp z; rw [i a,j b]
  | cut => cases z

/-- One phase first, then the evaluation of what remains. -/
theorem Act.norm (h : Act w π p q) (g : Norm w q r) : Norm w p r := by
  induction h generalizing r with
  | here c =>
    rw [g.idle c.free.zero]
    exact .cut (.same c.left.zero) (.same c.right.zero) c
  | ex s _ i => cases g with | ex _ g => exact .ex s (i g)
  | wk A _ i => cases g with | wk _ g => exact .wk A (i g)
  | par _ i => cases g with | par g => exact .par (i g)
  | ctr _ i => cases g with | ctr g => exact .ctr (i g)
  | mixL _ i => cases g with | mix g k => exact .mix (i g) k
  | mixR _ i => cases g with | mix g k => exact .mix g (i k)
  | tensorL _ i => cases g with | tensor g k => exact .tensor (i g) k
  | tensorR _ i => cases g with | tensor g k => exact .tensor g (i k)
  | cutL _ i => cases g with | cut g k c => exact .cut (i g) k c
  | cutR _ i => cases g with | cut g k c => exact .cut g (i k) c

/-- Any ready cut can be evaluated first, with the result that it has in
the given evaluation. -/
theorem Norm.first (h : Norm w p r) (g : Ready π p) : ∃ q, Act w π p q ∧ Norm w q r := by
  induction h generalizing π with
  | one | ax => cases g.1
  | ex s _ i => obtain ⟨_,a,b⟩ := i g; exact ⟨_,a.ex s,b.ex s⟩
  | wk A _ i => obtain ⟨_,a,b⟩ := i g; exact ⟨_,a.wk A,b.wk A⟩
  | par _ i => obtain ⟨_,a,b⟩ := i g; exact ⟨_,a.par,b.par⟩
  | ctr _ i => obtain ⟨_,a,b⟩ := i g; exact ⟨_,a.ctr,b.ctr⟩
  | mix h k i j =>
    match π with
    | [] => have m := g.1; simp at m
    | false::_ => obtain ⟨_,a,b⟩ := i (ready_mixL.mp g); exact ⟨_,a.mixL,b.mix k⟩
    | true::_ => obtain ⟨_,a,b⟩ := j (ready_mixR.mp g); exact ⟨_,a.mixR,h.mix b⟩
  | tensor h k i j =>
    match π with
    | [] => have m := g.1; simp at m
    | false::_ => obtain ⟨_,a,b⟩ := i (ready_tensorL.mp g); exact ⟨_,a.tensorL,b.tensor k⟩
    | true::_ => obtain ⟨_,a,b⟩ := j (ready_tensorR.mp g); exact ⟨_,a.tensorR,h.tensor b⟩
  | cut h k c i j =>
    match π with
    | [] =>
      obtain ⟨a,b⟩ := ready_here.mp g
      have e := h.idle (places_nil.mp a)
      have f := k.idle (places_nil.mp b)
      subst e; subst f
      exact ⟨_,.here c,.same c.free.zero⟩
    | false::_ => obtain ⟨_,a,b⟩ := i (ready_cutL.mp g); exact ⟨_,a.cutL,b.cut k c⟩
    | true::_ => obtain ⟨_,a,b⟩ := j (ready_cutR.mp g); exact ⟨_,a.cutR,h.cut b c⟩

theorem Program.norm (h : Program w p σ q) (z : q.cuts = 0) : Norm w p q := by
  induction h with
  | nil => exact .same z
  | cons a _ i => exact a.norm (i z)

theorem Norm.program (h : Norm w p q) (g : Legal (Derivation.places p) σ) : Program w p σ q := by
  induction σ generalizing p with
  | nil => rw [h.idle (places_nil.mp (legal_nil.mp g))]; exact .nil
  | cons π σ i =>
    obtain ⟨r,a,b⟩ := h.first ((legal_cons (places_nodup p)).mp g).1
    exact .cons a (i b ((legal_step a).mp g))

/-- The complete runs with a given schedule. The two sides are proved
equal for the same output expression. -/
theorem runs_iff (t : LK p L) :
    (Program w p σ q ∧ Free q L) ↔ Legal (Derivation.places p) σ ∧ Norm w p q :=
  ⟨fun ⟨a,b⟩ => ⟨a.legal b.zero,a.norm b.zero⟩,fun ⟨a,b⟩ => ⟨b.program a,b.free t⟩⟩

/-- For a fixed derivation every schedule reaches the same cut-free
derivations. A difference between two orders of a cut diagram therefore
comes from two different bracketings. -/
theorem schedule_independence (h : Legal (Derivation.places p) σ)
    (g : Legal (Derivation.places p) τ) (t : LK p L) :
    (Program w p σ q ∧ Free q L) ↔ Program w p τ q ∧ Free q L := by
  rw [runs_iff t,runs_iff t]
  simp only [h,g,true_and]

theorem norm_total (t : LK p L) : ∃ q, Norm w p q := by
  obtain ⟨_,q,h,f⟩ := some_program t
  exact ⟨q,h.norm f.zero⟩

/-- Evaluation contains no run other than the strategic ones. -/
theorem norm_iff (t : LK p L) : Norm w p q ↔ ∃ σ, Program w p σ q ∧ Free q L := by
  constructor
  · intro h
    obtain ⟨σ,g⟩ := some_legal t
    exact ⟨σ,h.program g,h.free t⟩
  · rintro ⟨_,h,f⟩; exact h.norm f.zero

end PWS.LKStar.Units.Structural.Derivation
