import ProofsWithoutSyntax.LKStarUnitEGentzenSyntax

/-! A purely syntactic test on cut-free proofs. A weakening starts dark,
an axiom starts lit, the truth axiom included. A binary disjunction or a contraction propagates
the disjunction of its two bits. Require the two inputs of an and to
be lit when selecting an exposed premise. No test on the returned
proof is imposed. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Wide (Enumerates)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

inductive Light : Code → Seq → List Bool → Prop
  | one : Light .one [top] [true]
  | ax (a : ℕ) : Light (.ax a) [lit a false,lit a true] [true,true]
  | ex (s : Shuffle) {p : Code} {l : Seq} {w : List Bool} :
      Light p l w → Light (.ex s p) (s.act l) (s.act w)
  | wk (A : Formula) {p : Code} {l : Seq} {w : List Bool} :
      Light p l w → Light (.wk A p) (A :: l) (false :: w)
  | par {p : Code} {l : Seq} {A B : Formula} {a b : Bool} {w : List Bool} :
      Light p (A :: B :: l) (a :: b :: w) → Light (.par p) (disj A B :: l) ((a || b) :: w)
  | ctr {p : Code} {l : Seq} {A : Formula} {a b : Bool} {w : List Bool} :
      Light p (A :: A :: l) (a :: b :: w) → Light (.ctr p) (A :: l) ((a || b) :: w)
  | tensor {p q : Code} {l m : Seq} {A B : Formula} {w t : List Bool} :
      Light p (A :: l) (true :: w) → Light q (B :: m) (true :: t) →
      Light (.tensor l.length p q) (conj A B :: (l ++ m)) (true :: (w ++ t))
  | mix {p q : Code} {l m : Seq} {w t : List Bool} :
      Light p l w → Light q m t → Light (.mix l.length p q) (l ++ m) (w ++ t)

def Clean (p : Code) (l : Seq) := ∃ w, Light p l w
def LitHead (p : Code) (l : Seq) := ∃ w, Light p l (true :: w)

variable {p q : Code} {l m : Seq} {w t : List Bool}

theorem Light.free (h : Light p l w) : Free p l := by
  induction h with
  | one => exact .one
  | ax a => exact .ax _
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j

theorem Light.unique (h : Light p l w) (k : Light p m t) : l = m ∧ w = t := by
  induction h generalizing m t with
  | one | ax => cases k; exact ⟨rfl,rfl⟩
  | ex s _ i =>
    cases k with
    | ex _ a => obtain ⟨rfl,rfl⟩ := i a; exact ⟨rfl,rfl⟩
  | wk A _ i =>
    cases k with
    | wk _ a => obtain ⟨rfl,rfl⟩ := i a; exact ⟨rfl,rfl⟩
  | par _ i =>
    cases k with
    | par a =>
      have e := i a
      simp only [List.cons.injEq] at e
      simp [e.1.1,e.1.2.1,e.1.2.2,e.2.1,e.2.2.1,e.2.2.2]
  | ctr _ i =>
    cases k with
    | ctr a =>
      have e := i a
      simp only [List.cons.injEq] at e
      simp [e.1.1,e.1.2.2,e.2.1,e.2.2.1,e.2.2.2]
  | @tensor p q l r A B u v _ _ i j =>
    generalize h₁ : l.length = n at k
    cases k with
    | tensor a b =>
      have c := i a
      have d := j b
      simp only [List.cons.injEq] at c d
      simp [c.1.1,c.1.2,c.2.2,d.1.1,d.1.2,d.2.2]
  | @mix p q l r u v _ _ i j =>
    generalize h₁ : l.length = n at k
    cases k with
    | mix a b =>
      obtain ⟨rfl,rfl⟩ := i a
      obtain ⟨rfl,rfl⟩ := j b
      exact ⟨rfl,rfl⟩

lemma Clean.free (h : Clean p l) : Free p l := h.choose_spec.free
lemma LitHead.clean (h : LitHead p l) : Clean p l := ⟨_,h.choose_spec⟩

end PWS.LKStar.Units.Structural.Gentzen
