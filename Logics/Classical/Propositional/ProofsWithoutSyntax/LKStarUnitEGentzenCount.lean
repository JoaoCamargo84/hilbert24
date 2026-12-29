import ProofsWithoutSyntax.LKStarUnitEGentzenPacket

/-! Binary-cut accounting in the uncompressed syntax. -/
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

variable {w t : Mask} {A B X Y : Formula} {p q Q r s : Code}
  {L M D E : Seq} {R : Method} {n m : ℕ}

def Code.cuts : Code → ℕ
  | .one => 0
  | .ax _ => 0
  | .ex _ p | .wk _ p | .par p | .ctr p => p.cuts
  | .mix _ p q | .tensor _ p q => p.cuts + q.cuts
  | .cut _ p q => p.cuts + q.cuts + 1

theorem Judges.zero (h : Free p L) : p.cuts = 0 := by
  induction h with
  | cut _ a => cases a
  | _ => simp_all [Code.cuts]

theorem Judges.free_iff (h : LK p L) : Free p L ↔ p.cuts = 0 := by
  refine ⟨Judges.zero,?_⟩
  induction h with
  | one => exact fun _ => .one
  | ax a => exact fun _ => .ax a
  | ex _ _ i => exact fun h => .ex _ (i h)
  | wk _ _ i => exact fun h => .wk _ (i h)
  | par _ i => exact fun h => .par (i h)
  | ctr _ i => exact fun h => .ctr (i h)
  | tensor _ _ i j =>
    simp only [Code.cuts,Nat.add_eq_zero_iff]
    exact fun ⟨a,b⟩ => .tensor (i a) (j b)
  | mix _ _ i j =>
    simp only [Code.cuts,Nat.add_eq_zero_iff]
    exact fun ⟨a,b⟩ => .mix (i a) (j b)
  | cut => simp [Code.cuts]

@[simp] lemma Code.cuts_roll (p : Code) (n m : ℕ) : (p.roll n m).cuts = p.cuts := rfl
@[simp] lemma Code.cuts_pivot (p : Code) (n : ℕ) : (p.pivot n).cuts = p.cuts := rfl
@[simp] lemma Code.cuts_pad (p : Code) (D : Seq) : (p.pad D).cuts = p.cuts := by
  induction D <;> simp_all [Code.pad,Code.cuts]
@[simp] lemma Code.cuts_fill (p : Code) (n : ℕ) (D : Seq) : (p.fill n D).cuts = p.cuts :=
  p.cuts_pad D
@[simp] lemma Code.cuts_gather (p : Code) (n : ℕ) : (p.gather n).cuts = p.cuts := by
  induction n generalizing p <;> simp_all [Code.gather,Code.cuts]
@[simp] lemma Code.cuts_collect (p : Code) (n m : ℕ) : (p.collect n m).cuts = p.cuts := by
  simp [Code.collect]

def charges : Mask → ℕ
  | [] => 0
  | (_,false)::w => charges w
  | (_,true)::w => charges w + 1

lemma charges_idle (k : busy w = false) : charges w = 0 := by
  induction w with
  | nil => rfl
  | cons x w i =>
    rcases x with ⟨_,_|_⟩
    · exact i k
    · cases k

theorem stack_count (g : Free Q (A.dual::D)) (w : Mask) (E : Seq) (p : Code) :
    (stack A D Q w E p).cuts = p.cuts + charges w := by
  induction w generalizing p E with
  | nil => simp [stack,charges]
  | cons x w i =>
    rcases x with ⟨X,_|_⟩
    · simp [stack,i,charges]
    rw [stack,charges]
    split
    · simp only [Code.cuts_collect,i,Code.cuts,g.zero]; omega
    · rename_i h
      simp [Code.cuts,g.zero,charges_idle (Bool.eq_false_iff.mpr h)]

theorem packet_count (c : Free p (source w)) (g : Free Q (A.dual::D)) :
    (packet A D Q w p).cuts = charges w := by
  rw [packet,stack_count g,c.zero,zero_add]

end PWS.LKStar.Units.Structural.Gentzen
