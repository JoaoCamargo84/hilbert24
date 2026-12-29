import ProofsWithoutSyntax.LKStarUnitEGentzenScan

/-! Literal substitution on the receiving side, including every
unmarked contraction and both kinds of disjunction default. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

namespace Graft

variable {ι κ μ : Type} {x y z : Cell ι} {l m : Row ι} {A B : Formula}
  {p q r s Q : Code} {w t : Mask} {R : Method} {n : ℕ}

open PWS.LKStar.Units.Structural.Atomic (grow glue)
open PWS.LKStar.Atomic (expand)

lemma grow_glue (f : ι → Expansion μ) (A : Formula) (a b : Tree ι A) :
    grow f A (glue A a b) = glue A (grow f A a) (grow f A b) := by
  induction A with
  | top | lit => simp [grow,glue,expand,Expansion.plus,Multiset.add_bind]; rfl
  | bot => exact nomatch a
  | conj => exact PWS.LKStar.Perm.Expansion.map_plus _ _ _
  | disj A B i j => cases a <;> cases b <;> simp [grow,glue,i,j] <;> rfl

def tint (f : ι → Expansion μ) (v : Val ι) : Val μ := ⟨v.1,grow f v.1 v.2⟩

def dye (f : ι → Expansion μ) : Cell ι → Cell μ
  | gap A => gap A
  | hit v => hit (tint f v)

lemma dye_ty (f : ι → Expansion μ) (x : Cell ι) : (dye f x).ty = x.ty := by cases x <;> rfl

lemma dye_par (f : ι → Expansion μ) (x y : Cell ι) :
    dye f (Compound.par x y) = Compound.par (dye f x) (dye f y) := by
  cases x <;> cases y <;> rfl

lemma dye_add (f : ι → Expansion μ) (h : AddCell x y z) :
    AddCell (dye f x) (dye f y) (dye f z) := by
  cases h with
  | left y => simpa only [dye_ty] using! AddCell.left (dye f y)
  | right x => simpa only [dye_ty] using! AddCell.right (dye f x)
  | plus A a b =>
    simp only [dye,tint,grow_glue]; exact .plus _ _ _

lemma tint_tensor (f : ι → Expansion μ) (a b : Val ι) :
    tint f (Perm.andVal a b) = Perm.andVal (tint f a) (tint f b) := by
  simp [tint,Perm.andVal,grow,Expansion.map,Expansion.one]
  rfl

lemma tint_truth (f : ι → Expansion μ) (i : ι) : tint f (truth i) = ⟨top,f i⟩ := by
  simp [truth,tint,grow,expand,Expansion.one]

lemma tint_atom (f : ι → Expansion μ) (n : ℕ) (s : Bool) (i : ι) :
    tint f (atom n s i) = ⟨lit n s,f i⟩ := by
  simp [atom,tint,grow,expand,Expansion.one]

variable {α β : Roster ι}

def lot (a : Cell ι × Bool) : Multiset ι :=
  if a.2 then a.1.draw.support.map Prod.fst else 0

def lots (α : Roster ι) := (α.map lot).sum

@[simp] lemma lots_app : lots (α ++ β) = lots α + lots β := by simp [lots]
@[simp] lemma lots_nil : lots ([] : Roster ι) = 0 := rfl
@[simp] lemma lots_false : lots ((x,false)::α) = lots α := by simp [lots,lot]
@[simp] lemma lots_true : lots ((x,true)::α) = x.draw.support.map Prod.fst + lots α := by
  simp [lots,lot]

@[simp] lemma lots_passive : lots (passive l) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => exact lots_false.trans ih

lemma lots_sum (h : AddCell x y z) :
    lots ((z,true)::α) = lots ((x,true)::(y,true)::α) := by
  simp only [lots_true,h.draw,support_merge,Multiset.map_add,add_assoc]

lemma lots_ex (k : Shuffle) (α : Roster ι) : lots (k.act α) = lots α :=
  ((k.perm α).map lot).sum_eq.symm

lemma kept_perm (k : Shuffle) (α : Roster ι) :
    ends (kept (k.act α)) = ends (kept α) :=
  (bag_perm (((k.perm α).filterMap _).filterMap Cell.val)).symm

lemma truth_support (i : ι) : (hit (truth i)).draw.support = {(i,false)} := toks_truth _

lemma atom_support (n : ℕ) (s : Bool) (i : ι) :
    (hit (atom n s i)).draw.support = {(i,s)} := toks_atom _ _ _

end Graft

end PWS.LKStar.Units.Structural.Gentzen
