import ProofsWithoutSyntax.LKStarUnitDFreeSites
import ProofsWithoutSyntax.LKStarUnitImageConservative
import ProofsWithoutSyntax.LKStarFCanon

/-! Syntactic inclusions commute with every inference and raw drawing. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.FromFree
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Image (Annals Site Signing Matches target)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {ι : Type} {Γ Δ : LKStar.Perm.ASeq} {A B : LKStar.Formula} {x y : Addr}

open PWS.LKStar.Units.Structural.Weak (WPT WProves)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves)
open Graph

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

lemma formula_inj : Function.Injective formula :=
  Function.LeftInverse.injective (g := Units.Image.shape) Units.Image.shape_formula

lemma dual (A : LKStar.Formula) : (formula A).dual = formula A.dual := by
  induction A <;> simp [formula,LKStar.Formula.dual,Formula.dual, *]

def rule : LKStar.Perm.URule → Perm.URule
  | .or₀ A => .or₀ (formula A)
  | .or₁ A => .or₁ (formula A)
  | .or₂ => .or₂
  | .ctr => .ctr

lemma digits (r : LKStar.Perm.URule) : (rule r).digits = r.digits := by cases r <;> rfl

lemma contractible [Policy] (A : LKStar.Formula) :
    Perm.contractible (formula A) = LKStar.Perm.contractible A := by cases A <;> rfl

lemma rule_seq [Policy] (r : LKStar.Perm.URule) (x : Addr) (Γ : LKStar.Perm.ASeq) :
    (rule r).seq x (seq Γ) = (r.seq x Γ).map formula := by
  cases r with
  | or₀ | or₁ => simp [rule,Perm.URule.seq,LKStar.Perm.URule.seq,seq,Function.comp_def,formula]
  | or₂ => simp only [rule,Perm.URule.seq,LKStar.Perm.URule.seq,seq]; cases Γ (0 :: x) <;> cases Γ (1 :: x) <;> rfl
  | ctr =>
    simp only [rule,Perm.URule.seq,LKStar.Perm.URule.seq,seq]
    cases Γ (2 :: x) <;> cases Γ (3 :: x) <;>
      simp [formula_inj.eq_iff,contractible,apply_ite]

lemma rule_fseq (r : LKStar.Perm.URule) (x : Addr) (Γ : LKStar.Perm.ASeq) :
    (rule r).fseq x (seq Γ) = (r.fseq x Γ).map formula := by
  cases r with
  | or₀ | or₁ => simp [rule,Perm.URule.fseq,LKStar.Perm.URule.fseq,seq,Function.comp_def,formula]
  | or₂ => simp only [rule,Perm.URule.fseq,LKStar.Perm.URule.fseq,seq]; cases Γ (0 :: x) <;> cases Γ (1 :: x) <;> rfl
  | ctr =>
    simp only [rule,Perm.URule.fseq,LKStar.Perm.URule.fseq,seq]
    cases Γ (2 :: x) <;> cases Γ (3 :: x) <;>
      simp [formula_inj.eq_iff,apply_ite]

lemma and_seq (x : Addr) (Γ Δ : LKStar.Perm.ASeq) :
    Perm.andSeq x (seq Γ) (seq Δ) = (LKStar.Perm.andSeq x Γ Δ).map formula := by
  simp only [seq,Perm.andSeq,Perm.andV,LKStar.Perm.andSeq,LKStar.Perm.andV]
  cases Γ (0 :: x) <;> cases Δ (1 :: x) <;> rfl

lemma incomp (h : LKStar.Perm.Incomp Γ) : Perm.Incomp (seq Γ) := by
  simpa [Perm.Incomp,LKStar.Perm.Incomp,seq] using h

lemma disj (Γ Δ : LKStar.Perm.ASeq) : Perm.Disj (seq Γ) (seq Δ) ↔ LKStar.Perm.Disj Γ Δ := by
  simp [Perm.Disj,LKStar.Perm.Disj,seq]

lemma map_or (u v : Option LKStar.Formula) :
    (u.or v).map formula = (u.map formula).or (v.map formula) := by cases u <;> rfl

lemma add (x : Addr) (A : LKStar.Formula) (Γ : LKStar.Perm.ASeq) :
    Weak.addRoot x (formula A) (seq Γ) = seq (LKStar.Weak.addRoot x A Γ) := by
  funext z
  unfold Weak.addRoot seq LKStar.Weak.addRoot
  split <;> rfl

lemma map_and (x : Addr) (Γ Δ : LKStar.Perm.ASeq) :
    Perm.andOp x (Perm.andSeq x (seq Γ) (seq Δ)) (seq Γ) (seq Δ) =
      seq (LKStar.Perm.andOp x (LKStar.Perm.andSeq x Γ Δ) Γ Δ) := by
  rw [and_seq]
  funext z
  simp only [Perm.andOp,LKStar.Perm.andOp,seq]
  split_ifs <;> first | rfl | exact (map_or _ _).symm

lemma map_un (r : LKStar.Perm.URule) (x : Addr) (v : Option LKStar.Formula) (Γ : LKStar.Perm.ASeq) :
    Perm.unOp (rule r) x (v.map formula) (seq Γ) = seq (LKStar.Perm.unOp r x v Γ) := by
  funext z
  simp only [seq,Perm.unOp,LKStar.Perm.unOp,digits]
  split_ifs <;> rfl

lemma map_mix (Γ Δ : LKStar.Perm.ASeq) :
    Perm.mixOp (seq Γ) (seq Δ) = seq (LKStar.Perm.mixOp Γ Δ) :=
  funext fun z => (map_or (Γ z) (Δ z)).symm

lemma map_ax (x y : Addr) (A B : LKStar.Formula) :
    Perm.axOp x y (formula A) (formula B) = seq (LKStar.Perm.axOp x y A B) := by
  funext z
  unfold seq Perm.axOp LKStar.Perm.axOp
  split_ifs <;> rfl

end PWS.LKStar.Units.Structural.FromFree
