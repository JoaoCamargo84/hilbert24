import ProofsWithoutSyntax.LKStarUnitECompoundGraph

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Graph evaluation and commutation at every rank -/

open Cell

inductive SpinG : Slot → Rows → Slot → Rows → Slot → Rows → Prop
  | join (a b : Val ℕ) (l m) : SpinG (hit a) l (hit b) m (tensorG a b) (l ++ m)
  | left {y : Slot} {l m p : Rows} (A : Formula) : pruneG y m p →
      SpinG (gap A) l y m (gap (conj A y.ty)) (l ++ p)
  | right {x : Slot} {l m p : Rows} (B : Formula) : pruneG x l p →
      SpinG x l (gap B) m (gap (conj x.ty B)) (p ++ m)

lemma spinG_eq : SpinG = Spin := by
  funext x l y m z p; apply propext
  constructor
  · intro h; cases h with
    | join => rw [tensorG_eq]; exact .join ..
    | left _ g => rw [pruneG_eq] at g; exact .left _ g
    | right _ g => rw [pruneG_eq] at g; exact .right _ g
  · intro h; cases h with
    | join a b l m => simpa only [tensorG_eq] using SpinG.join a b l m
    | left _ g => exact .left _ (by rw [pruneG_eq]; exact g)
    | right _ g => exact .right _ (by rw [pruneG_eq]; exact g)

def parallelG (l d m e p k : Rows) :=
  p = tagG even l ++ tagG odd m ∧ FoldG (tagG even d) (tagG odd e) k

def rejoinG (x : Slot) (l d : Rows) (y : Slot) (m e : Rows)
    (z : Slot) (p k : Rows) : Prop :=
  ∃ a b c g, SpinG (markG even x) (tagG even l ++ tagG even d)
    (markG odd y) (tagG odd m ++ tagG odd e) z (a ++ b ++ (c ++ g)) ∧
    ctx a = ctx l ∧ ctx b = ctx d ∧ ctx c = ctx m ∧ ctx g = ctx e ∧
    p = a ++ c ∧ FoldG b g k

def principalG (R : Cut) (x : Slot) (l d : Rows) (y : Slot) (m e : Rows)
    (z : Slot) (f out k : Rows) : Prop :=
  ∃ u v p q a b c g, z = parG u v ∧
    Orders R x (l ++ d) y (m ++ e) u v f (p ++ a) (q ++ b) c ∧
    ctx p = ctx l ∧ ctx q = ctx m ∧ out = p ++ q ∧ FoldG a b g ∧ FoldG g c k

def graphs : Ops := ⟨oneG,pointG,parG,tensorG,mergeG,parallelG,rejoinG,principalG⟩

theorem operations_agree : graphs = forest := by
  have e : markG = fun f x => x.rename f := by
    funext f x; exact read_self ⟨ty_rename f x,rename_draw x f⟩
  unfold graphs parallelG rejoinG principalG
  rw [oneG_eq,pointG_eq,parG_eq,tensorG_eq,mergeG_eq,spinG_eq,tagG_eq,e,foldG_eq]
  rfl

theorem graph_forest : Calculate graphs = Calculate forest := by rw [operations_agree]

theorem graph_safe : Safe (Calculate graphs) := graph_forest.symm ▸ calculate_safe

theorem graph_total {x y : Slot} {l m : Rows} (e : y.ty = x.ty.dual)
    (i : Sound (x :: l)) (j : Sound (y :: m)) :
    ∃ p q, Calculate graphs x l y m p q := by
  rw [graph_forest]
  exact calculate_total e i j

end PWS.LKStar.Units.Structural.Compound
