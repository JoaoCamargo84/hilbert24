import ProofsWithoutSyntax.LKStarUnitEGentzenPaint

/-! The context produced by any bracketing of the copies in a literal
traversal. Wire names are the actual names in the allocation. -/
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

open PWS.LKStar.Units.Structural.Atomic (glue grow combineTrees)

lemma glue_comm (A : Formula) (a b : Tree ι A) : glue A a b = glue A b a := by
  induction A with
  | top | lit | conj => exact PWS.LKStar.Perm.Expansion.plus_comm _ _
  | bot => exact nomatch a
  | disj A B i j =>
    cases a <;> cases b <;> simp only [glue] <;> first | rfl | congr 1 <;> first | apply i | apply j

lemma glue_assoc (A : Formula) (a b c : Tree ι A) :
    glue A (glue A a b) c = glue A a (glue A b c) := by
  induction A with
  | top | lit | conj => exact PWS.LKStar.Perm.Expansion.plus_assoc _ _ _
  | bot => exact nomatch a
  | disj A B i j => cases a <;> cases b <;> cases c <;> simp only [glue,i,j] <;> rfl

def sumAt (A : Formula) : Option (Tree μ A) → Option (Tree μ A) → Option (Tree μ A)
  | none,b => b
  | a,none => a
  | some a,some b => some (glue A a b)

lemma sumAt_assoc (a b c : Option (Tree μ A)) :
    sumAt A (sumAt A a b) c = sumAt A a (sumAt A b c) := by
  cases a <;> cases b <;> cases c <;> simp [sumAt,glue_assoc]

lemma sumAt_comm (a b : Option (Tree μ A)) : sumAt A a b = sumAt A b a := by
  cases a <;> cases b <;> first | rfl | exact congrArg some (glue_comm A _ _)

lemma combine_cons (F : ι → Tree μ A) (i : ι) (xs : List ι) :
    combineTrees A F (i::xs) = sumAt A (some (F i)) (combineTrees A F xs) := by
  rw [combineTrees]
  cases combineTrees A F xs <;> rfl

lemma combine_app (F : ι → Tree μ A) (xs ys : List ι) :
    combineTrees A F (xs ++ ys) = sumAt A (combineTrees A F xs) (combineTrees A F ys) := by
  induction xs with
  | nil => rfl
  | cons i xs h => rw [List.cons_append,combine_cons,h,combine_cons,sumAt_assoc]

lemma combine_perm (F : ι → Tree μ A) {xs ys : List ι} (d : xs.Perm ys) :
    combineTrees A F xs = combineTrees A F ys := by
  induction d with
  | nil => rfl
  | cons _ _ h => rw [combine_cons,combine_cons,h]
  | swap i j =>
    simp only [combine_cons,← sumAt_assoc]
    rw [sumAt_comm (some (F j)) (some (F i))]
  | trans _ _ a b => exact a.trans b

def pool (F : ι → Tree μ A) (s : Multiset ι) := combineTrees A F s.toList

lemma pool_list (F : ι → Tree μ A) (xs : List ι) :
    pool F (xs : Multiset ι) = combineTrees A F xs :=
  combine_perm F (Multiset.coe_eq_coe.mp (Multiset.coe_toList _))

lemma pool_add (F : ι → Tree μ A) (s t : Multiset ι) :
    pool F (s + t) = sumAt A (pool F s) (pool F t) := by
  induction s using Quot.inductionOn with
  | h xs =>
    induction t using Quot.inductionOn with
    | h ys =>
      change pool F ((xs ++ ys : List ι) : Multiset ι) = sumAt _ (pool F ↑xs) (pool F ↑ys)
      rw [pool_list,pool_list,pool_list,combine_app]

def cellAt (A : Formula) : Option (Tree μ A) → Cell μ
  | none => gap A
  | some t => hit ⟨A,t⟩

lemma add_at (a b : Option (Tree μ A)) :
    AddCell (cellAt A a) (cellAt A b) (cellAt A (sumAt A a b)) := by
  cases a <;> cases b
  · exact .left (gap A)
  · exact .left (hit ⟨A,_⟩)
  · exact .right (hit ⟨A,_⟩)
  · exact .plus A _ _

def duplicate (c : ι → κ → μ) (s : Multiset ι) : Cell κ → Cell μ
  | gap A => gap A
  | hit ⟨A,t⟩ => cellAt A (pool (fun i => Tree.rename (c i) A t) s)

def clones (c : ι → κ → μ) (s : Multiset ι) (m : Row κ) := m.map (duplicate c s)

variable {d : Row κ} {c : ι → κ → μ} {u v : Multiset ι}

@[simp] lemma clones_len : (clones c u d).length = d.length := List.length_map _

lemma clones_add (c : ι → κ → μ) (d : Row κ) (u v : Multiset ι) :
    Fold (clones c u d) (clones c v d) (clones c (u + v) d) := by
  induction d with
  | nil => exact .nil
  | cons a d ih =>
    refine .cons ?_ ih
    rcases a with A|⟨A,t⟩
    · exact .left (gap A)
    · simp only [duplicate,pool_add]; exact add_at _ _

@[simp] lemma clones_zero (c : ι → κ → μ) (d : Row κ) : clones c 0 d = blanks (ctx d) := by
  unfold clones blanks ctx
  rw [List.map_map]
  apply List.map_congr_left
  rintro (A|⟨A,t⟩) _
  · rfl
  · simp [duplicate,pool,combineTrees,cellAt,Cell.ty]

@[simp] lemma clones_one (c : ι → κ → μ) (d : Row κ) (i : ι) :
    clones c {i} d = tag (c i) d := by
  apply List.map_congr_left
  rintro (A|⟨A,t⟩) _
  · rfl
  · simp [duplicate,pool,combineTrees,cellAt,Cell.rename,Perm.Val.rename]

end Graft

end PWS.LKStar.Units.Structural.Gentzen
