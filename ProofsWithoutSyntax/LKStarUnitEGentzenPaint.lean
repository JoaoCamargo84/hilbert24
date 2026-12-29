import ProofsWithoutSyntax.LKStarUnitEGentzenLight
import ProofsWithoutSyntax.LKStarUnitECompoundFactor
import ProofsWithoutSyntax.LKStarUnitEElementaryDistinct

/-! Bottom-up wire annotations. This is proof instrumentation. The
syntax test in Light sees only the activity bits. -/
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

variable {ι κ : Type} {x y z : Cell ι} {l m : Row ι} {p q : Code}

def bit (x : Cell ι) := x.val.isSome
def bits (l : Row ι) := l.map bit

@[simp] lemma bit_hit (a : Val ι) : bit (hit a) = true := rfl
@[simp] lemma bit_gap (A : Formula) : bit (gap (ι:=ι) A) = false := rfl
@[simp] lemma bit_par (x y : Cell ι) : bit (par x y) = (bit x || bit y) := by
  cases x <;> cases y <;> rfl

lemma bit_add (a : AddCell x y z) : bit z = (bit x || bit y) := by
  cases a with
  | left y => cases y <;> rfl
  | right x => cases x <;> rfl
  | plus => rfl

@[simp] lemma bits_cons : bits (x :: l) = bit x :: bits l := rfl
@[simp] lemma bits_app : bits (l ++ m) = bits l ++ bits m := List.map_append
@[simp] lemma bits_tag (f : ι → κ) (l : Row ι) : bits (tag f l) = bits l := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [Cell.rename,ih]

@[simp] lemma ctx_len (l : Row ι) : (ctx l).length = l.length := List.length_map _
@[simp] lemma ctx_ex (s : Shuffle) (l : Row ι) : ctx (s.act l) = s.act (ctx l) :=
  s.map _ _
@[simp] lemma bits_ex (s : Shuffle) (l : Row ι) : bits (s.act l) = s.act (bits l) :=
  s.map _ _

inductive Paint {ι : Type} : Code → Row ι → Prop
  | one (i : ι) : Paint .one [hit (truth i)]
  | ax (a : ℕ) (i : ι) : Paint (.ax a) [hit (atom a false i),hit (atom a true i)]
  | ex (s : Shuffle) {p : Code} {l : Row ι} : Paint p l → Paint (.ex s p) (s.act l)
  | wk (A : Formula) {p : Code} {l : Row ι} : Paint p l → Paint (.wk A p) (gap A :: l)
  | par {p : Code} {x y : Cell ι} {l : Row ι} :
      Paint p (x :: y :: l) → Paint (.par p) (Compound.par x y :: l)
  | ctr {p : Code} {x y z : Cell ι} {l : Row ι} :
      AddCell x y z → Paint p (x :: y :: l) → Paint (.ctr p) (z :: l)
  | tensor {p q : Code} {a b : Val ι} {l m : Row ι} :
      Paint p (hit a :: l) → Paint q (hit b :: m) →
      Paint (.tensor l.length p q) (hit (Perm.andVal a b) :: (l ++ m))
  | mix {p q : Code} {l m : Row ι} :
      Paint p l → Paint q m → Paint (.mix l.length p q) (l ++ m)

theorem Paint.light (h : Paint p l) : Light p (ctx l) (bits l) := by
  induction h with
  | one i => exact .one
  | ax a i => exact .ax a
  | ex s _ ih => rw [ctx_ex,bits_ex]; exact .ex _ ih
  | wk A _ ih => exact .wk A ih
  | par _ ih => rw [ctx_cons,bits_cons,par_ty,bit_par]; exact .par ih
  | @ctr p x y z l a _ ih =>
    rw [ctx_cons,bits_cons,a.types.2,bit_add a]
    rw [ctx_cons,ctx_cons,← a.types.1] at ih
    exact .ctr ih
  | tensor _ _ i j => simpa using! Light.tensor i j
  | mix _ _ i j => simpa using Light.mix i j

lemma Paint.free (h : Paint p l) : Free p (ctx l) := h.light.free
lemma Paint.clean (h : Paint p l) : Clean p (ctx l) := ⟨_,h.light⟩

lemma rename_glue (f : ι → κ) (A : Formula) (s t : Tree ι A) :
    Tree.rename f A (Atomic.glue A s t) =
      Atomic.glue A (Tree.rename f A s) (Tree.rename f A t) := by
  induction A with
  | top | lit => exact PWS.LKStar.Perm.Expansion.map_plus _ _ _
  | bot => exact nomatch s
  | conj => exact PWS.LKStar.Perm.Expansion.map_plus _ _ _
  | disj A B i j => cases s <;> cases t <;> simp [Tree.rename,Atomic.glue,i,j] <;> rfl

lemma tag_add (f : ι → κ) (a : AddCell x y z) :
    AddCell (x.rename f) (y.rename f) (z.rename f) := by
  cases a with
  | left y =>
    change AddCell (gap y.ty) (y.rename f) (y.rename f)
    simpa only [ty_rename] using AddCell.left (y.rename f)
  | right x =>
    change AddCell (x.rename f) (gap x.ty) (x.rename f)
    simpa only [ty_rename] using AddCell.right (x.rename f)
  | plus A s t =>
    simp only [Cell.rename,Perm.Val.rename,rename_glue]
    exact .plus _ _ _

lemma tag_par (f : ι → κ) (x y : Cell ι) :
    (par x y).rename f = par (x.rename f) (y.rename f) := by
  cases x <;> cases y <;> rfl

@[simp] lemma tag_len (f : ι → κ) (l : Row ι) : (tag f l).length = l.length := List.length_map _
@[simp] lemma tag_ex (f : ι → κ) (s : Shuffle) (l : Row ι) :
    tag f (s.act l) = s.act (tag f l) := s.map _ _

theorem Paint.rename (h : Paint p l) (f : ι → κ) : Paint p (tag f l) := by
  induction h with
  | one i => exact .one (f i)
  | ax a i => exact .ax a (f i)
  | ex s _ ih => rw [tag_ex]; exact .ex _ ih
  | wk A _ ih => exact .wk A ih
  | par _ ih => rw [tag_cons,tag_par]; exact .par ih
  | ctr u _ ih => exact .ctr (tag_add f u) ih
  | @tensor p q a b l m _ _ i j =>
    rw [tag_cons,tag_app,← tag_len f l]
    exact .tensor i j
  | mix _ _ i j => simpa using Paint.mix i j

theorem factor_code {l : Rows} (h : Factor l) : ∃ p, Paint p l := by
  induction h with
  | one i => exact ⟨_,.one i⟩
  | ax a i => exact ⟨_,.ax a i⟩
  | perm e _ i =>
    obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm e
    exact ⟨_,.ex s i.choose_spec⟩
  | gap A _ i => exact ⟨_,.wk A i.choose_spec⟩
  | par _ i => exact ⟨_,.par i.choose_spec⟩
  | sum a _ _ _ i => exact ⟨_,.ctr a i.choose_spec⟩
  | tensor _ _ _ _ i j => exact ⟨_,.tensor i.choose_spec j.choose_spec⟩
  | mix _ _ i j => exact ⟨_,.mix i.choose_spec j.choose_spec⟩

end PWS.LKStar.Units.Structural.Gentzen
