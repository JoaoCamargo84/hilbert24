import ProofsWithoutSyntax.LKStarUnitECompoundReduce
import ProofsWithoutSyntax.LKStarUnitECutFree
import ProofsWithoutSyntax.LKStarCompoundReduce

/-! G7e. Slots of the unit-free compound cut inside the calculation with
units. The first map includes the unit-free slots. The second one reads the
constants as literals, so it is defined on every slot. Both preserve the
drawing, hence the colours, the leaf paths and all tests on colours. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound.Free

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr Val NetAt)
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Image (shape)
open PWS.LKStar.Perm (Expansion.map_plus)

variable {ι κ : Type}

/-! ## Trees -/

def tree : (A : LKStar.Formula) → LKStar.Tree ι A → Tree ι (formula A)
  | .lit .., t => t
  | .conj A B, t => Expansion.map (Prod.map (tree A) (tree B)) t
  | .disj A _, .left a => .left (tree A a)
  | .disj _ B, .right b => .right (tree B b)
  | .disj A B, .both a b => .both (tree A a) (tree B b)

def trim : (A : Formula) → Tree ι A → LKStar.Tree ι (shape A)
  | .lit .., t | .top, t => t
  | .bot, t => nomatch t
  | .conj A B, t => Expansion.map (Prod.map (trim A) (trim B)) t
  | .disj A _, .left a => .left (trim A a)
  | .disj _ B, .right b => .right (trim B b)
  | .disj A B, .both a b => .both (trim A a) (trim B b)

lemma collect_map {α β : Type} (m : α → β) (s : Multiset α) (f : α → Graph ι) (g : β → Graph ι)
    (h : ∀ a, g (m a) = f a) : collect (s.map m) g = collect s f := by
  simp only [collect,Multiset.bind_map,h]

theorem extract_tree (A : LKStar.Formula) (t : LKStar.Tree ι A) :
    extract (formula A) (tree A t) = LKStar.extract A t := by
  induction A with
  | lit => rfl
  | conj A B i j =>
    exact collect_map _ _ _ _ fun a => congrArg₂ (fork true) (i a.1) (j a.2)
  | disj A B i j =>
    cases t with
    | left a => exact congrArg (fork false · .empty) (i a)
    | right b => exact congrArg (fork false .empty) (j b)
    | both a b => exact congrArg₂ (fork false) (i a) (j b)

theorem extract_trim (A : Formula) (t : Tree ι A) :
    LKStar.extract (shape A) (trim A t) = extract A t := by
  induction A with
  | lit | top => rfl
  | bot => cases t
  | conj A B i j =>
    exact collect_map _ _ _ _ fun a => congrArg₂ (fork true) (i a.1) (j a.2)
  | disj A B i j =>
    cases t with
    | left a => exact congrArg (fork false · .empty) (i a)
    | right b => exact congrArg (fork false .empty) (j b)
    | both a b => exact congrArg₂ (fork false) (i a) (j b)

lemma tree_glue (A : LKStar.Formula) (s t : LKStar.Tree ι A) :
    tree A (LKStar.Atomic.glue A s t) = Atomic.glue (formula A) (tree A s) (tree A t) := by
  induction A with
  | lit => rfl
  | conj => exact Expansion.map_plus _ _ _
  | disj A B i j => cases s <;> cases t <;> simp [tree,LKStar.Atomic.glue,Atomic.glue,formula,i,j] <;> rfl

lemma trim_glue (A : Formula) (s t : Tree ι A) :
    trim A (Atomic.glue A s t) = LKStar.Atomic.glue (shape A) (trim A s) (trim A t) := by
  induction A with
  | lit | top => rfl
  | bot => cases s
  | conj => exact Expansion.map_plus _ _ _
  | disj A B i j => cases s <;> cases t <;> simp [trim,LKStar.Atomic.glue,Atomic.glue,shape,i,j] <;> rfl

lemma tree_rename (f : ι → κ) (A : LKStar.Formula) (t : LKStar.Tree ι A) :
    tree A (LKStar.Tree.rename f A t) = Tree.rename f (formula A) (tree A t) := by
  induction A with
  | lit => rfl
  | conj A B i j =>
    simp only [tree,LKStar.Tree.rename,formula,Tree.rename,Expansion.map,Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => Prod.ext (i a.1) (j a.2)
  | disj A B i j => cases t <;> simp [tree,LKStar.Tree.rename,Tree.rename,formula,i,j] <;> rfl

lemma trim_rename (f : ι → κ) (A : Formula) (t : Tree ι A) :
    trim A (Tree.rename f A t) = LKStar.Tree.rename f (shape A) (trim A t) := by
  induction A with
  | lit | top => rfl
  | bot => cases t
  | conj A B i j =>
    simp only [trim,LKStar.Tree.rename,shape,Tree.rename,Expansion.map,Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => Prod.ext (i a.1) (j a.2)
  | disj A B i j => cases t <;> simp [trim,LKStar.Tree.rename,Tree.rename,shape,i,j] <;> rfl

lemma demands_tree (A : LKStar.Formula) (t : LKStar.Tree ι A) :
    demands (formula A) (tree A t) = LKStar.Compound.demands A t := by
  induction A with
  | lit => rfl
  | conj A B i j =>
    ext p
    change (∃ a ∈ Multiset.map _ t.terms, _) ↔ ∃ a ∈ t.terms, _
    simp only [Multiset.mem_map,exists_exists_and_eq_and,Prod.map,extract_tree,i,j]
  | disj A B i j =>
    cases t with
    | left a => exact i a
    | right b => exact j b
    | both a b => exact congrArg₂ (· ∪ ·) (i a) (j b)

lemma demands_trim (A : Formula) (t : Tree ι A) :
    LKStar.Compound.demands (shape A) (trim A t) = demands A t := by
  induction A with
  | lit | top => rfl
  | bot => cases t
  | conj A B i j =>
    ext p
    change (∃ a ∈ Multiset.map _ t.terms, _) ↔ ∃ a ∈ t.terms, _
    simp only [Multiset.mem_map,exists_exists_and_eq_and,Prod.map,extract_trim,i,j]
  | disj A B i j =>
    cases t with
    | left a => exact i a
    | right b => exact j b
    | both a b => exact congrArg₂ (· ∪ ·) (i a) (j b)

/-! ## Slots -/

abbrev FCell (ι : Type) := PWS.LKStar.Compound.Cell ι

def val (v : LKStar.Perm.Val ι) : Val ι := ⟨formula v.1,tree v.1 v.2⟩
def unval (v : Val ι) : LKStar.Perm.Val ι := ⟨shape v.1,trim v.1 v.2⟩

def cell : FCell ι → Cell ι
  | .gap A => .gap (formula A)
  | .hit v => .hit (val v)

def plain : Cell ι → FCell ι
  | .gap A => .gap (shape A)
  | .hit v => .hit (unval v)

variable {x y z : FCell ι} {a b c : Cell ι} {l m p : List (FCell ι)} {r s t : Row ι}
  {K : Set ι}

lemma cell_ty (x : FCell ι) : (cell x).ty = formula x.ty := by cases x <;> rfl
lemma plain_ty (a : Cell ι) : (plain a).ty = shape a.ty := by cases a <;> rfl

lemma cell_draw (x : FCell ι) : (cell x).draw = x.draw := by
  cases x with
  | gap => rfl
  | hit v => exact extract_tree _ _

lemma plain_draw (a : Cell ι) : (plain a).draw = a.draw := by
  cases a with
  | gap => rfl
  | hit v => exact extract_trim _ _

lemma cell_par (x y : FCell ι) : cell (PWS.LKStar.Compound.par x y) = par (cell x) (cell y) := by
  cases x <;> cases y <;> rfl
lemma plain_par (a b : Cell ι) : plain (par a b) = PWS.LKStar.Compound.par (plain a) (plain b) := by
  cases a <;> cases b <;> rfl

lemma cell_rename (f : ι → κ) (x : FCell ι) : cell (x.rename f) = (cell x).rename f := by
  cases x with
  | gap => rfl
  | hit v => exact congrArg Cell.hit (Sigma.ext rfl (heq_of_eq (tree_rename f v.1 v.2)))

lemma plain_rename (f : ι → κ) (a : Cell ι) : plain (a.rename f) = (plain a).rename f := by
  cases a with
  | gap => rfl
  | hit v =>
    exact congrArg PWS.LKStar.Compound.Cell.hit (Sigma.ext rfl (heq_of_eq (trim_rename f v.1 v.2)))

lemma cell_add (h : PWS.LKStar.Compound.AddCell x y z) : AddCell (cell x) (cell y) (cell z) := by
  rcases h with _|_|⟨A,s,t⟩
  · rw [cell,← cell_ty]; exact .left _
  · rw [show cell (.gap x.ty) = .gap (formula x.ty) from rfl,← cell_ty]; exact .right _
  · have k := AddCell.plus (formula A) (tree A s) (tree A t)
    rwa [← tree_glue] at k

lemma plain_add (h : AddCell a b c) : PWS.LKStar.Compound.AddCell (plain a) (plain b) (plain c) := by
  rcases h with _|_|⟨A,s,t⟩
  · rw [plain,← plain_ty]; exact .left _
  · rw [show plain (.gap a.ty) = .gap (shape a.ty) from rfl,← plain_ty]; exact .right _
  · have k := PWS.LKStar.Compound.AddCell.plus (shape A) (trim A s) (trim A t)
    rwa [← trim_glue] at k

/-! ## Rows -/

abbrev cells (l : List (FCell ι)) : Row ι := l.map cell
abbrev plains (r : Row ι) : List (FCell ι) := r.map plain

lemma cells_ctx (l : List (FCell ι)) : ctx (cells l) = (PWS.LKStar.Compound.ctx l).map formula := by
  simp only [ctx,PWS.LKStar.Compound.ctx,List.map_map]
  exact List.map_congr_left fun x _ => cell_ty x

lemma plains_ctx (r : Row ι) : PWS.LKStar.Compound.ctx (plains r) = (ctx r).map shape := by
  simp only [ctx,PWS.LKStar.Compound.ctx,List.map_map]
  exact List.map_congr_left fun x _ => plain_ty x

lemma cells_blanks (Δ : LKStar.Seq) :
    cells (PWS.LKStar.Compound.blanks (ι:=ι) Δ) = blanks (Δ.map formula) := by
  simp only [cells,blanks,PWS.LKStar.Compound.blanks,List.map_map]
  rfl

lemma plains_blanks (Δ : Seq) :
    plains (blanks (ι:=ι) Δ) = PWS.LKStar.Compound.blanks (Δ.map shape) := by
  simp only [plains,blanks,PWS.LKStar.Compound.blanks,List.map_map]
  rfl

lemma cells_tag (f : ι → κ) (l : List (FCell ι)) :
    cells (PWS.LKStar.Compound.tag f l) = tag f (cells l) := by
  simp only [cells,tag,PWS.LKStar.Compound.tag,List.map_map]
  exact List.map_congr_left fun x _ => cell_rename f x

lemma plains_tag (f : ι → κ) (r : Row ι) :
    plains (tag f r) = PWS.LKStar.Compound.tag f (plains r) := by
  simp only [plains,tag,PWS.LKStar.Compound.tag,List.map_map]
  exact List.map_congr_left fun x _ => plain_rename f x

lemma cells_fold (h : PWS.LKStar.Compound.Fold l m p) : Fold (cells l) (cells m) (cells p) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (cell_add a) ih

lemma plains_fold (h : Fold r s t) :
    PWS.LKStar.Compound.Fold (plains r) (plains s) (plains t) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (plain_add a) ih

/-! ## Erasures -/

lemma cell_balanced (x : FCell ι) :
    Balanced K (cell x) ↔ PWS.LKStar.Compound.Balanced K x := by
  cases x with
  | gap => rfl
  | hit v =>
    unfold Balanced PWS.LKStar.Compound.Balanced
    change (∀ p ∈ demands (formula v.1) (tree v.1 v.2),_) ↔ _
    rw [demands_tree]
    rfl

lemma plain_balanced (a : Cell ι) :
    PWS.LKStar.Compound.Balanced K (plain a) ↔ Balanced K a := by
  cases a with
  | gap => rfl
  | hit v =>
    unfold Balanced PWS.LKStar.Compound.Balanced
    change (∀ p ∈ PWS.LKStar.Compound.demands (shape v.1) (trim v.1 v.2),_) ↔ _
    rw [demands_trim]
    rfl

lemma cells_survivor (x : FCell ι) (l : List (FCell ι)) :
    survivor (cell x) (cells l) = PWS.LKStar.Compound.survivor x l := by
  ext i
  refine exists_congr fun K => and_congr_left fun _ => and_congr ?_ ?_
  · rw [cell_draw]; rfl
  · simp only [cells,List.forall_mem_map,cell_balanced]

lemma plains_survivor (a : Cell ι) (r : Row ι) :
    PWS.LKStar.Compound.survivor (plain a) (plains r) = survivor a r := by
  ext i
  refine exists_congr fun K => and_congr_left fun _ => and_congr ?_ ?_
  · rw [plain_draw]; rfl
  · simp only [plains,List.forall_mem_map,plain_balanced]

lemma cell_slice (h : PWS.LKStar.Compound.Slice K x y) : Slice K (cell x) (cell y) := by
  induction h with
  | gap A => exact .gap _
  | lit a b i =>
    have k := Slice.lit (K:=K) a b i
    split
    · rwa [ite_eq_left ‹i ∈ K›] at k
    · rwa [ite_eq_right ‹i ∉ K›] at k
  | par _ _ i j => rw [cell_par,cell_par]; exact .par i j
  | tensor _ _ i j => exact .tensor i j
  | drop _ _ i j => exact .drop i j
  | plus a b _ _ i j => exact .plus (cell_add a) (cell_add b) i j

lemma plain_slice (h : Slice K a b) : PWS.LKStar.Compound.Slice K (plain a) (plain b) := by
  induction h with
  | gap A => exact .gap _
  | lit a b i =>
    have k := PWS.LKStar.Compound.Slice.lit (K:=K) a b i
    split
    · rwa [ite_eq_left ‹i ∈ K›] at k
    · rwa [ite_eq_right ‹i ∉ K›] at k
  | one i =>
    have k := PWS.LKStar.Compound.Slice.lit (K:=K) 0 false i
    split
    · rwa [ite_eq_left ‹i ∈ K›] at k
    · rwa [ite_eq_right ‹i ∉ K›] at k
  | par _ _ i j => rw [plain_par,plain_par]; exact .par i j
  | tensor _ _ i j => exact .tensor i j
  | drop _ _ i j => exact .drop i j
  | plus a b _ _ i j => exact .plus (plain_add a) (plain_add b) i j

lemma cells_prune (h : PWS.LKStar.Compound.Prune x l m) : Prune (cell x) (cells l) (cells m) := by
  unfold Prune
  rw [cells_survivor]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (h.imp fun _ _ => cell_slice))

lemma plains_prune (h : Prune a r s) :
    PWS.LKStar.Compound.Prune (plain a) (plains r) (plains s) := by
  unfold PWS.LKStar.Compound.Prune
  rw [plains_survivor]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (h.imp fun _ _ => plain_slice))

end PWS.LKStar.Units.Structural.Compound.Free
