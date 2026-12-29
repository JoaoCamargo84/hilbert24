import ProofsWithoutSyntax.LKStarUnitEGentzenPaint
import ProofsWithoutSyntax.LKStarUnitDFExcEq

/-! Local tensor demands coincide with the full LK skew-lifting test. -/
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

variable {K : Set ℕ} {x y z : Slot} {l m : Rows} {a b : Val ℕ}
  {name : ℕ → Option ℕ}

lemma demands_glue (A : Formula) (s t : Tree ℕ A) :
    demands A (Atomic.glue A s t) = demands A s ∪ demands A t := by
  induction A with
  | top | lit => simp [demands]
  | bot => exact nomatch s
  | conj =>
    ext u
    simp only [Atomic.glue,demands,Expansion.plus,Set.mem_ofPred_eq,Set.mem_union,
      Multiset.mem_add]
    grind
  | disj A B i j =>
    cases s <;> cases t <;> simp only [Atomic.glue,demands,i,j] <;>
      ext <;> simp only [Set.mem_union] <;> tauto

lemma need_add (u : AddCell x y z) : z.need = x.need ∪ y.need := by
  cases u with
  | left | right => simp [Cell.need]
  | plus => exact demands_glue ..

lemma need_par (x y : Slot) : (par x y).need = x.need ∪ y.need := by
  cases x <;> cases y <;> simp [par,Cell.need,demands,left,right,both]

lemma need_tensor (a b : Val ℕ) : (hit (Perm.andVal a b)).need =
    {(graph a,graph b)} ∪ (hit a).need ∪ (hit b).need := by
  ext p
  simp [Perm.andVal,Expansion.one,Cell.need,demands,graph,or_assoc]

lemma balanced_and : Balanced K (hit (Perm.andVal a b)) ↔
    Balanced K (hit a) ∧ Balanced K (hit b) ∧ (touches K (graph a) ↔ touches K (graph b)) := by
  simp only [Balanced,need_tensor,Set.forall_mem_union,Set.forall_mem_singleton]
  tauto

lemma balanced_join (e : z.need = x.need ∪ y.need) :
    Balanced K z ↔ Balanced K x ∧ Balanced K y := by
  simp only [Balanced,e,Set.forall_mem_union]

lemma demands_active (A : Formula) (s : Tree ℕ A) (p : Graph ℕ × Graph ℕ)
    (h : p ∈ demands A s) : p.1.Active ∧ p.2.Active := by
  induction A with
  | top | lit => cases h
  | bot => exact nomatch s
  | conj A B i j =>
    obtain ⟨t,_,rfl|e|e⟩ := h
    · exact ⟨extract_nonempty _ _,extract_nonempty _ _⟩
    · exact i _ e
    · exact j _ e
  | disj A B i j =>
    cases s with
    | left => exact i _ h
    | right => exact j _ h
    | both => exact Or.elim h (i _) (j _)

lemma balanced_all (x : Slot) : Balanced Set.univ x := by
  intro p h
  cases x with
  | gap => cases h
  | hit v =>
    obtain ⟨a,b⟩ := demands_active v.1 v.2 p h
    simpa only [touches,keep_all] using iff_of_true a b

/-- Agreement for all possible choices of surviving wire names. -/
def Accurate (x : Slot) : Prop :=
  ∀ K : Set ℕ, Weak.Skew x.ty (keep K x.draw) ↔ Balanced K x

lemma Accurate.gap (A : Formula) : Accurate (gap A) := by
  intro K
  rw [Cell.draw,keep_empty]
  exact iff_of_true empty_lifts (fun _ h => by cases h)

lemma Accurate.atom (a i : ℕ) (b : Bool) : Accurate (hit (Wide.atom a b i)) :=
  fun _ => iff_of_true (Weak.skew_lit a b _) (fun _ h => by cases h)

lemma Accurate.truth (i : ℕ) : Accurate (hit (Wide.truth i)) :=
  fun _ => iff_of_true (Weak.skew_top _) (fun _ h => by cases h)

lemma Accurate.par (u : Accurate x) (v : Accurate y)
    (a : Weak.Typed name x.ty x.draw) (b : Weak.Typed name y.ty y.draw)
    (d : (Compound.par x y).draw.support.Nodup) : Accurate (Compound.par x y) := by
  intro K
  rw [par_draw] at d
  rw [par_ty,par_draw,balanced_join (need_par _ _),← u K,← v K]
  simpa only [Weak.Pass,Set.notMem_empty,not_false_eq_true,implies_true,and_true] using
    Weak.pass_or (S:=∅) (K:=K) (x:=[]) a b d

lemma Accurate.add (u : Accurate x) (v : Accurate y) (r : AddCell x y z)
    (a : Weak.Typed name x.ty x.draw) (b : Weak.Typed name y.ty y.draw)
    (d : z.draw.support.Nodup) : Accurate z := by
  intro K
  rw [r.draw] at d
  rw [r.types.2,r.draw,balanced_join (need_add r),← u K,← v K,← r.types.1]
  rw [← r.types.1] at b
  simpa only [Weak.Pass,Set.notMem_empty,not_false_eq_true,implies_true,and_true] using
    Weak.pass_merge (S:=∅) (K:=K) (x:=[]) a b d

lemma Accurate.tensor (u : Accurate (hit a)) (v : Accurate (hit b))
    (g : Weak.Typed name a.1 (graph a)) (k : Weak.Typed name b.1 (graph b))
    (d : (graph (Perm.andVal a b)).support.Nodup) : Accurate (hit (Perm.andVal a b)) := by
  intro K
  rw [graph_and] at d
  rw [balanced_and,← u K,← v K,Cell.draw,graph_and]
  simpa only [Weak.Pass,Set.notMem_empty,not_false_eq_true,implies_true,and_true] using!
    Weak.pass_and (S:=∅) (K:=K) (x:=[]) g k d

end PWS.LKStar.Units.Structural.Gentzen
