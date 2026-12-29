import ProofsWithoutSyntax.LKStarG6MFEliminate
import ProofsWithoutSyntax.LKStarG6Brackets

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image
open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (WPT WProves WGood)

variable {Γ : ASeq} {X : Annals Γ}

/-! ## Fixed-target acceptance and rejection examples -/
namespace MixExamples

open MixFree
open MixFree.Obstruction (P proves_P targetSeq a five_node_pair)

abbrev StrongAt (X : Annals Γ) (k : ℕ) :=
  ∃ (t : PT) (ht : Perm.Proves t Γ), mixes t = k ∧ X.toData.Iso (strongProof ht).toData

abbrev WeakFree (X : Annals Γ) :=
  ∃ (p : WPT) (hp : WProves p Γ), wMixes p = 0 ∧
    X.toData.Iso (Weak.toCombinatorialProof hp).toData

abbrev FullFree (X : Annals Γ) :=
  ∃ (p : Weak.Full.FPT) (hp : Weak.Full.FProves p Γ) (op : p.Ordinary),
    Weak.Full.fMixes p = 0 ∧ X.toData.Iso (Weak.Full.toCombinatorialProof hp op).toData

lemma unique_count {k : ℕ} (hi : Perm.Incomp Γ) (e : StrongAt X k) (n : ℕ) :
    StrongAt X n ↔ n = k := by
  have a := ((strong_image_mixes_iff hi X k).mp e).2.2
  refine ⟨fun m => ?_,fun h => h.symm ▸ e⟩
  have b := ((strong_image_mixes_iff hi X n).mp m).2.2
  omega

def twoAxioms : PT := .mix (.ax [0] [1] 0) (.ax [2] [3] 1)

/-- The five-node example collects to exactly the two independent axioms. -/
lemma five_core : Weak.core P = twoAxioms := by
  apply Option.some.inj
  rw [← Weak.ε_core]
  simp [Weak.ε, Weak.excise, P, Obstruction.connect, Obstruction.D, Obstruction.E,
    Weak.prune, Weak.Part.concl, Weak.Part.join, Weak.Part.proof, Weak.force,
    PT.concl, Perm.axOp, twoAxioms]

lemma four_proves : Perm.Proves twoAxioms twoAxioms.concl :=
  five_core ▸ Weak.core_proves proves_P.good

abbrev four := strongProof four_proves

lemma four_literals : ¬ HasConj twoAxioms.concl := by
  rintro ⟨z,D,m,w⟩
  simp only [twoAxioms,PT.concl,Perm.mixOp,Perm.axOp] at m
  split_ifs at m <;> cases m <;> exact w

theorem four_rejected : Nat.card four.W = 4 ∧ joins four = 0 ∧
    (∀ k, StrongAt four k ↔ k = 1) ∧ ¬ WeakFree four ∧ ¬ FullFree four := by
  have c : Nat.card four.W = 4 := by
    obtain ⟨e,_⟩ := strong_data four_proves
    rw [Nat.card_congr e.symm]
    change Nat.card ((Unit ⊕ Unit) × Bool) = 4
    simp
  have b := strong_balance (X:=four) four_proves (iso_refl _)
  rw [show mixes twoAxioms = 1 from rfl] at b
  have n : ¬ WeakFree four := by
    rintro ⟨p,h,m,i⟩
    have e := two_vertices h four_literals m i
    omega
  exact ⟨c,by omega,unique_count four_proves.2.2 ⟨_,four_proves,rfl,iso_refl _⟩,
    n,fun w => n ((full_weak_mixfree four).mp w)⟩

abbrev five := Weak.toCombinatorialProof proves_P

/-- One new, unhit ∧ root gives the same two couples a Mix-free
realization. Its strong core still uses one Mix. -/
theorem five_accepted :
    HasConj targetSeq ∧ (¬ ∃ u, (five.h u).z = [4]) ∧
    Nat.card five.W = 4 ∧ joins five = 0 ∧ coreMixes P = 1 ∧
    (∀ k, ¬ StrongAt five k) ∧ WeakFree five ∧ FullFree five := by
  have h : HasConj targetSeq := ⟨[4],.conj a a,rfl,trivial⟩
  have n : ¬ ∃ u, (five.h u).z = [4] := by
    intro m
    have e := ((core_decode proves_P).live [4]).mpr m
    rw [coreNet,ne_eq,Perm.annotate_eq_none,five_core] at e
    exact e rfl
  have c : Nat.card five.W = 4 := by
    obtain ⟨e,_⟩ := trace_core proves_P five_core (Equiv.refl _)
    rw [Nat.card_congr e.symm]
    change Nat.card ((Unit ⊕ Unit) × Bool) = 4
    simp
  have m := five_node_pair.2.2.2.2.1
  have b := weak_balance (X:=five) proves_P (iso_refl _)
  have w : WeakFree five := ⟨P,proves_P,rfl,iso_refl _⟩
  refine ⟨h,n,c,by omega,m,?_,w,(full_weak_mixfree five).mpr w⟩
  intro k e
  exact n (((strong_image_mixes_iff proves_P.2.2 five k).mp e).1 [4] (by decide))

/-- The failed G6 rebracketing test still rejects all three calculi. -/
theorem bad_brackets :
    HasConj (Examples.target Examples.D) ∧
    (∀ k, ¬ StrongAt (Examples.given Examples.rhs) k) ∧
    ¬ WeakFree (Examples.given Examples.rhs) ∧ ¬ FullFree (Examples.given Examples.rhs) := by
  have hi := list_incomp (Examples.D :: Examples.negs)
  have hf := Examples.finite Examples.D
  exact ⟨⟨[0],Examples.D,rfl,trivial⟩,
    fun k w => Examples.right_fails ((strong_image_mixes_iff hi _ k).mp w).2.1,
    fun w => Examples.right_fails ((weak_image_mixfree_iff hi hf _).mp w).1,
    fun w => Examples.right_fails ((full_image_mixfree_iff hi hf _).mp w).1⟩

/-- A fixed list input supplies the finite support and an exact count
before any Mix elimination. -/
lemma from_list {Δ : Seq} (p : Deriv Δ) (h : HasConj (listTarget Δ)) :
    (∀ k, StrongAt (address (toCombinatorialProof p)) k ↔ k = derivMixes p) ∧
    WeakFree (address (toCombinatorialProof p)) ∧ FullFree (address (toCombinatorialProof p)) := by
  have hi := list_incomp Δ
  have hf : (rootsOf (listTarget Δ)).Finite := by
    rw [← (erase_proves p).2.1]
    exact roots_finite _
  have s : StrongAt (address (toCombinatorialProof p)) (derivMixes p) :=
    ⟨_,erase_proves p,mixes_erase p,erase_data p⟩
  have j := ((strong_image_mixes_iff hi _ _).mp s).2.1
  exact ⟨unique_count hi s,(weak_image_mixfree_iff hi hf _).mpr ⟨j,.inl h⟩,
    (full_image_mixfree_iff hi hf _).mpr ⟨j,.inl h⟩⟩

abbrev hiddenFormula :=
  disj (lit 0 false) (disj (lit 3 false) (conj (lit 3 false) (lit 3 false)))

abbrev hiddenSeq : Seq :=
  [hiddenFormula, lit 0 true, lit 1 false, lit 1 true, lit 2 false, lit 2 true]

def hiddenProof : Deriv hiddenSeq :=
  .or₀ _ (.mix (.ax 0) (.mix (.ax 1) (.ax 2)))

abbrev hidden := address (toCombinatorialProof hiddenProof)

/-- The root is hit but its entire right disjunct has an atom absent from
the three axiom pairs. -/
lemma hidden_path (u : hidden.W) (h : (hidden.h u).z = [0]) :
    (hidden.h u).path = [false] := by
  have n : (hidden.h u).label ≠ .pos 3 := by
    change (slotsEquiv hiddenSeq (leaf hiddenProof u)).label ≠ _
    clear h
    intro k
    have q := ((slots_label (Δ:=hiddenSeq) (leaf hiddenProof u)).trans
      (leaf_label hiddenProof u)).symm.trans k
    change Token (Unit ⊕ (Unit ⊕ Unit)) at u
    rcases u with ⟨(_|(_|_)),(_|_)⟩ <;> cases q
  generalize hidden.h u = y at *
  obtain ⟨z,A,m,v⟩ := y
  change z = [0] at h
  subst z
  change some hiddenFormula = some A at m
  cases m
  change Unit ⊕ (Unit ⊕ (Unit ⊕ Unit)) at v
  rcases v with _|(_|(_|_))
  · rfl
  all_goals exact (n rfl).elim

theorem hidden_accepted : Covers hidden ∧ joins hidden = 0 ∧
    (∀ k, StrongAt hidden k ↔ k = 2) ∧ WeakFree hidden ∧ FullFree hidden := by
  have c : Nat.card (toCombinatorialProof hiddenProof).W = 6 := by
    change Nat.card ((Unit ⊕ (Unit ⊕ Unit)) × Bool) = 6
    simp
  have b := list_balance (p:=hiddenProof) (X:=toCombinatorialProof hiddenProof) (iso_refl _)
  rw [c,show derivMixes hiddenProof = 2 from rfl] at b
  have w := from_list hiddenProof ⟨[0],hiddenFormula,rfl,.inr (.inr trivial)⟩
  exact ⟨((strong_image_mixes_iff (list_incomp _) hidden 2).mp ((w.1 2).mpr rfl)).1,
    by change joins (address (toCombinatorialProof hiddenProof)) = 0; omega,w⟩

abbrev tensor := conj (lit 0 false) (lit 1 false)
def oneTensor : Deriv [tensor,lit 0 true,lit 1 true] := .and (.ax 0) (.ax 1)

def contractedProof : Deriv [tensor,lit 0 true,lit 1 true,lit 0 true,lit 1 true] :=
  .ctr .tensor (.ex (.keep .here) (.ex (.keep (.keep .here)) (.mix oneTensor oneTensor)))

abbrev contracted := address (toCombinatorialProof contractedProof)

/-- Just one conjunction occurrence in the target, with two components. -/
theorem contracted_accepted : joins contracted = 2 ∧
    (∀ k, StrongAt contracted k ↔ k = 1) ∧ WeakFree contracted ∧ FullFree contracted := by
  have c : Nat.card (toCombinatorialProof contractedProof).W = 8 := by
    change Nat.card (((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) × Bool) = 8
    simp
  have b := list_balance (p:=contractedProof) (X:=toCombinatorialProof contractedProof)
    (iso_refl _)
  rw [c,show derivMixes contractedProof = 1 from rfl] at b
  refine ⟨?_,from_list contractedProof ⟨[0],tensor,rfl,trivial⟩⟩
  change joins (address (toCombinatorialProof contractedProof)) = 2
  omega

end MixExamples

end PWS.LKStar.Image
