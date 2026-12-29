import ProofsWithoutSyntax.LKStarG10Normal
import ProofsWithoutSyntax.LKStarG6Unused
import ProofsWithoutSyntax.LKStarG6MFExamples
import ProofsWithoutSyntax.LKStarMFExamples
import ProofsWithoutSyntax.LKStarUnitImageExamples
import ProofsWithoutSyntax.LKStarUnitImageReject
import ProofsWithoutSyntax.LKStarUnitDExamples

/-!
# Uses of the quotient (G10, worked examples)

This file only imports the theorem and applies it.

1. `permuted`: two different LK\* proofs that differ by a permutation have one class.
2. `erased`: two proofs of LK\*W, with 4 and 3 rules, have one class and no permutation joins them.
3. `outside`: a Hughes proof that is the class of no proof, of any calculus here.
4. `unhit`: an unused conjunction decides whether a proof without Mix exists.
5. `twice_truth`: two vertices of one colour each over the same ⊤.
6. `orders`: four classes and two classes for the two orders of one tree.
7. `transported`: one proof followed through every map between the calculi.
8. `swapped`: exchanging two equal formulas of a sequent changes the class.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unified.Worked

open PWS.LKStar.Formula
open Perm (Addr ASeq PT URule Proves)
open Image

/-! ## 1. Permutations -/

def first : PT := .un (.or₀ (lit 1 false)) [0] (.un (.or₀ (lit 1 false)) [1] (.ax [0,0] [0,1] 0))
def second : PT := .un (.or₀ (lit 1 false)) [1] (.un (.or₀ (lit 1 false)) [0] (.ax [0,0] [0,1] 0))

theorem first_proves : Proves first first.concl := by
  refine ⟨?_,rfl,?_⟩
  · simp [first,PT.WF,PT.concl,Perm.unOp,Perm.axOp,URule.seq,URule.digits]
  have len (x) (h : first.concl x ≠ none) : x.length = 1 := by
    simp [first,PT.concl,Perm.unOp,Perm.axOp,URule.seq,URule.digits] at h
    split_ifs at h <;> simp_all
  exact fun x y a b l => l.eq_of_length ((len x a).trans (len y b).symm)

theorem step : Perm.Step first second :=
  .root (.uu (by constructor <;> decide) ⟨first_proves.1,first_proves.2.2⟩)

theorem second_proves : Proves second first.concl := step.proves_iff.mp first_proves

/-- The two trees are different, and their classes are equal on both sides. -/
theorem permuted : first ≠ second ∧
    let S := strong first.concl first_proves.2.2
    S.proof ⟨first,first_proves⟩ = S.proof ⟨second,second_proves⟩ ∧
    S.classes (S.proof ⟨first,first_proves⟩) = S.classes (S.proof ⟨second,second_proves⟩) := by
  refine ⟨by simp [first,second],?_⟩
  have e : (strong first.concl first_proves.2.2).proof ⟨first,first_proves⟩ =
      (strong first.concl first_proves.2.2).proof ⟨second,second_proves⟩ :=
    System.proof_eq.mpr (.rel _ _ step)
  exact ⟨e,congrArg _ e⟩

/-! ## 2. Marked erasure -/

open Weak.Marked.Tests (U V proves_U proves_V four_three)

theorem finite_of {Γ : ASeq} {p : Weak.WPT} (h : Weak.WProves p Γ) : Finitary Γ :=
  ⟨h.2.2,(Weak.candidates p).finite_toSet.subset fun _ m => Weak.covered (by rw [h.2.1]; exact m)⟩

/-- The left proof has a conjunction rule and the right proof has none. Marks erase it. The
permutations of G4 keep the number of rules, so they cannot join the two proofs. -/
theorem erased : MixFree.nodes U = 4 ∧ MixFree.nodes V = 3 ∧
    (weak U.concl (finite_of proves_U)).proof ⟨U,proves_U⟩ =
      (weak U.concl (finite_of proves_U)).proof ⟨V,proves_V⟩ ∧
    (weakFree U.concl (finite_of proves_U)).proof ⟨⟨U,proves_U⟩,rfl⟩ =
      (weakFree U.concl (finite_of proves_U)).proof ⟨⟨V,proves_V⟩,rfl⟩ ∧
    ¬Weak.Marked.OldPath U.concl (Weak.Marked.embed U) (Weak.Marked.embed V) := by
  obtain ⟨a,b,_,_,_,i,n,_⟩ := four_three
  exact ⟨a,b,System.proof_eq.mpr (((weak _ (finite_of proves_U)).kernel ⟨U,proves_U⟩
    ⟨V,proves_V⟩).mp i),System.proof_eq.mpr (((weakFree _ (finite_of proves_U)).kernel
    ⟨⟨U,proves_U⟩,rfl⟩ ⟨⟨V,proves_V⟩,rfl⟩).mp i),n⟩

/-! ## 3. A Hughes proof outside the image -/

open Image.Examples (given rhs right_fails)

/-- It is a genuine combinatorial proof of a valid sequent. The sequent has other proofs. -/
theorem outside : let h := Finitary.list (Image.Examples.D :: Image.Examples.negs)
    Valid (listTarget (Image.Examples.D :: Image.Examples.negs)) ∧
    ¬(full _ h).test (given rhs) ∧ ¬(weak _ h).test (given rhs) ∧
    ¬(strong _ h.inc).test (given rhs) ∧
    (¬∃ p : (full _ h).Proof, (given rhs).toData.Iso ((full _ h).cp p).toData) ∧
    Nonempty (full _ h).Proof := by
  intro h
  have v := (hughes h).mpr ⟨given rhs⟩
  exact ⟨v,right_fails,right_fails,fun t => right_fails t.2,
    fun e => right_fails (((full _ h).image _).mp e),(paper_iff h).mp v⟩

/-! ## 4. An unhit conjunction -/

open Image.MixExamples (four five four_proves four_rejected five_accepted)
open MixFree.Obstruction (P proves_P targetSeq)

/-- Both graphs consist of two separate links, so their cores need one Mix. The first target has
no conjunction and no Mix-free proof. The second has an unused conjunction, whose rule can join
the two links. -/
theorem unhit : ∃ (h : Finitary Image.MixExamples.twoAxioms.concl) (k : Finitary targetSeq),
    (full _ h).test four ∧ ¬(fullFree _ h).test four ∧ ¬(weakFree _ h).test four ∧
    (¬∃ u, (five.h u).z = [4]) ∧
    (full _ k).test five ∧ (fullFree _ k).test five ∧ (weakFree _ k).test five ∧
    ¬(weakCore _ k).test five := by
  have h : Finitary Image.MixExamples.twoAxioms.concl :=
    ⟨four_proves.2.2,roots_finite _⟩
  have k : Finitary targetSeq := finite_of proves_P
  obtain ⟨c,j,_,w,f⟩ := four_rejected
  obtain ⟨_,n,d,i,_,_,a,b⟩ := five_accepted
  have t := (weak_image_mixfree_iff k.inc k.fin five).mp a
  refine ⟨h,k,?_,?_,?_,n,t.1,t,t,?_⟩
  · exact ((strong _ h.inc).test_cp ⟨_,four_proves⟩).2
  · exact fun e => f ((full_image_mixfree_iff h.inc h.fin four).mpr e)
  · exact fun e => w ((weak_image_mixfree_iff h.inc h.fin four).mpr e)
  · rintro ⟨_,e⟩
    rw [d,i] at e
    omega

/-! ## 6. Two orders -/

open CutTree.Example (e f diagram) in
theorem orders :
    {c | Tree.Graphs diagram [e,f] Tree.example_graphs c}.ncard = 4 ∧
    {c | Tree.Graphs diagram [f,e] Tree.example_graphs c}.ncard = 2 := Tree.order_counts

/-! ## 7. Transport

One LK\* derivation with a list conclusion, followed to addresses, to LK\*W, to full LK and to
full LK with units. Every square with the quotient equivalences commutes. -/

abbrev line : Seq := [lit 0 false,lit 0 true]
def link : Deriv line := .ax 0

theorem transported :
    let h := Finitary.list line
    let a := ((star line).along (slotsRelabel line)).proof link
    let b := (starStrong line).onProofs a
    let c := (strongWeak _ h).onProofs b
    let d := (weakFull _ h).onProofs c
    (strong _ h.inc).classes b = (starStrong line).onGraphs
      (((star line).along (slotsRelabel line)).classes a) ∧
    (weak _ h).classes c = (strongWeak _ h).onGraphs ((strong _ h.inc).classes b) ∧
    (full _ h).classes d = (weakFull _ h).onGraphs ((weak _ h).classes c) ∧
    (full _ h).classes d = (full _ h).graph ((slotsRelabel line).push (toCombinatorialProof link))
      ((full _ h).test_congr (X:=((full _ h).cp ((weakFull _ h).map
        ((strongWeak _ h).map ((starStrong line).map link))))) (iso_trans
          (iso_symm ((weakFull _ h).same _)) (iso_trans (iso_symm ((strongWeak _ h).same _))
            (iso_symm ((starStrong line).same link)))) |>.mp ((full _ h).test_cp _)) := by
  intro h a b c d
  refine ⟨(starStrong line).square a,(strongWeak _ h).square b,(weakFull _ h).square c,?_⟩
  exact System.graph_eq.mpr (iso_trans (iso_symm ((weakFull _ h).same _))
    (iso_trans (iso_symm ((strongWeak _ h).same _)) (iso_symm ((starStrong line).same link))))

theorem transported_units (Γ : ASeq) (h : Finitary Γ)
    (a : ((full Γ h).along (Units.Unified.freeRelabel Γ)).ProofClass) :
    (Units.Unified.full _ (Units.Unified.finitary_free h)).classes
      ((Units.Unified.fromFree Γ h).onProofs a) =
      (Units.Unified.fromFree Γ h).onGraphs
        (((full Γ h).along (Units.Unified.freeRelabel Γ)).classes a) :=
  (Units.Unified.fromFree Γ h).square a

/-! ## 8. Equal occurrences are not interchangeable -/

/-- The sequent p, p̄, p. -/
abbrev equal : Seq := [lit 0 false,lit 0 true,lit 0 false]

/-- A link between p̄ and the first p. -/
def early : Listed equal :=
  Image.Examples.pair (Δ:=equal) (fun b => if b then Sum.inr (Sum.inl ()) else Sum.inl ()) rfl rfl
    (by rintro (_|_) (⟨⟩|(⟨⟩|(⟨⟩|x))) h <;> first
      | exact h | exact (seqGraph equal).G.irrefl h)

/-- Exchange the two occurrences of p. This keeps the edges and the labels. -/
def exchange : Relabel (seqGraph equal).G (seqGraph equal).label
    (seqGraph equal).G (seqGraph equal).label where
  e := {
    toFun := fun | .inl _ => .inr (.inr (.inl ())) | .inr (.inl _) => .inr (.inl ())
                 | .inr (.inr (.inl _)) => .inl () | .inr (.inr (.inr x)) => x.elim
    invFun := fun | .inl _ => .inr (.inr (.inl ())) | .inr (.inl _) => .inr (.inl ())
                  | .inr (.inr (.inl _)) => .inl () | .inr (.inr (.inr x)) => x.elim
    left_inv := by rintro (⟨⟩|⟨⟩|⟨⟩|x) <;> first | rfl | exact x.elim
    right_inv := by rintro (⟨⟩|⟨⟩|⟨⟩|x) <;> first | rfl | exact x.elim }
  adj := by
    have none : ∀ x y, ¬(seqGraph equal).G.Adj x y := by
      rintro (⟨⟩|⟨⟩|⟨⟩|x) (⟨⟩|⟨⟩|⟨⟩|y) h <;> first
        | exact h | exact (seqGraph equal).G.irrefl h
    exact fun x y => iff_of_false (none _ _) (none _ _)
  label := by rintro (⟨⟩|⟨⟩|⟨⟩|x) <;> first | rfl | exact x.elim

/-- On literals the test is empty. -/
theorem equal_join (X : Annals (listTarget equal)) : JoinOK X := by
  intro z A m
  have k := listTarget_mem m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k
  obtain rfl | rfl | rfl := k <;> trivial

/-- Both graphs are translations of proofs of LK\*W, and the relabelling is an isomorphism of
targets. The classes are still different. Isomorphism over the target fixes every occurrence. -/
theorem swapped : let S := weak _ (Finitary.list equal)
    let r := slotsRelabel equal
    ∃ p q : S.Proof, (r.push early).toData.Iso (S.cp p).toData ∧
      (r.push (exchange.push early)).toData.Iso (S.cp q).toData ∧ S.proof p ≠ S.proof q := by
  intro S r
  obtain ⟨p,i⟩ := (S.image (r.push early)).mpr (equal_join _)
  obtain ⟨q,j⟩ := (S.image (r.push (exchange.push early))).mpr (equal_join _)
  refine ⟨p,q,i,j,fun e => ?_⟩
  have k := iso_trans i (iso_trans ((S.kernel p q).mpr (System.proof_eq.mp e)) (iso_symm j))
  obtain ⟨g,_,_,c⟩ := r.push_iso.mp k
  have a : exchange.e (early.h (g ((),false))) = Sum.inl () := c ((),false)
  generalize g ((),false) = u at a
  obtain ⟨_,_|_⟩ := u <;> cases a

end PWS.LKStar.Unified.Worked

namespace PWS.LKStar.Units.Unified.Worked

open PWS.LKStar.Units.Formula
open Units.Image (address listTarget)
open Units.Image.Examples (doubled doubled_tests)
open Structural (narrow wide)
open PWS.LKStar.Unified (System)
open PWS.LKStar.Image (iso_symm iso_trans)

/-! ## 5. Multiplicity of truth -/

/-- Two vertices of one colour each lie over the same ⊤. This is a proof of full LK that uses
contraction on ⊤. It is none of LK\*W, and none without Mix. The proof with one vertex has
another class. -/
theorem twice_truth : let h := Finitary.list [top]
    (full _ h).test (address doubled) ∧ (@weak wide _ h).test (address doubled) ∧
    ¬(@weak narrow _ h).test (address doubled) ∧ ¬(fullFree _ h).test (address doubled) ∧
    ∃ p : (full _ h).Proof, Units.Image.singles p.cp = 1 ∧
      Units.Image.singles (address doubled) = 2 ∧
      ¬(address doubled).toData.Iso ((full _ h).cp p).toData := by
  intro h
  obtain ⟨_,j,u⟩ := doubled_tests
  obtain ⟨_,a,_,_,b,_⟩ := Units.Image.Examples.profile (Δ:=[top]) .one (a:=0) (b:=1) (j:=0) (k:=0)
    rfl (by decide) rfl rfl
  obtain ⟨p,i⟩ := ((full _ h).image _).mpr a
  have one : Units.Image.singles p.cp = 1 := (Units.Image.singles_iso i).symm.trans b
  have two : Units.Image.singles (address doubled) = 2 := by
    have all : {x | ((address doubled).h x).label = .one} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Units.Image.slots_label _
    change Set.ncard {x | ((address doubled).h x).label = .one} = 2
    rw [all,Set.ncard_univ]
    change Nat.card Bool = 2
    simp
  refine ⟨j,⟨j,fun e => absurd e (by simp)⟩,fun t => u (t.2 rfl),fun t => ?_,p,one,two,fun i => ?_⟩
  · exact Structural.Image.Examples.doubled_needs_mix
      ((Structural.Image.full_image_mixfree_iff h.inc h.fin _).mpr t)
  · have := (Units.Image.singles_iso i).symm.trans two
    exact absurd (one.symm.trans this) (by decide)

/-! ## 7. Transport, with units

One LK\* proof with units followed through every map: from lists to addresses, to LK\*W, to full LK,
and from LK\*W with contraction on ⊤ to full LK. The last class is that of the first graph. -/

theorem transported_star (Δ : Seq) (p : Deriv Δ) :
    let h := Finitary.list Δ
    let a := ((star Δ).along (slotsRelabel Δ)).proof p
    let b := (starStrong Δ).onProofs a
    let c := (@strongWeak narrow _ h).onProofs b
    let d := (weakFull _ h).onProofs c
    (@strong narrow _ h.inc).classes b = (starStrong Δ).onGraphs
      (((star Δ).along (slotsRelabel Δ)).classes a) ∧
    (@weak narrow _ h).classes c = (@strongWeak narrow _ h).onGraphs
      ((@strong narrow _ h.inc).classes b) ∧
    (full _ h).classes d = (weakFull _ h).onGraphs ((@weak narrow _ h).classes c) ∧
    ∃ t, (full _ h).classes d = (full _ h).graph ((slotsRelabel Δ).push (toCombinatorialProof p)) t := by
  intro h a b c d
  have i := iso_trans ((starStrong Δ).same p) (iso_trans ((@strongWeak narrow _ h).same _)
    ((weakFull _ h).same _))
  exact ⟨(starStrong Δ).square a,(@strongWeak narrow _ h).square b,(weakFull _ h).square c,
    ((full _ h).test_congr i).mpr ((full _ h).test_cp _),System.graph_eq.mpr (iso_symm i)⟩

theorem transported_wide {Γ : Structural.Perm.ASeq} (h : Finitary Γ)
    (a : (@weak wide Γ h).ProofClass) :
    (full Γ h).classes ((wideFull Γ h).onProofs a) =
      (wideFull Γ h).onGraphs ((@weak wide Γ h).classes a) ∧
    (wideFull Γ h).onProofs a = wideFullEquiv Γ h a :=
  ⟨(wideFull Γ h).square a,rfl⟩

end PWS.LKStar.Units.Unified.Worked
