import ProofsWithoutSyntax.LKStarUnitDMixFree
import ProofsWithoutSyntax.LKStarUnitImageReject

/-! Separation and direct traces at the constants. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Image
open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Image (Annals Listed listTarget list_incomp address slots_enum)

lemma finite_list (Δ : Seq) : FiniteRoots (listTarget Δ) := by
  have e := slots_enum (Δ := Δ) (Units.Perm.roots_length _) (Units.Perm.nice_roots _).nodup
  exact (List.finite_toSet (Units.Perm.roots Δ.length)).subset fun z k => (e.2 z).mpr k

theorem weak_list_iff {Δ : Seq} (X : Listed Δ) :
    @Realizable (listTarget Δ) narrow (address X) ↔
    Units.Image.ListJoinOK X ∧ Units.Image.ListUnitOK X :=
  weak_image_iff (list_incomp Δ) (finite_list Δ) _

theorem full_list_iff {Δ : Seq} (X : Listed Δ) :
    FullRealizable (address X) ↔ Units.Image.ListJoinOK X :=
  full_image_iff (list_incomp Δ) (finite_list Δ) _

namespace Examples
open PWS.LKStar.Units.Image.Examples (doubled doubled_tests star star_tests tensorTop root)
open PWS.LKStar.Units.Image (pairs singles Signing Matches)
open PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Full
open PWS.LKStar.Weak (Record Edge)
open Graph

theorem separation : FullRealizable (address doubled) ∧
    ¬ @Realizable _ narrow (address doubled) :=
  ⟨(full_list_iff _).mpr doubled_tests.2.1,
    fun a => doubled_tests.2.2 ((weak_list_iff _).mp a).2⟩

theorem fan_separation : FullMixFreeRealizable (address star) ∧
    ¬ @Realizable _ narrow (address star) := by
  refine ⟨(full_image_mixfree_iff (list_incomp _) (finite_list _) _).mpr
    ⟨star_tests.2.1,Or.inl ⟨[0],tensorTop,root _,trivial⟩⟩,?_⟩
  exact fun h => star_tests.2.2 ((weak_list_iff _).mp h).2

def two : PT := .un .ctr [0] (.mix (.one [2,0]) (.one [3,0]))

lemma two_proves : Proves two (listTarget [top]) := by
  refine ⟨?_,?_,list_incomp _⟩
  · simp [two,PT.WF,PT.concl,Disj,URule.seq,mixOp,oneOp,contractible]
    intro z
    by_cases e : z = [2,0] <;> simp [e]
  funext z
  by_cases h : z = [0]
  · subst z
    rw [root]
    simp [two,PT.concl,unOp,URule.seq,mixOp,oneOp,contractible]
  have a : listTarget [top] z = none := not_not.mp (fun n => h (Units.Image.Examples.only n))
  rw [a]
  by_cases l : z = [2,0]
  · subst z; simp [two,PT.concl,unOp,URule.digits]
  by_cases r : z = [3,0]
  · subst z; simp [two,PT.concl,unOp,URule.digits]
  simp [two,PT.concl,unOp,URule.digits,mixOp,oneOp,h,l,r]

def names : two.Wire ≃ Bool where
  toFun := fun x => Sum.elim (fun _ => false) (fun _ => true) x
  invFun := fun b => if b then Sum.inr () else Sum.inl ()
  left_inv := by rintro (⟨⟩|⟨⟩) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

lemma two_graph : Perm.direct two names =
    oneOp [0] (merge (point false false) (point true false)) := by
  funext z
  by_cases h : z = [0]
  · subst z; rfl
  by_cases l : z = [2,0]
  · subst z; rfl
  by_cases r : z = [3,0]
  · subst z; rfl
  simp [two,Perm.direct,unOp,URule.digits,mixOp,oneOp,h,l,r]

def doubledSign : Signing (address doubled) Bool where
  name := fun _ => none
  e := ⟨fun x => (x,false),fun _ _ e => congrArg Prod.fst e⟩
  live := by
    rintro ⟨b,_|_⟩
    · exact iff_of_true ⟨b,rfl⟩ rfl
    exact iff_of_false (by rintro ⟨_,e⟩; cases e) (by simp [hasEnd])
  label := fun _ => rfl
  colour := fun _ _ => Iff.rfl

theorem two_realizes : Wide.Realizes two (address doubled) := by
  refine ⟨Bool,doubledSign,names,?_⟩
  rw [two_graph]
  constructor
  · intro u z s
    change Record _ u z s ↔ ∃ x : Bool, (x,false) = u ∧ [0] = z ∧ [] = s
    by_cases e : z = [0]
    · subst z
      simp [Record,oneOp,merge,point]
      rcases u with ⟨(_|_),b⟩ <;> simp [eq_comm]
    simp [Record,oneOp,e,Ne.symm e]
  intro u v
  refine iff_of_false ?_ ?_
  · rintro ⟨z,g,h,l⟩
    simp only [oneOp] at h
    split at h <;> cases h
    simp [Linked,merge,point] at l
  rintro ⟨x,y,e,_⟩
  exact e

theorem contracted_truth :
    (address doubled).toData.Iso
      (Weak.toCombinatorialProof (strong_proves two_proves)).toData :=
  (strong_iso_iff two_proves _).mpr two_realizes

theorem doubled_needs_mix : ¬ FullMixFreeRealizable (address doubled) := by
  intro a
  have b := (full_image_mixfree_iff (list_incomp _) (finite_list _) _).mp a
  rcases b.2 with ⟨z,D,m,k⟩|v
  · obtain rfl := Units.Image.Examples.only (A := top) (z := z) (by simp [m])
    cases Option.some.inj (m.symm.trans (root top))
    exact k
  rw [doubledSign.card,Nat.card_eq_fintype_card] at v
  simp at v

/-- The forced bottom occurrence alone leaves the top witness intact. -/
theorem erase_bottom {x y : Addr} (h : FGood (.ident x y top)) (n : x ≠ y) :
    ∃ f, prune (.ident x y top) id {y} = Part.tree (.one x) f := by
  rw [prune,idPart,dite_eq_left h]
  simp only [eta,Weak.prune,Set.mem_singleton_iff,n,ite_false]
  exact ⟨_,rfl⟩

theorem erase_truth {x y : Addr} (h : FGood (.ident x y top)) :
    prune (.ident x y top) id {x} = Part.zero := by
  rw [prune,idPart,dite_eq_left h]
  simp only [eta,Weak.prune,Set.mem_singleton_iff,ite_true]
  rfl

end Examples
end PWS.LKStar.Units.Structural.Image
