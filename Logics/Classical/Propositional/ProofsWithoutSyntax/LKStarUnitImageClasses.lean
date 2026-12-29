import ProofsWithoutSyntax.LKStarUnitImageListed

/-! G7c. Identify the label counts with the sizes of the two families
of colour classes, and collect the invariance statements. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Perm (ASeq)
open PWS.LKStar.Image (iso_symm)

variable {Γ : ASeq} {Δ : Seq} {X Y : Annals Γ}

/-- Class cardinality on the actual quotient of the input colouring. -/
noncomputable def classSize (X : Annals Γ) (i : Quotient X.colouring) : ℕ :=
  {x : X.W | Quotient.mk X.colouring x = i}.ncard

lemma classSize_mk (X : Annals Γ) (x : X.W) :
    classSize X (Quotient.mk X.colouring x) = (colourClass X.colouring x).ncard := by
  unfold classSize
  congr 1
  ext y
  exact eq_comm.trans Quotient.eq

lemma count_classes (X : Annals Γ) (k : ℕ) (f : Atom ℕ → Prop)
    (r : ∀ w : X.W, let D := colourClass X.colouring w
        (∀ x ∈ D, f (X.h x).label → D.ncard = k) ∧
        (D.ncard = k → ∃! x, x ∈ D ∧ f (X.h x).label)) :
    countLabel X f = {i | classSize X i = k}.ncard := by
  refine Set.ncard_congr (fun x _ => Quotient.mk X.colouring x) ?_ ?_ ?_
  · intro x h
    exact (classSize_mk X x).trans ((r x).1 x (X.colouring.refl _) h)
  · intro x y hx hy e
    have a : x ∈ colourClass X.colouring x := X.colouring.refl _
    exact ((r x).2 ((r x).1 x a hx)).unique ⟨a,hx⟩ ⟨Quotient.exact e,hy⟩
  · intro i h
    obtain ⟨w,rfl⟩ := Quotient.exists_rep i
    obtain ⟨x,⟨a,b⟩,_⟩ := (r w).2 ((classSize_mk X w).symm.trans h)
    exact ⟨x,b,(Quotient.sound a).symm⟩

theorem pairs_classes (X : Annals Γ) :
    pairs X = {i | classSize X i = 2}.ncard := by
  apply count_classes
  intro w
  dsimp only
  rcases X.axiomatic w with ⟨x,e,l⟩|⟨x,y,n,e,a,r⟩
  · change (X.h x).label = .one at l
    simp [e,l]
  · rw [e,Set.ncard_pair n]
    refine ⟨fun _ _ _ => rfl,fun _ => ?_⟩
    rcases r with ⟨l,m⟩|⟨l,m⟩
    · refine ⟨x,⟨by simp,a,l⟩,?_⟩
      rintro u ⟨h,b,t⟩
      rcases h with rfl|h
      · rfl
      · obtain rfl := Set.mem_singleton_iff.mp h
        cases m.symm.trans t
    · refine ⟨y,⟨by simp,a,m⟩,?_⟩
      rintro u ⟨h,b,t⟩
      rcases h with rfl|h
      · cases l.symm.trans t
      · exact h

theorem singles_classes (X : Annals Γ) :
    singles X = {i | classSize X i = 1}.ncard := by
  apply count_classes
  intro w
  dsimp only
  rcases X.axiomatic w with ⟨x,e,l⟩|⟨x,y,n,e,a,r⟩
  · rw [e,Set.ncard_singleton]
    exact ⟨fun _ _ _ => rfl,fun _ => ⟨x,⟨rfl,l⟩,fun _ h => h.1⟩⟩
  · rw [e,Set.ncard_pair n]
    refine ⟨?_,by simp⟩
    intro u h t
    rcases r with ⟨l,m⟩|⟨l,m⟩ <;> rcases Set.mem_insert_iff.mp h with rfl|h
    · cases l.symm.trans t
    · obtain rfl := Set.mem_singleton_iff.mp h
      cases m.symm.trans t
    · cases l.symm.trans t
    · obtain rfl := Set.mem_singleton_iff.mp h
      cases m.symm.trans t

theorem tests_iso (e : X.toData.Iso Y.toData) :
    (Covers X ↔ Covers Y) ∧ (JoinOK X ↔ JoinOK Y) ∧ (UnitOK X ↔ UnitOK Y) ∧
    pairs X = pairs Y ∧ singles X = singles Y ∧ joins X = joins Y :=
  ⟨⟨covers_of_iso e,covers_of_iso (iso_symm e)⟩,
    ⟨joinOK_of_iso e,joinOK_of_iso (iso_symm e)⟩,
    ⟨unitOK_of_iso e,unitOK_of_iso (iso_symm e)⟩,pairs_iso e,singles_iso e,joins_iso e⟩

theorem list_tests_iso {U V : Listed Δ} (e : U.toData.Iso V.toData) :
    (ListCovers U ↔ ListCovers V) ∧ (ListJoinOK U ↔ ListJoinOK V) ∧
    (ListUnitOK U ↔ ListUnitOK V) ∧ pairs (address U) = pairs (address V) ∧
    singles (address U) = singles (address V) ∧ joins (address U) = joins (address V) :=
  tests_iso ((address_iso_iff U V).mpr e)

end PWS.LKStar.Units.Image
