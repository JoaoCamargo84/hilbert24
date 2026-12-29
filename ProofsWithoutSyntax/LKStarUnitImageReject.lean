import ProofsWithoutSyntax.LKStarUnitImageListed

/-! Two genuine Annals inputs that separate the slice test from the
other predicates. Every vertex has a distinct singleton colour. -/

namespace PWS.LKStar.Units.Image.Examples
open PWS.LKStar.Units.Formula
open PWS.LKStar.Image (Test Join down hit hit_down Together block)

def discrete (V : Type) : Setoid V := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩

lemma singleton_eq {V : Type} (x : V) : colourClass (discrete V) x = {x} := by
  ext y
  exact eq_comm

def truthInput {Δ : Seq} {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : V → (seqGraph Δ).V) (c : IsCograph G)
    (l : ∀ x, (seqGraph Δ).label (h x) = .one)
    (s : IsSkewFibration G (seqGraph Δ).G h) : Listed Δ where
  W := V
  C := G
  colouring := discrete V
  h := h
  isCograph := c
  isColouring := by
    intro x y e
    change x = y at e
    subst y
    exact G.irrefl
  isNice := by
    constructor
    · intro v
      rw [singleton_eq,Set.ncard_singleton]
      decide
    · rintro U u ⟨⟨x,m⟩,_⟩
      have bad := (u x m).1
      rw [singleton_eq,Set.ncard_singleton] at bad
      contradiction
  isSkewFibration := s
  axiomatic := fun x => Or.inl ⟨x,singleton_eq x,l x⟩

/-- Two isolated vertices mapping to the sole top root. -/
def doubled : Listed [top] :=
  truthInput (V := Bool) ⊥ (fun _ => .inl ())
    ⟨⟨false⟩,fun _ _ _ _ _ h => h.1⟩ (fun _ => rfl)
    ⟨fun _ _ e => False.elim e,by
      rintro x (y|y) e
      · exact False.elim e
      · exact Empty.elim y⟩

lemma only {A : Formula} {z : Perm.Addr} (m : listTarget [A] z ≠ none) : z = [0] := by
  have h := (slots_enum (Δ := [A]) (Perm.roots_length _) (Perm.nice_roots _).nodup).2 z
  simpa [Perm.roots] using h.mpr m

lemma root (A : Formula) : listTarget [A] [0] = some A := by
  simp [listTarget,slots,Perm.roots]

theorem doubled_tests : ListCovers doubled ∧ ListJoinOK doubled ∧ ¬ ListUnitOK doubled := by
  constructor
  · intro z m
    obtain rfl := only m
    exact ⟨false,rfl⟩
  constructor
  · intro z A m
    obtain rfl := only (A := top) (z := z) (by rw [m]; simp)
    obtain rfl := Option.some.inj (m.symm.trans (root top))
    trivial
  · intro h
    have t := h _ _ (root top)
    rw [UnitsOK] at t
    have e : (false : Bool) = true := t (x := false) (y := true)
      ⟨[],rfl,rfl⟩ ⟨[],rfl,rfl⟩
    contradiction

theorem doubled_rejected :
    ¬ ∃ p : Deriv [top], doubled.toData.Iso (toCombinatorialProof p).toData :=
  fun h => doubled_tests.2.2 ((list_image_iff _).mp h).2.2

abbrev tensorTop := conj top top
abbrev V := Unit ⊕ Bool

def fan : SimpleGraph V := gJoin ⊥ ⊥
def tip : V → (seqGraph [tensorTop]).V
  | .inl _ => .inl (.inl ())
  | .inr _ => .inl (.inr ())

/-- A complete join K(1,2) over the two leaves of one conjunction. -/
def star : Listed [tensorTop] :=
  truthInput fan tip
    ⟨⟨.inl ()⟩,by
      rintro (x|x) (y|y) (z|z) (w|w) _ h <;>
        first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.2.1 trivial⟩
    (by rintro (x|x) <;> rfl)
    ⟨by rintro (x|x) (y|y) e <;> exact e,by
      rintro (x|x) ((y|y)|y) e
      · exact False.elim e
      · exact ⟨.inr false,trivial,fun h => h⟩
      · exact Empty.elim y
      · exact ⟨.inl (),trivial,fun h => h⟩
      · exact False.elim e
      · exact Empty.elim y⟩

noncomputable def R : V → Path → Prop := row (address star).h [0]

lemma in_left (x : V) : x ∈ hit (down R false) ↔ x = .inl () := by
  rcases x with x|x
  · exact iff_of_true ⟨[],rfl,rfl⟩ rfl
  · refine iff_of_false ?_ (by simp)
    rintro ⟨s,_,(e : [true] = false :: s)⟩
    cases e

lemma in_right (x : V) : x ∈ hit (down R true) ↔ ∃ b, x = .inr b := by
  rcases x with x|x
  · refine iff_of_false ?_ (by simp)
    rintro ⟨s,_,(e : [false] = true :: s)⟩
    cases e
  · exact iff_of_true ⟨[],rfl,rfl⟩ ⟨x,rfl⟩

lemma fan_join : Join fan R := by
  constructor
  · rintro (_|_) x h
    · obtain rfl := (in_left x).mp h
      exact ⟨.inr false,(in_right _).mpr ⟨_,rfl⟩,trivial⟩
    · obtain ⟨b,rfl⟩ := (in_right x).mp h
      exact ⟨.inl (),(in_left _).mpr rfl,trivial⟩
  · intro x m y n _
    obtain rfl := (in_left x).mp m
    obtain ⟨b,rfl⟩ := (in_right y).mp n
    trivial

theorem star_tests : ListCovers star ∧ ListJoinOK star ∧ ¬ ListUnitOK star := by
  constructor
  · intro z m
    obtain rfl := only m
    exact ⟨.inl (),rfl⟩
  constructor
  · intro z A m
    obtain rfl := only (A := tensorTop) (z := z) (by rw [m]; simp)
    obtain rfl := Option.some.inj (m.symm.trans (root tensorTop))
    exact ⟨fan_join,trivial,trivial⟩
  · intro h
    have t : UnitsOK fan tensorTop R := h _ _ (root tensorTop)
    have l : (Sum.inl () : V) ∈ hit R := hit_down ((in_left _).mpr rfl)
    have k (b : Bool) : (Sum.inr b : V) ∈ block fan (hit R) (.inl ()) :=
      fun _ c => c l (hit_down ((in_right _).mpr ⟨_,rfl⟩)) trivial
    rw [tensorTop,UnitsOK] at t
    have s := (t _ l).2
    rw [UnitsOK] at s
    have e : (Sum.inr false : V) = Sum.inr true :=
      s (x := .inr false) (y := .inr true)
        ⟨[],k false,rfl,rfl⟩ ⟨[],k true,rfl,rfl⟩
    contradiction

theorem star_rejected :
    ¬ ∃ p : Deriv [tensorTop], star.toData.Iso (toCombinatorialProof p).toData :=
  fun h => star_tests.2.2 ((list_image_iff _).mp h).2.2

end PWS.LKStar.Units.Image.Examples
