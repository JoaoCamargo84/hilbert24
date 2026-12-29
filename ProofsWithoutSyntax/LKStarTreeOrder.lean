import ProofsWithoutSyntax.LKStarTreeSecond

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Example

open Image

/-! # The two sets of reachable classes differ

The statements below use the original `start`, `Run`, `Final` and
`Attains` relations. No restriction is made on signings or vertex names.
-/

variable {s : State diagram} {Z : Annals diagram.Ω} {i j n : ℕ} {l : List Bool}

def Tally (Z : Annals diagram.Ω) (i j : ℕ) : Prop :=
  hits Z aPos = i ∧ hits Z bPos = j ∧ Nat.card Z.W = 4 + 2 * (i + j)

lemma Counts.tally (c : Counts s i j) (h : Final s Z) : Tally Z i j := by
  have k := h.2 M
  exact ⟨(k.mass _).symm.trans c.a,(k.mass _).symm.trans c.b,k.size.symm.trans c.size⟩

lemma finish (p : Run initial l s) (a : Order initial.todo l) (k : Counts s i j) :
    ∃ Z, Outcome initial l Z ∧ Tally Z i j := by
  obtain ⟨Z,h⟩ := State.final (p.finished a)
  exact ⟨Z,⟨s,p,h⟩,k.tally h⟩

lemma ef_order : Order initial.todo [e,f] :=
  order_iff.mpr ⟨by decide,by intro i; cases i <;> exact iff_of_true (by decide) (Finset.mem_univ _)⟩

lemma fe_order : Order initial.todo [f,e] :=
  order_iff.mpr ⟨by decide,by intro i; cases i <;> exact iff_of_true (by decide) (Finset.mem_univ _)⟩

lemma realize_ef (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) :
    ∃ Z, Outcome initial [e,f] Z ∧ Tally Z i j := by
  obtain ⟨u,g,h⟩ := realize_e hi
  obtain ⟨t,q,k⟩ := ef_realize h hj
  exact finish (.cons g (.cons q (.nil _))) ef_order k

lemma realize_fe (hi : i = 1 ∨ i = 2) :
    ∃ Z, Outcome initial [f,e] Z ∧ Tally Z i i := by
  obtain ⟨u,g⟩ := contract (s:=initial) (e:=f) (Finset.mem_univ _)
  obtain ⟨t,q,k⟩ := fe_realize (after_f g) hi
  exact finish (.cons g (.cons q (.nil _))) fe_order k

lemma two_steps {u v : Bool} (h : Run initial [u,v] s) :
    ∃ t, Step initial u t ∧ Step t v s := by
  cases h with
  | cons p q =>
    cases q with
    | cons r k =>
      cases k
      exact ⟨_,p,r⟩

theorem all_ef (h : Outcome initial [e,f] Z) :
    Tally Z 1 1 ∨ Tally Z 1 2 ∨ Tally Z 2 1 ∨ Tally Z 2 2 := by
  obtain ⟨t,r,g⟩ := h
  obtain ⟨_,p,q⟩ := two_steps r
  rcases after_e p with a|a
  · rcases ef_second a q with k|k
    · exact .inl (k.tally g)
    · exact .inr (.inl (k.tally g))
  · rcases ef_second a q with k|k
    · exact .inr (.inr (.inl (k.tally g)))
    · exact .inr (.inr (.inr (k.tally g)))

theorem all_fe (h : Outcome initial [f,e] Z) :
    Tally Z 1 1 ∨ Tally Z 2 2 := by
  obtain ⟨t,r,g⟩ := h
  obtain ⟨_,p,q⟩ := two_steps r
  exact (fe_second (after_f p) q).imp (fun k => k.tally g) (fun k => k.tally g)

/-- Exact rows of the numerical table, including all orientations. -/
def Row (l : List Bool) (i j n : ℕ) : Prop :=
  ∃ Z, Outcome initial l Z ∧ hits Z aPos = i ∧ hits Z bPos = j ∧ Nat.card Z.W = n

theorem ef_table : Row [e,f] i j n ↔
    (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) ∧ n = 4 + 2 * (i + j) := by
  constructor
  · rintro ⟨Z,h,rfl,rfl,rfl⟩
    rcases all_ef h with k|k|k|k <;> rw [k.1,k.2.1,k.2.2] <;> decide
  · rintro ⟨hi,hj,rfl⟩
    obtain ⟨Z,h,k⟩ := realize_ef hi hj
    exact ⟨Z,h,k⟩

theorem fe_table : Row [f,e] i j n ↔
    (i = 1 ∨ i = 2) ∧ j = i ∧ n = 4 + 2 * (i + j) := by
  constructor
  · rintro ⟨Z,h,rfl,rfl,rfl⟩
    rcases all_fe h with k|k <;> rw [k.1,k.2.1,k.2.2] <;> decide
  · rintro ⟨hi,rfl,rfl⟩
    obtain ⟨Z,h,k⟩ := realize_fe hi
    exact ⟨Z,h,k⟩

theorem ef_ten : ∃ Z, Outcome initial [e,f] Z ∧ Nat.card Z.W = 10 := by
  obtain ⟨Z,h,k⟩ := realize_ef (i:=2) (j:=1) (.inr rfl) (.inl rfl)
  exact ⟨Z,h,k.2.2⟩

theorem fe_vertices (h : Outcome initial [f,e] Z) : Nat.card Z.W = 8 ∨ Nat.card Z.W = 12 :=
  (all_fe h).imp (fun k => k.2.2) (fun k => k.2.2)

theorem fe_no_ten (h : Outcome initial [f,e] Z) : Nat.card Z.W ≠ 10 := by
  have a := fe_vertices h
  omega

/-- Even after closing both orders under all fixed-target isomorphisms,
one class of size ten separates them. -/
theorem order_dependence :
    ∃ Z, Outcome initial [e,f] Z ∧ Nat.card Z.W = 10 ∧
      Attains initial [e,f] Z ∧ ¬ Attains initial [f,e] Z := by
  obtain ⟨Z,h,k⟩ := ef_ten
  refine ⟨Z,h,k,⟨Z,h,iso_refl _⟩,?_⟩
  rintro ⟨Y,g,a⟩
  exact fe_no_ten g ((iso_size a).trans k)

theorem distinct_sets :
    {Z | Attains initial [e,f] Z} ≠ {Z | Attains initial [f,e] Z} := by
  obtain ⟨Z,_,_,a,b⟩ := order_dependence
  intro h
  exact b ((Set.ext_iff.mp h Z).mp a)

end PWS.LKStar.CutTree.Example
