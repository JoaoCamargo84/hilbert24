import ProofsWithoutSyntax.LKStarG6Image

/-!
# Rule counts for ordinary unit-free LK

The excess over (number of roots - 1) charges a conjunction and
a one-sided disjunction once, a two-sided disjunction and a
contraction twice, and nothing else. It survives changes of address.
-/

namespace PWS.LKStar.Shortest

open Perm Weak Weak.Full Image PWS.LKStar.Formula

variable {Γ Δ : ASeq} {x y z : Addr} {r : URule} {A B : Formula}
  {p q : FPT} {u v : WPT}

def size : FPT → ℕ
  | .ax .. | .ident .. => 1
  | .un _ _ p | .wk _ _ p | .mark _ p => size p + 1
  | .and _ p q | .mix p q => size p + size q + 1
  | .star => 0

def axes : FPT → ℕ
  | .ax .. | .ident .. => 1
  | .un _ _ p | .wk _ _ p | .mark _ p => axes p
  | .and _ p q | .mix p q => axes p + axes q
  | .star => 0

def weakenings : FPT → ℕ
  | .ax .. | .ident .. | .star => 0
  | .un _ _ p | .mark _ p => weakenings p
  | .wk _ _ p => weakenings p + 1
  | .and _ p q | .mix p q => weakenings p + weakenings q

def unaries : FPT → ℕ
  | .ax .. | .ident .. | .star => 0
  | .un _ _ p => unaries p + 1
  | .wk _ _ p | .mark _ p => unaries p
  | .and _ p q | .mix p q => unaries p + unaries q

def fee : URule → ℕ
  | .or₀ _ | .or₁ _ => 1
  | .or₂ | .ctr => 2

def excess : FPT → ℕ
  | .ax .. | .ident .. | .star => 0
  | .wk _ _ p | .mark _ p => excess p
  | .un r _ p => excess p + fee r
  | .and _ p q => excess p + excess q + 1
  | .mix p q => excess p + excess q

theorem size_axes (h : p.Ordinary) :
    size p + 1 = 2 * axes p + weakenings p + unaries p := by
  induction p with
  | ax | ident => rfl
  | star | mark => cases h
  | wk _ _ t ih | un _ _ t ih =>
    have := ih h
    simp only [size,axes,weakenings,unaries]
    omega
  | and _ a b ia ib | mix a b ia ib =>
    have ha := ia h.1
    have hb := ib h.2
    simp only [size,axes,weakenings,unaries]
    omega

lemma unary_le (p : FPT) : unaries p ≤ excess p := by
  induction p with
  | un r x t ih => cases r <;> simp only [unaries,excess,fee] <;> omega
  | _ => simp only [unaries,excess]; omega

noncomputable def width (Γ : ASeq) := (rootsOf Γ).ncard

lemma ax_support (x y : Addr) (A B : Formula) :
    rootsOf (axOp x y A B) = {x,y} := by
  ext z
  simp only [rootsOf,Set.mem_ofPred_eq,axOp,Set.mem_insert_iff,Set.mem_singleton_iff]
  split_ifs <;> simp_all

lemma add_support (x : Addr) (A : Formula) (Γ : ASeq) :
    rootsOf (addRoot x A Γ) = insert x (rootsOf Γ) := by
  ext z
  simp only [rootsOf,Set.mem_ofPred_eq,addRoot,Set.mem_insert_iff]
  split <;> simp_all

lemma mix_support (Γ Δ : ASeq) :
    rootsOf (mixOp Γ Δ) = rootsOf Γ ∪ rootsOf Δ := by
  ext z
  simp [rootsOf,mixOp,Option.or_eq_none_iff]
  tauto

lemma mix_width (f : (rootsOf Γ).Finite) (g : (rootsOf Δ).Finite) (h : Perm.Disj Γ Δ) :
    width (mixOp Γ Δ) = width Γ + width Δ := by
  have d : Disjoint (rootsOf Γ) (rootsOf Δ) :=
    Set.disjoint_left.mpr fun z a b => (h z).elim a b
  unfold width
  rw [mix_support,Set.ncard_union_eq d f g]

lemma change_width {Γ Δ : ASeq} {I : Set Addr}
    (f : (rootsOf Γ).Finite) (s : I ⊆ rootsOf Γ) (fresh : Γ x = none)
    (e : rootsOf Δ = insert x (rootsOf Γ \ I)) :
    (rootsOf Δ).Finite ∧ width Δ + I.ncard = width Γ + 1 := by
  have n : x ∉ rootsOf Γ \ I := fun h => h.1 fresh
  have g : (rootsOf Γ \ I).Finite := f.sdiff
  refine ⟨e.symm ▸ g.insert x, ?_⟩
  unfold width
  rw [e,Set.ncard_insert_of_notMem n g]
  have h := Set.ncard_sdiff_add_ncard_of_subset s f
  omega

lemma un_support (h : r.fseq x Γ ≠ none) :
    rootsOf (unOp r x (r.fseq x Γ) Γ) =
      insert x (rootsOf Γ \ (↑(r.digits.map (· :: x)).toFinset : Set Addr)) := by
  ext z
  simp only [rootsOf,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_sdiff,Finset.mem_coe,
    List.mem_toFinset,unOp]
  split_ifs <;> simp_all

lemma un_count (f : (rootsOf Γ).Finite) (h : r.fseq x Γ ≠ none) (n : Γ x = none) :
    (rootsOf (unOp r x (r.fseq x Γ) Γ)).Finite ∧
      width (unOp r x (r.fseq x Γ) Γ) + fee r = width Γ + 1 := by
  let I := (↑(r.digits.map (· :: x)).toFinset : Set Addr)
  have s : I ⊆ rootsOf Γ := by
    intro z b
    change Γ z ≠ none
    cases r <;> simp [I,URule.digits] at b
    · subst z; simpa [URule.fseq] using h
    · subst z; simpa [URule.fseq] using h
    · rcases b with rfl|rfl <;> intro m <;> simp [URule.fseq,m] at h
    · rcases b with rfl|rfl <;> intro m <;> simp [URule.fseq,m] at h
  have k : I.ncard = fee r := by
    cases r <;> simp [I,URule.digits,fee]
    · exact Set.ncard_eq_two.mpr ⟨0::x,1::x,by simp,by ext; simp⟩
    · exact Set.ncard_eq_two.mpr ⟨2::x,3::x,by simp,by ext; simp⟩
  rw [← k]
  exact change_width f s n (un_support h)

lemma and_count (f : (rootsOf Γ).Finite) (g : (rootsOf Δ).Finite) (d : Perm.Disj Γ Δ)
    (l : Γ (0::x) ≠ none) (k : Δ (1::x) ≠ none) (a : Γ x = none) (b : Δ x = none) :
    (rootsOf (andOp x (andSeq x Γ Δ) Γ Δ)).Finite ∧
      width (andOp x (andSeq x Γ Δ) Γ Δ) + 1 = width Γ + width Δ := by
  have e : rootsOf (andOp x (andSeq x Γ Δ) Γ Δ) =
      insert x (rootsOf (mixOp Γ Δ) \ {0::x,1::x}) := by
    have h : andSeq x Γ Δ ≠ none := by
      unfold andSeq andV
      cases h₁ : Γ (0::x) <;> cases h₂ : Δ (1::x) <;> simp_all
    ext z
    simp only [rootsOf,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,
      andOp,mixOp]
    split_ifs <;> simp_all
  have s : ({0::x,1::x} : Set Addr) ⊆ rootsOf (mixOp Γ Δ) := by
    rw [mix_support]
    exact Set.insert_subset (Or.inl l) (Set.singleton_subset_iff.mpr (Or.inr k))
  obtain ⟨fin,eq⟩ := change_width (by rw [mix_support]; exact f.union g) s
    (by simp [mixOp,a,b]) e
  rw [mix_width f g d] at eq
  simp at eq
  exact ⟨fin,by omega⟩

lemma ax_width (h : x ≠ y) (A B : Formula) :
    (rootsOf (axOp x y A B)).Finite ∧ width (axOp x y A B) = 2 := by
  unfold width
  rw [ax_support]
  exact ⟨(Set.finite_singleton _).insert _, Set.ncard_eq_two.mpr ⟨x,y,h,rfl⟩⟩

theorem account (h : p.WF) (o : p.Ordinary) :
    (rootsOf p.concl).Finite ∧ size p + 1 = width p.concl + excess p := by
  induction p with
  | ax x y i =>
    obtain ⟨f,e⟩ := ax_width (x:=x) (y:=y) h (lit i false) (lit i true)
    exact ⟨f,e.symm⟩
  | ident x y A =>
    obtain ⟨f,e⟩ := ax_width (x:=x) (y:=y) h.2 A A.dual
    exact ⟨f,e.symm⟩
  | mark | star => cases o
  | wk x A t ih =>
    obtain ⟨f,b⟩ := ih h.1 o
    have n : x ∉ rootsOf t.concl := fun i => i h.2
    simp only [FPT.concl,width,add_support,Set.ncard_insert_of_notMem n f,size,excess]
    exact ⟨f.insert _,by unfold width at b; omega⟩
  | un r x t ih =>
    obtain ⟨f,b⟩ := ih h.1 o
    obtain ⟨g,e⟩ := un_count (r:=r) (x:=x) f h.2.1 h.2.2
    exact ⟨g,by simp only [FPT.concl,size,excess]; omega⟩
  | and x t v it iv =>
    obtain ⟨f,b⟩ := it h.1 o.1
    obtain ⟨g,c⟩ := iv h.2.1 o.2
    obtain ⟨j,e⟩ := and_count (x:=x) f g h.2.2.2.2.2.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    exact ⟨j,by simp only [FPT.concl,size,excess]; omega⟩
  | mix t v it iv =>
    obtain ⟨f,b⟩ := it h.1 o.1
    obtain ⟨g,c⟩ := iv h.2.1 o.2
    rw [FPT.concl,mix_support,mix_width f g h.2.2]
    exact ⟨f.union g,by simp only [size,excess]; omega⟩

theorem root_bound (h : FProves p Γ) (o : p.Ordinary) :
    width Γ + unaries p ≤ size p + 1 := by
  rw [← h.2.1, (account h.1 o).2]
  exact Nat.add_le_add_left (unary_le p) _

theorem root_axes (h : FProves p Γ) (o : p.Ordinary) :
    width Γ ≤ 2 * axes p + weakenings p := by
  have := root_bound h o
  rw [size_axes o] at this
  omega

end PWS.LKStar.Shortest
