import ProofsWithoutSyntax.LKStarShortestRules

/-!
# The finite vocabulary of each table

An entry of the vocabulary pairs an occurrence address with a possible
type. Going back one level retains side occurrences and adds just
the possible immediate inputs of the logical rules and contraction.
-/
noncomputable section
open scoped Classical
namespace PWS.LKStar.Shortest.DP
open Perm Weak Weak.Full Image PWS.LKStar.Formula

abbrev Stock := Finset (Addr × Formula)
def stocks (K : Stock) (Γ : ASeq) := ∀ z A, Γ z = some A → (z,A) ∈ K

def children (x : Addr) : Formula → Stock
  | .lit .. => ∅
  | .disj A B | .conj A B => {(0::x,A),(1::x,B)}

def grow (K : Stock) : Stock :=
  K ∪ K.biUnion (fun t => insert (2::t.1,t.2) (insert (3::t.1,t.2) (children t.1 t.2)))

def options (x : Addr) (A : Formula) : Finset (Addr × URule) :=
  insert (x,.ctr) (match A with
  | .disj L R => {(x,.or₀ R),(x,.or₁ L),(x,.or₂)}
  | _ => ∅)

def actions (K : Stock) := K.biUnion (fun t => options t.1 t.2)

variable {K : Stock} {Γ Δ : ASeq} {x z : Addr} {r : URule} {A B : Formula}

lemma old (h : (x,A) ∈ K) : (x,A) ∈ grow K := Finset.mem_union_left _ h

lemma kids (h : (x,A) ∈ K) (v : (z,B) ∈ children x A) : (z,B) ∈ grow K := by
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_,h,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem v)⟩)

lemma copies (h : (x,A) ∈ K) : (2::x,A) ∈ grow K ∧ (3::x,A) ∈ grow K := by
  constructor <;> apply Finset.mem_union_right <;> apply Finset.mem_biUnion.mpr <;>
    exact ⟨_,h,by simp⟩

lemma action (h : (x,A) ∈ K) (m : (x,r) ∈ options x A) : (x,r) ∈ actions K :=
  Finset.mem_biUnion.mpr ⟨_,h,m⟩

lemma stocks_grow (h : stocks K Γ) : stocks (grow K) Γ := fun z A m => old (h z A m)

lemma stocks_wk (h : stocks K (addRoot x A Γ)) (b : Γ x = none) : stocks (grow K) Γ := by
  intro z B e
  have d : z ≠ x := by rintro rfl; simp [b] at e
  exact old (h z B (by simp [addRoot,d,e]))

lemma stocks_split (h : stocks K (mixOp Γ Δ)) (b : Perm.Disj Γ Δ) :
    stocks K Γ ∧ stocks K Δ := by
  constructor
  · intro z A e
    exact h z A (by simp [mixOp,e])
  · intro z A e
    exact h z A (by simp [mixOp,(b z).resolve_right (by simp [e]),e])

lemma stocks_and (h : stocks K (andOp x (andSeq x Γ Δ) Γ Δ)) (b : Perm.Disj Γ Δ)
    (l : Γ (0::x) ≠ none) (k : Δ (1::x) ≠ none) (i : Γ x = none) (j : Δ x = none) :
    (∃ A, (x,A) ∈ K) ∧ stocks (grow K) Γ ∧ stocks (grow K) Δ := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp l
  obtain ⟨B,c⟩ := Option.ne_none_iff_exists'.mp k
  have t := h x (conj A B) (by simp [andOp,andSeq,andV,a,c])
  refine ⟨⟨_,t⟩,stocks_split ?_ b⟩
  intro z D e
  by_cases f : z = x
  · simp [f,mixOp,i,j] at e
  by_cases g : z = 0::x
  · simp [g,mixOp,a] at e
    subst D
    exact kids t (by simp [children,g])
  by_cases q : z = 1::x
  · simp [q,mixOp,(b _).resolve_right k,c] at e
    subst D
    exact kids t (by simp [children,q])
  exact old (h z D (by simpa [andOp,f,g,q,mixOp] using e))

lemma stocks_un (h : stocks K (unOp r x (r.fseq x Γ) Γ)) (a : r.fseq x Γ ≠ none)
    (b : Γ x = none) : (x,r) ∈ actions K ∧ stocks (grow K) Γ := by
  obtain ⟨B,e⟩ := Option.ne_none_iff_exists'.mp a
  have t := h x B (by simp [unOp,e])
  suffices w : (x,r) ∈ options x B ∧
      ∀ z A, z ∈ r.digits.map (· :: x) → Γ z = some A → (z,A) ∈ grow K by
    refine ⟨action t w.1,?_⟩
    intro z A f
    have ne : z ≠ x := by rintro rfl; simp [b] at f
    by_cases m : z ∈ r.digits.map (· :: x)
    · exact w.2 z A m f
    · exact old (h z A (by simp only [unOp,ite_eq_right ne,ite_eq_right m,f]))
  cases r with
  | or₀ =>
    cases l : Γ (0::x) <;> simp [URule.fseq,l] at e
    subst B
    refine ⟨by simp [options],?_⟩
    intro z A m f
    simp [URule.digits] at m
    subst z
    rw [l,Option.some.injEq] at f
    subst A
    exact kids t (by simp [children])
  | or₁ =>
    cases l : Γ (1::x) <;> simp [URule.fseq,l] at e
    subst B
    refine ⟨by simp [options],?_⟩
    intro z A m f
    simp [URule.digits] at m
    subst z
    rw [l,Option.some.injEq] at f
    subst A
    exact kids t (by simp [children])
  | or₂ =>
    cases l : Γ (0::x) <;> cases j : Γ (1::x) <;> simp [URule.fseq,l,j] at e
    subst B
    refine ⟨by simp [options],?_⟩
    intro z A m f
    simp [URule.digits] at m
    rcases m with rfl|rfl
    · rw [l,Option.some.injEq] at f
      subst A
      exact kids t (by simp [children])
    · rw [j,Option.some.injEq] at f
      subst A
      exact kids t (by simp [children])
  | ctr =>
    cases l : Γ (2::x) <;> cases j : Γ (3::x) <;> simp [URule.fseq,l,j] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨by simp [options],?_⟩
    intro z A m f
    simp [URule.digits] at m
    rcases m with rfl|rfl
    · rw [l,Option.some.injEq] at f
      subst A
      exact (copies t).1
    · rw [j,Option.some.injEq] at f
      subst A
      exact (copies t).2

end PWS.LKStar.Shortest.DP
