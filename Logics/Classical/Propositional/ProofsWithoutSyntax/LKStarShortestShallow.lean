import ProofsWithoutSyntax.LKStarShortestRules

/-!
# Counting conjunctions with a flat layer of tensor roots

No disjunction or nested conjunction occurs here. Keep only the
conjunction roots of each sequent. On them an and-rule adds one,
a contraction removes at most one, and weakening never decreases
the count.
-/
namespace PWS.LKStar.Shortest.Shallow
open Perm Weak Weak.Full Image PWS.LKStar.Formula

variable {Γ Δ : ASeq} {x : Addr} {A B : Formula} {r : URule}

def AtomOnly : Formula → Prop
  | .lit .. => True
  | _ => False

def Shape : Formula → Prop
  | .lit .. => True
  | .conj L R => AtomOnly L ∧ AtomOnly R
  | .disj .. => False

def Layer (Γ : ASeq) := ∀ z D, Γ z = some D → Shape D

def retain : Option Formula → Option Formula
  | some (.conj L R) => some (.conj L R)
  | _ => none

def tops (Γ : ASeq) : ASeq := fun z => retain (Γ z)

lemma finite_tops (f : (rootsOf Γ).Finite) : (rootsOf (tops Γ)).Finite :=
  f.subset (fun z h e => h (by simp [tops,e,retain]))

lemma atom_empty (a : AtomOnly A) : retain (some A) = none := by
  cases A <;> simp_all [AtomOnly,retain]

lemma atom_shape (a : AtomOnly A) : Shape A := by
  cases A <;> simp_all [AtomOnly,Shape]

lemma wk_step (h : Layer (addRoot x A Γ)) (k : Γ x = none) (f : (rootsOf Γ).Finite) :
    Layer Γ ∧ width (tops Γ) ≤ width (tops (addRoot x A Γ)) := by
  constructor
  · intro z B b
    have n : z ≠ x := by rintro rfl; simp [k] at b
    exact h z B (by simp [addRoot,n,b])
  · apply Set.ncard_le_ncard _ (finite_tops (by rw [add_support]; exact f.insert x))
    intro z i
    have n : z ≠ x := by rintro rfl; exact i (by simp [tops,k,retain])
    exact fun d => i (by simpa [tops,addRoot,n] using d)

lemma mix_step (h : Layer (mixOp Γ Δ)) (b : Perm.Disj Γ Δ)
    (f : (rootsOf Γ).Finite) (g : (rootsOf Δ).Finite) :
    Layer Γ ∧ Layer Δ ∧ width (tops (mixOp Γ Δ)) = width (tops Γ) + width (tops Δ) := by
  have k : Perm.Disj (tops Γ) (tops Δ) := by
    intro z
    rcases b z with i|i <;> simp [tops,i,retain]
  have e : tops (mixOp Γ Δ) = mixOp (tops Γ) (tops Δ) := by
    funext z
    rcases b z with i|i <;> simp [tops,mixOp,i,retain]
  rw [e,mix_width (finite_tops f) (finite_tops g) k]
  exact ⟨fun z D a => h z D (by simp [mixOp,a]),fun z D a =>
    h z D (by simp [mixOp,(b z).resolve_right (by simp [a]),a]),rfl⟩

lemma and_step (h : Layer (andOp x (andSeq x Γ Δ) Γ Δ)) (b : Perm.Disj Γ Δ)
    (l : Γ (0::x) ≠ none) (k : Δ (1::x) ≠ none) (i : Γ x = none) (j : Δ x = none)
    (f : (rootsOf Γ).Finite) (g : (rootsOf Δ).Finite) :
    Layer Γ ∧ Layer Δ ∧ width (tops (andOp x (andSeq x Γ Δ) Γ Δ)) =
      width (tops Γ) + width (tops Δ) + 1 := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp l
  obtain ⟨B,c⟩ := Option.ne_none_iff_exists'.mp k
  have t := h x (conj A B) (by simp [andOp,andSeq,andV,a,c])
  have r := (b _).resolve_right k
  have m : Layer (mixOp Γ Δ) := by
    intro z D e
    by_cases n : z = x
    · simp [mixOp,n,i,j] at e
    by_cases q : z = 0::x
    · simp [mixOp,q,a] at e; subst D; exact atom_shape t.1
    by_cases u : z = 1::x
    · simp [mixOp,u,r,c] at e; subst D; exact atom_shape t.2
    exact h _ _ (by simpa [andOp,q,u,n,mixOp] using e : andOp x (andSeq x Γ Δ) Γ Δ z = some D)
  obtain ⟨u,v,w⟩ := mix_step m b f g
  have eq : tops (andOp x (andSeq x Γ Δ) Γ Δ) =
      addRoot x (conj A B) (tops (mixOp Γ Δ)) := by
    funext z
    by_cases n : z = x
    · simp [tops,addRoot,andOp,n,andSeq,andV,a,c,retain]
    by_cases q : z = 0::x
    · subst z; simp [tops,addRoot,andOp,mixOp,a,atom_empty t.1]; rfl
    by_cases y : z = 1::x
    · subst z; simp [tops,addRoot,andOp,mixOp,r,c,atom_empty t.2]; rfl
    simp [tops,addRoot,andOp,mixOp,n,q,y]
  have hf : (rootsOf (tops (mixOp Γ Δ))).Finite := finite_tops (by rw [mix_support]; exact f.union g)
  have nx : x ∉ rootsOf (tops (mixOp Γ Δ)) := fun t => t (by simp [tops,mixOp,i,j,retain])
  rw [eq,← w,width,width,add_support,Set.ncard_insert_of_notMem nx hf]
  exact ⟨u,v,rfl⟩

lemma ctr_step (h : Layer (unOp .ctr x (URule.ctr.fseq x Γ) Γ))
    (a : URule.ctr.fseq x Γ ≠ none) (b : Γ x = none) (f : (rootsOf Γ).Finite) :
    Layer Γ ∧ URule.ctr.seq x Γ ≠ none ∧
      width (tops Γ) ≤ width (tops (unOp .ctr x (URule.ctr.fseq x Γ) Γ)) + 1 := by
  obtain ⟨D,l,k⟩ : ∃ D, Γ (2::x) = some D ∧ Γ (3::x) = some D := by
    cases l : Γ (2::x) <;> cases j : Γ (3::x) <;> simp [URule.fseq,l,j] at a
    subst_vars
    exact ⟨_,rfl,rfl⟩
  have s := h x D (by simp [unOp,URule.fseq,l,k])
  refine ⟨?_,?_,?_⟩
  · intro z B e
    have n : z ≠ x := by rintro rfl; simp [b] at e
    by_cases q : z = 2::x
    · simp [q,l] at e; subst B; exact s
    by_cases j : z = 3::x
    · simp [j,k] at e; subst B; exact s
    exact h z B (by simp [unOp,URule.digits,n,q,j,e])
  · cases D <;> simp_all [Shape,URule.seq,contractible]
  · have n : tops Γ x = none := by simp [tops,b,retain]
    cases D with
    | disj => cases s
    | lit =>
      have e : tops (unOp .ctr x (URule.ctr.fseq x Γ) Γ) = tops Γ := by
        funext z
        by_cases i : z = x
        · simp [tops,unOp,i,b,l,k,URule.fseq,retain]
        by_cases j : z = 2::x
        · subst z; simp [tops,unOp,URule.digits,l,retain]
        by_cases m : z = 3::x
        · subst z; simp [tops,unOp,URule.digits,k,retain]
        simp [tops,unOp,URule.digits,i,j,m]
      rw [e]
      omega
    | conj A B =>
      have g : URule.ctr.fseq x (tops Γ) ≠ none := by simp [URule.fseq,tops,l,k,retain]
      have e : tops (unOp .ctr x (URule.ctr.fseq x Γ) Γ) =
          unOp .ctr x (URule.ctr.fseq x (tops Γ)) (tops Γ) := by
        funext z
        simp only [tops,unOp]
        split_ifs <;> simp [URule.fseq,tops,l,k,retain]
      have m := (un_count (finite_tops f) g n).2
      rw [e]
      simp only [fee] at m
      omega

lemma unary_step (h : Layer (unOp r x (r.fseq x Γ) Γ))
    (a : r.fseq x Γ ≠ none) (b : Γ x = none) (f : (rootsOf Γ).Finite) :
    Layer Γ ∧ r.seq x Γ ≠ none ∧
      2 * width (tops Γ) ≤ fee r + 2 * width (tops (unOp r x (r.fseq x Γ) Γ)) := by
  obtain ⟨D,e⟩ := Option.ne_none_iff_exists'.mp a
  have l := h x D (by simp [unOp,e])
  cases r with
  | ctr =>
    obtain ⟨i,j,k⟩ := ctr_step h a b f
    exact ⟨i,j,by rw [fee]; omega⟩
  | or₀ =>
    cases u : Γ (0::x) <;> simp [URule.fseq,u] at e
    subst D; cases l
  | or₁ =>
    cases u : Γ (1::x) <;> simp [URule.fseq,u] at e
    subst D; cases l
  | or₂ =>
    cases u : Γ (0::x) <;> cases v : Γ (1::x) <;> simp [URule.fseq,u,v] at e
    subst D; cases l

end PWS.LKStar.Shortest.Shallow
