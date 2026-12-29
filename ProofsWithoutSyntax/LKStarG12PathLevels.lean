import ProofsWithoutSyntax.LKStarG12PathFront

/-!
# Ranking words by length without constructing graphs
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A : Formula}
  {T : Table κ} {w v : Word κ} {x y : Strand κ} {S : List κ}
  {K : Finset Addr} {d : Addr} {full : Bool}
  {u p : Note κ}

namespace Note

lemma letters_iff (all : ∀ i, i ∈ S) :
    p ∈ u.letters T S full ↔
      (∃ x, (Strand.fits T u.word x ∧ Defect T u.labels u.word x) ∧ u.veto x = p) ∨
      ((full = true → Covered T u.labels u.word) ∧ ∃ z ∈ u.roots, p ∈ u.nodes z) := by
  unfold letters
  dsimp only
  simp only [List.mem_append,List.mem_map,mem_defects all]
  apply or_congr_right
  rw [← empty_defects all]
  cases full <;> cases (defects T S u.labels u.word).isEmpty <;> simp [List.mem_flatMap]

theorem in_letters (all : ∀ i, i ∈ S) (k : u.InOrder T Ω c A full)
    (h : Clear Ω c) (l : p ∈ u.letters T S full) :
    p.InOrder T Ω c A full ∧ p.word.length = u.word.length + 1 := by
  have g := Ranked.front k h
  rcases (letters_iff all).mp l with ⟨x,⟨a,b⟩,rfl⟩|⟨cov,z,m,b⟩
  · exact ⟨.omitPath k a b,rfl⟩
  have n := List.mem_toFinset.mpr m
  obtain ⟨D,e⟩ := (g.1 z n).2
  cases D with
  | lit a s =>
    simp only [nodes,e,List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl|rfl
    · refine ⟨?_,rfl⟩
      simp only [InOrder,leaf,other_eq]
      exact .leaf false k n e cov
    · refine ⟨?_,rfl⟩
      simp only [InOrder,leaf,other_eq]
      exact .leaf true k n e cov
  | conj D E =>
    simp only [nodes,e,List.mem_singleton] at b
    subst p
    refine ⟨?_,rfl⟩
    simp only [InOrder,fork,List.toFinset_cons,other_eq]
    exact .branch (o:=true) k n e cov
  | disj D E =>
    simp only [nodes,e,List.mem_singleton] at b
    subst p
    refine ⟨?_,rfl⟩
    simp only [InOrder,fork,List.toFinset_cons,other_eq]
    exact .branch (o:=false) k n e cov

/-- Words of length n. The list of input indices may have repetitions. -/
def level (T : Table κ) (S : List κ) (Ω : ASeq) (c : Addr) (A : Formula) (full : Bool) :
    ℕ → List (Note κ)
  | 0 => [seed Ω c A]
  | n+1 => (level T S Ω c A full n).flatMap (fun a => a.letters T S full)

lemma at_level {n : ℕ} (all : ∀ i, i ∈ S) (h : Clear Ω c)
    (m : u ∈ level T S Ω c A full n) : u.InOrder T Ω c A full ∧ u.word.length = n := by
  induction n generalizing u with
  | zero =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨by simp only [InOrder,seed,List.toFinset_cons,List.toFinset_nil]; exact .nil,rfl⟩
  | succ n ih =>
    obtain ⟨p,l,b⟩ := List.mem_flatMap.mp m
    obtain ⟨k,e⟩ := ih l
    obtain ⟨a,r⟩ := in_letters all k h b
    exact ⟨a,by omega⟩

lemma reaches_level (all : ∀ i, i ∈ S) (k : Ranked T Ω c A full w Γ K) :
    ∃ u ∈ level T S Ω c A full w.length, u.word = w ∧ u.labels = Γ ∧ u.roots.toFinset = K := by
  induction k with
  | nil =>
    exact ⟨seed Ω c A,List.mem_singleton_self _,rfl,rfl,by simp [seed]⟩
  | @omitPath l Θ J t _ f b ih =>
    obtain ⟨u,m,rfl,rfl,rfl⟩ := ih
    exact ⟨u.veto t,List.mem_flatMap.mpr ⟨u,m,(letters_iff all).mpr
      (.inl ⟨t,⟨f,b⟩,rfl⟩)⟩,rfl,rfl,rfl⟩
  | @branch l Θ J z o D E _ n e g ih =>
    obtain ⟨u,m,rfl,rfl,rfl⟩ := ih
    refine ⟨u.fork z o D E,List.mem_flatMap.mpr ⟨u,m,(letters_iff all).mpr
      (.inr ⟨g,z,List.mem_toFinset.mp n,?_⟩)⟩,rfl,rfl,by simp [fork,other_eq]⟩
    cases o <;> simp [nodes,e]
  | @leaf l Θ J z x s b _ n e g ih =>
    obtain ⟨u,m,rfl,rfl,rfl⟩ := ih
    refine ⟨u.leaf z (cond b (!s) s),List.mem_flatMap.mpr ⟨u,m,(letters_iff all).mpr
      (.inr ⟨g,z,List.mem_toFinset.mp n,?_⟩)⟩,rfl,rfl,other_eq _ _⟩
    cases b <;> simp [nodes,e]

end Note

end PWS.LKStar.G12.Fibres
