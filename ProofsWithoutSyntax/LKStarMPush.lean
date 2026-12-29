import ProofsWithoutSyntax.LKStarMRebuild

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

variable {l : List Addr}

lemma marks_append (a b : List Addr) (t : MPT) : marks (a ++ b) t = marks a (marks b t) := by
  induction a <;> simp [marks, *]

lemma unmarked_good (h : MGood (marks l t)) : MGood t := by
  exact ⟨((marks_wf _ _).mp h.1).1,by simpa using h.2⟩

lemma push_wk (l : List Addr) (h : MGood (marks l (.wk x A p))) :
    ∃ k, LocalEq (marks l (.wk x A p)) (.wk x A (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ z ∈ l) := by
  induction l with
  | nil => exact ⟨[],Steps.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      exact ⟨k,c.trans (Travel.single .m3 (c.good h)),fun z v => by simp [v,m z v]⟩
    exact ⟨y::k,c.trans (Travel.single (.m2wk n) (c.good h)),fun z v => by simp [m z v]⟩

lemma push_un (l : List Addr) (h : MGood (marks l (.un r x p))) :
    ∃ k, LocalEq (marks l (.un r x p)) (.un r x (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ if z ∈ Inputs r x then x ∈ l else z ∈ l) := by
  induction l with
  | nil => exact ⟨[],Steps.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      refine ⟨Inputs r x ++ k,by rw [marks_append]; exact c.trans (Travel.single .m2un (c.good h)),?_⟩
      intro z nx
      -- At the principal address there is no root in the premise.
      by_cases u : z ∈ Inputs r x
      · simp [u]
      simp [nx,u,m z nx]
    have w : y ∉ Inputs r x := by
      intro a
      have v := h.1.2
      rw [marks_concl] at v
      exact v (unOp_input _ _ a)
    refine ⟨y::k,c.trans (Travel.single (.m2side n) (c.good h)),?_⟩
    intro z nx; simp only [List.mem_cons,m z nx]; split <;> grind

lemma push_mix (l : List Addr) (h : MGood (marks l (.mix p q))) :
    ∃ j k, LocalEq (marks l (.mix p q)) (.mix (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],Steps.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : p.concl y ≠ none
    · have w := ((unmarked_good h.mark).1.2.2 y).resolve_left n
      refine ⟨y::j,k,c.trans (Travel.single (.m2mixL (by simpa using n)) (c.good h)),?_,?_⟩
      · intro z u; simp [a z u]
      intro z u; simp [b z u,show z ≠ y by rintro rfl; exact u w]
    have m : q.concl y ≠ none := by simpa [MPT.concl,mixOp,not_not.mp n] using v
    refine ⟨j,y::k,c.trans (Travel.single (.m2mixR (by simpa using m)) (c.good h)),?_,?_⟩
    · intro z u; simp [a z u,show z ≠ y by rintro rfl; exact n u]
    intro z u; simp [b z u]

lemma push_and (l : List Addr) (h : MGood (marks l (.and x p q))) :
    ∃ j k, LocalEq (marks l (.and x p q)) (.and x (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ if z = 0::x then x ∈ l else z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ if z = 1::x then x ∈ l else z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],Steps.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    obtain ⟨_,_,px,qx,d,_,_⟩ := (unmarked_good h.mark).and_facts
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : y = x
    · subst y
      refine ⟨(0::x)::j,(1::x)::k,c.trans (Travel.single .m2and (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have n0 : y ≠ 0::x := by rintro rfl; exact v (andOp_zero _ _ _)
    have n1 : y ≠ 1::x := by rintro rfl; exact v (andOp_one _ _ _)
    by_cases m : p.concl y ≠ none
    · have w := (d y).resolve_left m
      refine ⟨y::j,k,c.trans (Travel.single (.m2andL (by simpa using m) n0) (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have r : q.concl y ≠ none := by
      simpa [MPT.concl,andOp,n,n0,n1,not_not.mp m] using v
    refine ⟨j,y::k,c.trans (Travel.single (.m2andR (by simpa using r) n1) (c.good h)),?_,?_⟩
    · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
    intro z u; simp only [List.mem_cons,b z u]; split <;> grind
