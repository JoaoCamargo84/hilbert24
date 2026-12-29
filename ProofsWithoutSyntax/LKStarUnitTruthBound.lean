import ProofsWithoutSyntax.LKStarUnitSchema

/-!
# In LK*W with units no finite linear family without `∗` is complete

⊤ cannot be contracted in LK*W. Let Bₙ be a conjunction of n + 1 copies of ⊤ and let Γₙ be
⊤, p ∧ Bₙ. In a marked proof of Γₙ without `∗` there is either one truth axiom, or there are at
least n + 2 (`gap`). A linear scheme changes the number of truth axioms by at most its size
(`step_count`). Proofs of both kinds have the same combinatorial proof (`ends_iso`), so no finite
family joins them all. Neither soundness nor the absence of Mix is used, so `not_presents` and
`not_free_presents` cover paths with and without Mix.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Syn

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak
open PWS.LKStar.Units.Structural.Weak.Marked (MPT MGood MProves embed marks)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

/-- The number of truth axioms. -/
def ones : MPT → ℕ
  | .one _ => 1
  | .ax .. | .star => 0
  | .un _ _ t | .wk _ _ t | .mark _ t => ones t
  | .and _ t u | .mix t u => ones t + ones u

@[simp] lemma ones_readdress (σ : Addr → Addr) (t : MPT) : ones (t.readdress σ) = ones t := by
  induction t <;> simp_all [MPT.readdress, ones]

/-- A conjunction of k + 1 copies of ⊤. -/
def truths : ℕ → Formula
  | 0 => .top
  | k + 1 => .conj .top (truths k)

/-- The formula p ∧ Bₙ. -/
def tall (n : ℕ) : Formula := .conj (.lit 0 false) (truths n)

lemma truths_inj : ∀ {j k : ℕ}, truths j = truths k → j = k
  | 0, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg _ (truths_inj (Formula.conj.inj h).2)

lemma truths_ne_lit {k n : ℕ} {b : Bool} : truths k ≠ .lit n b := by cases k <;> simp [truths]
lemma truths_ne_tall {k n : ℕ} : truths k ≠ tall n := by cases k <;> simp [truths,tall]
lemma truths_ne_disj {k : ℕ} {A B : Formula} : truths k ≠ .disj A B := by cases k <;> simp [truths]

/-- The formulas of the argument: p, p ∧ Bₙ and the conjunctions of truths. -/
def Shape (n : ℕ) (A : Formula) : Prop := A = .lit 0 false ∨ A = tall n ∨ ∃ k, A = truths k

lemma Shape.not_disj {n : ℕ} {A B : Formula} : ¬Shape n (.disj A B) := by
  rintro (h | h | ⟨k,h⟩)
  · cases h
  · cases h
  · exact truths_ne_disj h.symm

variable [pol : Policy]

/-- Some root is a conjunction of truths, and the proof has a truth axiom for each of them. -/
theorem root_count {n : ℕ} {t : MPT} (w : t.WF) (o : t.StarFree)
    (h : ∀ z A, t.concl z = some A → Shape n A) :
    ∃ z k, t.concl z = some (truths k) ∧ k + 1 ≤ ones t := by
  induction t with
  | one x => exact ⟨x,0,by simp [MPT.concl,oneOp,truths],le_rfl⟩
  | star => exact o.elim
  | ax x y m =>
    have hy : (MPT.ax x y m).concl y = some (.lit m true) := by
      simp [MPT.concl,axOp,Ne.symm (show x ≠ y from w)]
    rcases h y _ hy with e | e | ⟨k,e⟩
    · cases e
    · cases e
    · exact (truths_ne_lit e.symm).elim
  | mark x t i => exact i w.1 o h
  | wk x A t i =>
    have side : ∀ z B, t.concl z = some B → (MPT.wk x A t).concl z = some B := fun z B e => by
      have : z ≠ x := by rintro rfl; rw [w.2] at e; cases e
      simpa [MPT.concl,addRoot,this] using e
    obtain ⟨z,k,e,l⟩ := i w.1 o fun z B e => h z B (side z B e)
    exact ⟨z,k,side _ _ e,l⟩
  | mix t u i _ =>
    have side : ∀ z B, t.concl z = some B → (MPT.mix t u).concl z = some B := fun z B e => by
      simp [MPT.concl,mixOp,e]
    obtain ⟨z,k,e,l⟩ := i w.1 o.1 fun z B e => h z B (side z B e)
    exact ⟨z,k,side _ _ e,l.trans (Nat.le_add_right _ _)⟩
  | un r x t i =>
    obtain ⟨wt,s,tx⟩ := w
    have hx : (MPT.un r x t).concl x = r.seq x t.concl := by simp [MPT.concl,unOp]
    have side : ∀ z B, t.concl z = some B → z ∉ r.digits.map (· :: x) →
        (MPT.un r x t).concl z = some B := fun z B e m => by
      have : z ≠ x := by rintro rfl; rw [tx] at e; cases e
      simpa only [MPT.concl,unOp,this,m,if_false] using e
    obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp s
    have sF := h x F (hx.trans hF)
    cases r with
    | or₀ B =>
      obtain ⟨C,-,rfl⟩ := Option.map_eq_some_iff.mp hF
      exact (Shape.not_disj sF).elim
    | or₁ B =>
      obtain ⟨C,-,rfl⟩ := Option.map_eq_some_iff.mp hF
      exact (Shape.not_disj sF).elim
    | or₂ =>
      simp only [URule.seq] at hF
      split at hF
      · cases hF; exact (Shape.not_disj sF).elim
      · cases hF
    | ctr =>
      obtain ⟨A,h2,h3,c⟩ := ctr_seq_ne_none s
      obtain rfl : A = F := by rw [ctr_seq_eq h2 h3 c] at hF; exact Option.some.inj hF
      have inp : ∀ z B, t.concl z = some B → z ∈ URule.ctr.digits.map (· :: x) → B = A := by
        intro z B e m
        obtain rfl | rfl : z = 2 :: x ∨ z = 3 :: x := by simpa [URule.digits] using m
        · rw [h2] at e; exact (Option.some.inj e).symm
        · rw [h3] at e; exact (Option.some.inj e).symm
      obtain ⟨z,k,e,l⟩ := i wt o fun z B e => by
        by_cases m : z ∈ URule.ctr.digits.map (· :: x)
        · rw [inp z B e m]; exact sF
        · exact h z B (side z B e m)
      by_cases m : z ∈ URule.ctr.digits.map (· :: x)
      · exact ⟨x,k,by rw [hx,hF,inp z _ e m],l⟩
      · exact ⟨z,k,side _ _ e m,l⟩
  | and x t u i j =>
    obtain ⟨wt,wu,t0,u1,tx,ux,d⟩ := w
    obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp t0
    obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp u1
    have hx : (MPT.and x t u).concl x = some (.conj C D) := by
      simp [MPT.concl,andOp,andSeq,andV,hC,hD]
    have sl : ∀ z B, t.concl z = some B → z ≠ 0::x → (MPT.and x t u).concl z = some B := by
      intro z B e z0
      have zx : z ≠ x := by rintro rfl; rw [tx] at e; cases e
      have z1 : z ≠ 1::x := by
        rintro rfl; exact u1 ((d _).resolve_left (by rw [e]; simp))
      simp [MPT.concl,andOp,zx,z0,z1,e]
    have sr : ∀ z B, u.concl z = some B → z ≠ 1::x → (MPT.and x t u).concl z = some B := by
      intro z B e z1
      have zx : z ≠ x := by rintro rfl; rw [ux] at e; cases e
      have z0 : z ≠ 0::x := by
        rintro rfl; exact t0 ((d _).resolve_right (by rw [e]; simp))
      have := (d z).resolve_right (by rw [e]; simp)
      simp [MPT.concl,andOp,zx,z0,z1,e,this]
    have key : (C = .lit 0 false ∧ D = truths n) ∨ ∃ k, C = .top ∧ D = truths k := by
      rcases h x _ hx with e | e | ⟨k,e⟩
      · cases e
      · exact .inl (by simpa [tall] using e)
      · cases k with
        | zero => cases e
        | succ k => exact .inr ⟨k,by simpa [truths] using e⟩
    have sC : Shape n C := by
      rcases key with ⟨rfl,-⟩ | ⟨k,rfl,-⟩
      · exact .inl rfl
      · exact .inr (.inr ⟨0,rfl⟩)
    have sD : Shape n D := by
      rcases key with ⟨-,rfl⟩ | ⟨k,-,rfl⟩ <;> exact .inr (.inr ⟨_,rfl⟩)
    obtain ⟨z,a,e,l⟩ := i wt o.1 fun z B e => by
      by_cases z0 : z = 0::x
      · subst z0; rw [hC] at e; cases e; exact sC
      · exact h z B (sl z B e z0)
    by_cases z0 : z = 0::x
    · subst z0
      rw [hC] at e
      obtain rfl := Option.some.inj e
      rcases key with ⟨e,-⟩ | ⟨k,ea,rfl⟩
      · exact (truths_ne_lit e).elim
      obtain ⟨z,b,e,m⟩ := j wu o.2 fun z B e => by
        by_cases z1 : z = 1::x
        · subst z1; rw [hD] at e; cases e; exact sD
        · exact h z B (sr z B e z1)
      by_cases z1 : z = 1::x
      · subst z1
        rw [hD] at e
        obtain rfl := truths_inj (Option.some.inj e)
        exact ⟨x,k+1,by rw [hx,ea]; rfl,by simp only [ones]; omega⟩
      · exact ⟨z,b,sr _ _ e z1,by simp only [ones]; omega⟩
    · exact ⟨z,a,sl _ _ e z0,by simp only [ones]; omega⟩

/-- **The gap.** Without contraction of ⊤, a proof of ⊤, p ∧ Bₙ, …, p ∧ Bₙ without `∗` has one
truth axiom or at least n + 2. -/
theorem gap {n : ℕ} {a : Addr} {t : MPT} (nar : pol.wide = false) (w : t.WF) (o : t.StarFree)
    (ha : t.concl a = some .top) (h : ∀ z A, z ≠ a → t.concl z = some A → A = tall n) :
    ones t = 1 ∨ n + 2 ≤ ones t := by
  /- A part without `a` has no conjunction of truths among its roots. -/
  have no : ∀ {u : MPT}, u.WF → u.StarFree → (∀ z A, u.concl z = some A → A = tall n) → False := by
    intro u wu ou hu
    obtain ⟨z,k,e,-⟩ := root_count (n:=n) wu ou fun z A e => .inr (.inl (hu z A e))
    exact truths_ne_tall (hu z _ e)
  induction t with
  | one x => exact .inl rfl
  | star => exact o.elim
  | ax x y m =>
    simp only [MPT.concl,axOp] at ha
    split_ifs at ha <;> cases ha
  | mark x t i => exact i w.1 o ha h
  | wk x A t i =>
    have side : ∀ z B, t.concl z = some B → (MPT.wk x A t).concl z = some B := fun z B e => by
      have : z ≠ x := by rintro rfl; rw [w.2] at e; cases e
      simpa [MPT.concl,addRoot,this] using e
    by_cases xa : a = x
    · subst xa
      refine (no w.1 o fun z B e => h z B ?_ (side z B e)).elim
      rintro rfl; rw [w.2] at e; cases e
    · exact i w.1 o (by simpa [MPT.concl,addRoot,xa] using ha) fun z B n e => h z B n (side z B e)
  | mix t u i j =>
    have sl : ∀ z B, t.concl z = some B → (MPT.mix t u).concl z = some B := fun z B e => by
      simp [MPT.concl,mixOp,e]
    have sr : ∀ z B, u.concl z = some B → (MPT.mix t u).concl z = some B := fun z B e => by
      have := (w.2.2 z).resolve_right (by rw [e]; simp)
      simp [MPT.concl,mixOp,e,this]
    rcases w.2.2 a with e | e
    · refine (no w.1 o.1 fun z B k => h z B ?_ (sl z B k)).elim
      rintro rfl; rw [e] at k; cases k
    · refine (no w.2.1 o.2 fun z B k => h z B ?_ (sr z B k)).elim
      rintro rfl; rw [e] at k; cases k
  | un r x t i =>
    obtain ⟨wt,s,tx⟩ := w
    have hx : (MPT.un r x t).concl x = r.seq x t.concl := by simp [MPT.concl,unOp]
    have side : ∀ z B, t.concl z = some B → z ∉ r.digits.map (· :: x) →
        (MPT.un r x t).concl z = some B := fun z B e m => by
      have : z ≠ x := by rintro rfl; rw [tx] at e; cases e
      simpa only [MPT.concl,unOp,this,m,if_false] using e
    obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp s
    have sF : F = .top ∨ F = tall n := by
      by_cases xa : x = a
      · subst xa; rw [hx,hF] at ha; exact .inl (Option.some.inj ha)
      · exact .inr (h x F xa (hx.trans hF))
    cases r with
    | or₀ B =>
      obtain ⟨C,-,rfl⟩ := Option.map_eq_some_iff.mp hF
      rcases sF with e | e <;> cases e
    | or₁ B =>
      obtain ⟨C,-,rfl⟩ := Option.map_eq_some_iff.mp hF
      rcases sF with e | e <;> cases e
    | or₂ =>
      simp only [URule.seq] at hF
      split at hF
      · cases hF; rcases sF with e | e <;> cases e
      · cases hF
    | ctr =>
      obtain ⟨A,h2,h3,c⟩ := ctr_seq_ne_none s
      obtain rfl : A = F := by rw [ctr_seq_eq h2 h3 c] at hF; exact Option.some.inj hF
      have eF : A = tall n := sF.resolve_left (by rintro rfl; simp [contractible,nar] at c)
      have xa : a ≠ x := by
        rintro rfl
        rw [hx,hF,eF] at ha; cases ha
      have am : a ∉ URule.ctr.digits.map (· :: x) := fun m => by
        simp only [MPT.concl,unOp,xa,m,if_false,if_true] at ha; cases ha
      refine i wt o (by simpa only [MPT.concl,unOp,xa,am,if_false] using ha) fun z B za e => ?_
      by_cases m : z ∈ URule.ctr.digits.map (· :: x)
      · obtain rfl | rfl : z = 2 :: x ∨ z = 3 :: x := by simpa [URule.digits] using m
        · rw [h2] at e; exact (Option.some.inj e).symm.trans eF
        · rw [h3] at e; exact (Option.some.inj e).symm.trans eF
      · exact h z B za (side z B e m)
  | and x t u i j =>
    obtain ⟨wt,wu,t0,u1,tx,ux,d⟩ := w
    obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp t0
    obtain ⟨D,hD⟩ := Option.ne_none_iff_exists'.mp u1
    have hx : (MPT.and x t u).concl x = some (.conj C D) := by
      simp [MPT.concl,andOp,andSeq,andV,hC,hD]
    have xa : x ≠ a := by rintro rfl; rw [hx] at ha; cases ha
    obtain ⟨rfl,rfl⟩ : C = .lit 0 false ∧ D = truths n := by simpa [tall] using h x _ xa hx
    have sl : ∀ z B, t.concl z = some B → z ≠ 0::x → (MPT.and x t u).concl z = some B := by
      intro z B e z0
      have zx : z ≠ x := by rintro rfl; rw [tx] at e; cases e
      have z1 : z ≠ 1::x := by
        rintro rfl; exact u1 ((d _).resolve_left (by rw [e]; simp))
      simp [MPT.concl,andOp,zx,z0,z1,e]
    have sr : ∀ z B, u.concl z = some B → z ≠ 1::x → (MPT.and x t u).concl z = some B := by
      intro z B e z1
      have zx : z ≠ x := by rintro rfl; rw [ux] at e; cases e
      have z0 : z ≠ 0::x := by
        rintro rfl; exact t0 ((d _).resolve_right (by rw [e]; simp))
      have := (d z).resolve_right (by rw [e]; simp)
      simp [MPT.concl,andOp,zx,z0,z1,e,this]
    -- The left premise has a root that is a conjunction of truths. It can only be `a`.
    obtain ⟨z,k,e,l⟩ := root_count (n:=n) wt o.1 fun z B e => by
      by_cases z0 : z = 0::x
      · subst z0; rw [hC] at e; cases e; exact .inl rfl
      by_cases za : z = a
      · subst za; rw [sl _ _ e z0] at ha; cases ha; exact .inr (.inr ⟨0,rfl⟩)
      · exact .inr (.inl (h z B za (sl z B e z0)))
    have z0 : z ≠ 0::x := by
      rintro rfl; rw [hC] at e; exact truths_ne_lit (Option.some.inj e).symm
    have za : z = a := by
      by_contra za; exact truths_ne_tall (h z _ za (sl _ _ e z0))
    subst za
    have ua : u.concl z = none := (d z).resolve_left (by rw [e]; simp)
    have ru : ∀ v B, u.concl v = some B → v ≠ 1::x → B = tall n := fun v B f v1 =>
      h v B (by rintro rfl; rw [ua] at f; cases f) (sr v B f v1)
    obtain ⟨v,b,f,m⟩ := root_count (n:=n) wu o.2 fun v B f => by
      by_cases v1 : v = 1::x
      · subst v1; rw [hD] at f; cases f; exact .inr (.inr ⟨n,rfl⟩)
      · exact .inr (.inl (ru v B f v1))
    have v1 : v = 1::x := by
      by_contra v1; exact truths_ne_tall (ru v _ f v1)
    subst v1
    rw [hD] at f
    obtain rfl := truths_inj (Option.some.inj f)
    exact .inr (by simp only [ones]; omega)

/-! ## Linear schemes change the number by at most their size -/

lemma ones_fill (V : Val) (θ : ℕ → MPT) (t : Frame) :
    ones (t.fill V θ) ≤ t.size + (t.uses.map fun i => ones (θ i)).sum ∧
      (t.uses.map fun i => ones (θ i)).sum ≤ ones (t.fill V θ) := by
  induction t with
  | hole i σ => cases σ <;> simp [Frame.fill,Frame.uses,Frame.holes,Frame.size]
  | one | ax | star => simp [Frame.fill,Frame.uses,Frame.holes,Frame.size,ones]
  | un _ _ t i | wk _ _ t i | mark _ t i =>
    simp only [Frame.fill,Frame.size,ones]
    exact ⟨i.1.trans (by simp only [Frame.uses,Frame.holes]; omega),i.2⟩
  | and _ t u i j | mix t u i j =>
    simp only [Frame.fill,Frame.size,ones,Frame.uses,Frame.holes,List.map_append,
      List.sum_append] at *
    omega

lemma ones_plug (C : Weak.Marked.Context) (p : MPT) :
    ones (C.plug p) = ones (C.plug .star) + ones p := by
  induction C <;> simp only [Weak.Marked.Context.plug,ones] <;> omega

theorem step_count {S : Schema} (h : S.Linear) {s : ℕ} (l : S.lhs.size ≤ s) (r : S.rhs.size ≤ s)
    {p q : MPT} (m : S.Step p q) : ones p ≤ ones q + s ∧ ones q ≤ ones p + s := by
  obtain ⟨C,a,b,⟨V,θ,-,rfl,rfl,-⟩,rfl,rfl⟩ := m
  have e : (S.lhs.uses.map fun i => ones (θ i)).sum = (S.rhs.uses.map fun i => ones (θ i)).sum :=
    (((List.perm_ext_iff_of_nodup h.1.1 h.2.1).mpr fun i =>
      ⟨fun m => h.2.2 m,fun m => h.1.2.2.1 m⟩).map _).sum_eq
  have x := ones_fill V θ S.lhs
  have y := ones_fill V θ S.rhs
  rw [ones_plug C (S.lhs.fill V θ),ones_plug C (S.rhs.fill V θ)]
  omega

lemma rotation_count {p q : MPT} (m : Weak.Marked.Rotation p q) : ones p = ones q := by
  cases m <;> simp only [ones,ones_readdress] <;> omega

/-! ## The two proofs -/

/-- The proof of Bₙ at `x`. -/
def full : Addr → ℕ → WPT
  | x, 0 => .one x
  | x, k + 1 => .and x (.one (0::x)) (full (1::x) k)

/-- The proof with a weakened conjunction. -/
def short (n : ℕ) : WPT := .wk [0] (tall n) (.one [1])

/-- The proof that introduces the conjunction although p is weakened. -/
def long (n : ℕ) : WPT := .and [0] (.wk [0,0] (.lit 0 false) (.one [1])) (full [1,0] n)

lemma full_concl (x : Addr) (n : ℕ) : (full x n).concl = oneOp x (truths n) := by
  induction n generalizing x with
  | zero => rfl
  | succ k i =>
    funext z
    simp only [full,WPT.concl,i,truths,andOp,andSeq,andV,oneOp]
    split_ifs <;> simp_all

lemma full_wf (x : Addr) (n : ℕ) : (full x n).WF := by
  induction n generalizing x with
  | zero => trivial
  | succ k i =>
    refine ⟨trivial,i _,?_,?_,?_,?_,fun z => ?_⟩
    · simp [WPT.concl,oneOp]
    · simp [full_concl,oneOp]
    · simp [WPT.concl,oneOp]
    · simp [full_concl,oneOp]
    · simp only [full_concl,WPT.concl,oneOp]
      by_cases e : z = 0::x
      · right; simp [e]
      · left; simp [e]

def target (n : ℕ) : ASeq := (short n).concl

lemma target_incomp (n : ℕ) : Incomp (target n) := by
  intro y z hy hz s
  have k : ∀ y, target n y ≠ none → y = [0] ∨ y = [1] := fun y h => by
    by_contra c
    push_neg at c
    exact h (by simp [target,short,WPT.concl,addRoot,oneOp,c.1,c.2])
  rcases k y hy with rfl | rfl <;> rcases k z hz with rfl | rfl
  · rfl
  · exact absurd s (by decide)
  · exact absurd s (by decide)
  · rfl

lemma short_proves (n : ℕ) : WProves (short n) (target n) :=
  ⟨⟨trivial,by simp [WPT.concl,oneOp]⟩,rfl,target_incomp n⟩

lemma long_proves (n : ℕ) : WProves (long n) (target n) := by
  refine ⟨⟨⟨trivial,by simp [WPT.concl,oneOp]⟩,full_wf _ _,?_,?_,?_,?_,fun z => ?_⟩,?_,
    target_incomp n⟩
  · simp [WPT.concl,addRoot]
  · simp [full_concl,oneOp]
  · simp [WPT.concl,addRoot,oneOp]
  · simp [full_concl,oneOp]
  · simp only [full_concl,WPT.concl,oneOp,addRoot]
    by_cases e : z = [1,0]
    · left; simp [e]
    · right; simp [e]
  · funext z
    simp only [long,target,short,WPT.concl,full_concl,andOp,andSeq,andV,oneOp,addRoot,tall]
    by_cases e : z = [0]
    · simp [e]
    by_cases f : z = [1]
    · simp [f]
    by_cases g : z = [1,0] <;> by_cases k : z = [0,0] <;> simp [e,f,g,k]

open PWS.LKStar.Units.Structural.Weak.Marked (Travel Rule Steps MarkedEq)

/-- A marked proof of Bₙ is a weakening of `∗`. -/
lemma erase_full (x : Addr) (n : ℕ) :
    Travel (.mark x (embed (full x n))) (.wk x (truths n) .star) := by
  induction n generalizing x with
  | zero => exact Travel.single .mTruth
  | succ k i =>
    refine (Travel.single .m2and).trans ?_
    refine ((Travel.single .mTruth).andL).trans ?_
    refine ((i (1::x)).andR).trans ?_
    exact (Travel.single .o4).trans (Travel.single .m5L).wk

theorem ends_iso (n : ℕ) : HubIso (long n) (short n) := by
  refine (Weak.Marked.theoremC (long_proves n) (short_proves n)).mpr ?_
  have g : MGood (embed (long n)) := (Weak.Marked.embed_good _).mpr (long_proves n).good
  refine (Travel.trans (Travel.single .m1R) ?_ g).promote
  refine ((erase_full [1,0] n).andR).trans ?_
  exact (Travel.single .o4).trans (Travel.single .m5R).wk

lemma embed_starFree (w : WPT) : (embed w).StarFree := by
  induction w <;> simp_all [Weak.Marked.embed, MPT.StarFree]

lemma ones_full (x : Addr) (n : ℕ) : ones (embed (full x n)) = n + 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ k i => simp only [full,Weak.Marked.embed,ones,i]; omega

lemma ones_long (n : ℕ) : ones (embed (long n)) = n + 2 := by
  simp only [long,Weak.Marked.embed,ones,ones_full]; omega

lemma mixes_full (x : Addr) (n : ℕ) : MixFree.wMixes (full x n) = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ k i => simp only [full,MixFree.wMixes,i]

/-! ## The refutation -/

/-- A common bound on the sizes of the frames. -/
def width (𝓜 : List Schema) : ℕ := 𝓜.foldr (fun S m => max (max S.lhs.size S.rhs.size) m) 0

lemma le_width {𝓜 : List Schema} {S : Schema} (h : S ∈ 𝓜) :
    S.lhs.size ≤ width 𝓜 ∧ S.rhs.size ≤ width 𝓜 := by
  induction 𝓜 with
  | nil => cases h
  | cons T 𝓜 i =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩
    · exact ⟨(i h).1.trans (le_max_right _ _),(i h).2.trans (le_max_right _ _)⟩

lemma edge_count {𝓜 : List Schema} (h : ∀ S ∈ 𝓜, S.Linear) {p q : MPT} (m : Edge 𝓜 p q) :
    ones p ≤ ones q + width 𝓜 ∧ ones q ≤ ones p + width 𝓜 := by
  cases m with
  | scheme k m => exact step_count (h _ k) (le_width k).1 (le_width k).2 m
  | perm C m =>
    rename_i p q
    rw [ones_plug C p,ones_plug C q,rotation_count m]
    omega

lemma vertex_gap (nar : pol.wide = false) {n : ℕ} {t : MPT} (h : FreeVertex (target n) t) :
    ones t = 1 ∨ n + 2 ≤ ones t := by
  refine gap (a:=[1]) nar h.1.1 h.2 ?_ fun z A za e => ?_
  · rw [h.1.2.1]; simp [target,short,WPT.concl,addRoot,oneOp]
  · rw [h.1.2.1] at e
    simp only [target,short,WPT.concl,addRoot,oneOp,za,if_false] at e
    split_ifs at e
    exact (Option.some.inj e).symm

/-- No path of a finite linear family joins the two proofs, for n at least the largest frame. -/
theorem no_path (nar : pol.wide = false) {𝓜 : List Schema} (h : ∀ S ∈ 𝓜, S.Linear) {n : ℕ}
    (l : width 𝓜 ≤ n) : ¬LKStar.MixFree.PathIn (FreeVertex (target n)) (Edge 𝓜)
      (embed (long n)) (embed (short n)) := by
  rintro ⟨ha,hb,k⟩
  suffices ∀ a b : Subtype (FreeVertex (target n)),
      Relation.EqvGen (fun a b : Subtype (FreeVertex (target n)) => Edge 𝓜 a.val b.val) a b →
      (ones a.val = 1 ↔ ones b.val = 1) by
    have e := (this _ _ k).mpr rfl
    change ones (embed (long n)) = 1 at e
    rw [ones_long] at e; omega
  intro a b k
  induction k with
  | rel a b m =>
    have x := vertex_gap nar a.2
    have y := vertex_gap nar b.2
    have := edge_count h m
    omega
  | refl => exact Iff.rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- **With units, no finite family of linear schemes presents LK*W without `∗`.** -/
theorem not_presents (nar : pol.wide = false) (𝓜 : List Schema) (h : ∀ S ∈ 𝓜, S.Linear) :
    ¬Presents 𝓜 := fun k => no_path nar h le_rfl
  ((k (target (width 𝓜)) _ _ (long_proves _) (short_proves _)).mp (ends_iso _))

/-- **The same without Mix.** -/
theorem not_free_presents (nar : pol.wide = false) (𝓜 : List Schema) (h : ∀ S ∈ 𝓜, S.Linear) :
    ¬FreePresents 𝓜 := fun k => no_path nar h le_rfl
  (((k (target (width 𝓜)) _ _ (long_proves _) (short_proves _)
    (by simp only [long,MixFree.wMixes,mixes_full]) rfl).mp (ends_iso _)).map _root_.id
      (fun _ v => v.1) fun e => e)

end PWS.LKStar.Units.Structural.Syn
