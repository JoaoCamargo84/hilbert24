import ProofsWithoutSyntax.LKStarG11ColourInvariant
import ProofsWithoutSyntax.LKStarG11Check

/-! # Coloured tokens and one premise of a conjunction -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self)

namespace Col

/-- A choice of tokens that tells two equal proofs apart shows that a scheme is needed. -/
theorem needed_single {ι κ : Type} {M : Col ι κ} {k : Nm} {G : Formula → Prop} (L : M.Laws G (· = k))
    (c : Closed G) (hact : ∀ o, ¬ M.act ∅ ∅ o) {n : ℕ} {a b : Weak.WPT}
    (e : Check.same n a b = true) (g : In G a.concl) (ma : MixFree.wMixes a = 0)
    (mb : MixFree.wMixes b = 0) (ne : M.eval (embed a) ≠ M.eval (embed b)) :
    Needed FreePresents mixless (sch k) := by
  obtain ⟨ha,hb,i⟩ := Check.same_spec e
  exact needed_one (invariant L c hact) c ha hb ma mb g i ne

lemma ne_of {ι κ : Type} {M : Col ι κ} {a b : Weak.WPT} {x y z : Addr}
    (e : ∃ u, M.eval (embed a) u ∧ u.at' z ≠ ∅) {n : ℕ}
    (h : M.eval (embed b) = M.eval (.ax x y n)) (k : z ≠ x) (k' : z ≠ y) :
    M.eval (embed a) ≠ M.eval (embed b) := by
  intro f
  obtain ⟨u,hu,m⟩ := e
  rw [f,h] at hu
  rcases hu with rfl | ⟨i,rfl⟩
  · exact m St.at_none
  · exact m (one_at k k')

/-- No disjunction. -/
def NoOr : Formula → Prop
  | .lit _ _ => True
  | .conj A B => NoOr A ∧ NoOr B
  | .disj _ _ => False

lemma closed_noOr : Closed NoOr := ⟨fun h => h,fun h => h.elim⟩

lemma move_eq {ι κ : Type} {u : St ι κ} {τ : Addr ≃ Addr} {c : κ} {z : Addr} :
    (u.move τ).S c = {τ z} ↔ u.S c = {z} := by
  constructor
  · intro h
    ext w
    have := Set.ext_iff.mp h (τ w)
    simpa [St.move] using this
  · intro h
    ext w
    simp [St.move,h,Equiv.symm_apply_eq]

/-- A root of a unary rule holds one contact exactly when its premise does. -/
lemma single_un {ι κ : Type} {M : Col ι κ} {u : St ι κ} {r : URule} {p : MPT} {y z : Addr} {c : κ}
    (h : MGood (.un r y p)) (e : M.eval p u) (i : Indep y z) :
    (u.un r y).S c = {z} ↔ u.S c = {z} := by
  have ny : y ∉ u.S c := mem_none (absent h.un.1 h.1.2.2 e)
  have n₀ := i.cons_ne (i₀ r)
  have n₁ := i.cons_ne (i₁ r)
  constructor
  · intro k
    have hz : z ∈ (u.un r y).S c := by rw [k]; rfl
    have hz' := ((mem_unS i.ne.symm).mp hz).1
    ext w
    refine ⟨fun m => ?_,by rintro rfl; exact hz'⟩
    have in_ (a : w = i₀ r::y ∨ w = i₁ r::y) : False := by
      have : y ∈ (u.un r y).S c := mem_unS_self.mpr (by rcases a with rfl | rfl <;> simp [m])
      rw [k] at this; exact i.ne this
    have ne : w ≠ y := by rintro rfl; exact ny m
    have : w ∈ (u.un r y).S c := (mem_unS ne).mpr ⟨m,fun a => in_ (.inl a),fun a => in_ (.inr a)⟩
    rwa [k] at this
  · intro k
    ext w
    by_cases ew : w = y
    · subst ew; simp [St.un,mem_unS_self,k,n₀,n₁,i.ne]
    · simp only [St.un]; rw [mem_unS ew,k]
      simp only [Set.mem_singleton_iff]
      exact ⟨fun a => a.1,by rintro rfl; exact ⟨rfl,n₀.symm,n₁.symm⟩⟩

/-- The premise `t` of a conjunction at `x` with input `i::x` and state `w`, the other premise
having state `w'`, and the state `s` of the conclusion. -/
structure View {ι κ : Type} (M : Col ι κ) (x : Addr) (i : ℕ) (t : MPT) (w w' : St ι κ) (o : Set κ)
    (s : St ι κ) : Prop where
  good : MGood t
  ev : M.eval t w
  U : ∀ c, c ∈ s.U ↔ c ∈ w.U ∨ c ∈ w'.U
  apart : Disjoint w.U w'.U
  /-- contacts of a colour that the other premise does not have -/
  mem : ∀ c, w'.S c = ∅ → ∀ z, z ∈ s.S c ↔ z = x ∧ c ∈ o ∨ z ∈ w.S c ∧ z ≠ i::x
  at' : ∀ z, Indep x z → t.concl z ≠ none → s.at' z = w.at' z
  self : w.at' x = ∅

variable {ι κ : Type} {M : Col ι κ} {p q : MPT} {x z : Addr} {u v : St ι κ} {o : Set κ}

lemma child_none_and (h : MGood (.and x p q)) :
    (∀ j, j ≠ 0 → p.concl (j::x) = none) ∧ ∀ j, j ≠ 1 → q.concl (j::x) = none := by
  have w := h.1
  have k (j : ℕ) (a : j ≠ 0) (b : j ≠ 1) : p.concl (j::x) = none ∧ q.concl (j::x) = none := by
    have := h.child_none h.and_self j
    rw [Weak.Marked.and_concl_of_ne (cons_ne_self _ _) (by simpa using a) (by simpa using b)] at this
    exact Option.or_eq_none_iff.mp this
  refine ⟨fun j a => ?_,fun j b => ?_⟩
  · by_cases b : j = 1
    · subst b; exact (w.2.2.2.2.2.2 _).resolve_right w.2.2.2.1
    · exact (k j a b).1
  · by_cases a : j = 0
    · subst a; exact (w.2.2.2.2.2.2 _).resolve_left w.2.2.1
    · exact (k j a b).2

lemma viewL (h : MGood (.and x p q)) (e : M.eval p u) (f : M.eval q v) (d : Disjoint u.U v.U) :
    View M x 0 p u v o (u.and x v o) where
  good := h.and.1
  ev := e
  U _ := Iff.rfl
  apart := d
  self := absent h.and.1.1 h.1.2.2.2.2.1 e
  mem c hc z := by
    by_cases f : z = x
    · subst f
      simp [St.and,mem_andS_self,mem_none (absent h.and.1.1 h.1.2.2.2.2.1 e)]
    · simp only [St.and]; rw [mem_andS f,hc]
      have : z ∈ u.S c → z ≠ 1::x := by
        rintro m rfl; exact mem_none (absent h.and.1.1 ((child_none_and h).1 1 (by simp)) e) m
      simp only [Set.mem_empty_iff_false,or_false,f,false_and,false_or]
      tauto
  at' z i m := by
    rw [St.at_and i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1),
      absent h.and.2.1 ((h.1.2.2.2.2.2.2 z).resolve_left m) f,Set.union_empty]

lemma viewR (h : MGood (.and x p q)) (e : M.eval p u) (f : M.eval q v) (d : Disjoint u.U v.U) :
    View M x 1 q v u o (u.and x v o) where
  good := h.and.2
  ev := f
  U _ := or_comm
  apart := d.symm
  self := absent h.and.2.1 h.1.2.2.2.2.2.1 f
  mem c hc z := by
    by_cases f' : z = x
    · subst f'
      simp [St.and,mem_andS_self,mem_none (absent h.and.2.1 h.1.2.2.2.2.2.1 f)]
    · simp only [St.and]; rw [mem_andS f',hc]
      have : z ∈ v.S c → z ≠ 0::x := by
        rintro m rfl; exact mem_none (absent h.and.2.1 ((child_none_and h).2 0 (by simp)) f) m
      simp only [Set.mem_empty_iff_false,false_or,f',false_and]
      tauto
  at' z i m := by
    rw [St.at_and i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1),
      absent h.and.1.1 ((h.1.2.2.2.2.2.2 z).resolve_right m) e,Set.empty_union]

end Col
end PWS.LKStar.Syn.Need
