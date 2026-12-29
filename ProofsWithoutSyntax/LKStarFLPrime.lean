import ProofsWithoutSyntax.LKStarFNoM3

/-! # Proposition L′ for full proofs, part 2: Lemma R′_F and Theorem L′_F

`G5_LOCAL.md` §6, Proposition L′ (M3 is redundant), for full unit-free LK.
Marks are pushed upwards as in Theorem L_F, but a mark that reaches the
weakening at its own address stays on it, as a marked block `†_y W_y`.
The marked blocks are resolved at the rule below (`LKStarFNoM3`), by O-moves
together with M2 and M1 applied backwards.

* `lemmaR'_F`: marking the selected addresses of an ordinary well-formed full
  proof is equivalent, without M3, to a stack of the missing weakenings over
  the excised proof, in which the weakenings at some addresses of `S` keep
  their marks.
* `theoremL'_F`: `L'Eq π (gc π)`, ending at the excision-based `gc π` exactly.
* `hubIso_iff_markedEq'`: Theorem C‡_F with M3 removed from the generators.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {ι κ : Type} {p q t u v w : FPT} {x y z : Addr} {A B : Formula} {r : URule}
  {a b : Part ι} {S T : Set Addr} {l : List Addr} {n : ℕ} {Γ : ASeq}

/-! ## Pushing marks without M3 -/

/-- A mark that reaches the weakening at its own address stays on it. -/
lemma push_wk' (l : List Addr) (h : FGood (marks l (.wk x A p))) :
    ∃ (b : Bool) (k : List Addr), (b = true ↔ x ∈ l) ∧
      L'Eq (marks l (.wk x A p)) (wkb b x A (marks k p)) ∧ ∀ z, z ≠ x → (z ∈ k ↔ z ∈ l) := by
  induction l with
  | nil => exact ⟨false, [], by simp, L'Eq.refl _, by simp⟩
  | cons y l ih =>
    obtain ⟨b, k, hb, e, m⟩ := ih h.mark
    have c := e.mark (x := y)
    by_cases n : y = x
    · subst y
      cases b
      · exact ⟨true, k, by simp, c, fun z v => by simp [v, m z v]⟩
      · exact ⟨true, k, by simp, c.trans (L'Eq.fwd .m2idem (c.good h)),
          fun z v => by simp [v, m z v]⟩
    cases b
    · exact ⟨false, y::k, by simp [Ne.symm n, hb], c.trans (L'Eq.fwd (.m2wk n) (c.good h)),
        fun z v => by simp [m z v]⟩
    · have d := c.trans (L'Eq.fwd .m2comm (c.good h))
      exact ⟨true, y::k, by simp [hb.mp rfl], d.trans ((L'Eq.fwd (.m2wk n)
        (Context.good (C := .mark x .hole) (d.good h))).mark), fun z v => by simp [m z v]⟩

lemma push_un' (l : List Addr) (h : FGood (marks l (.un r x p))) :
    ∃ k, L'Eq (marks l (.un r x p)) (.un r x (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ if z ∈ Inputs r x then x ∈ l else z ∈ l) := by
  induction l with
  | nil => exact ⟨[],L'Eq.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      refine ⟨Inputs r x ++ k,by rw [marks_append]; exact c.trans (L'Eq.fwd .m2un (c.good h)),?_⟩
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
    refine ⟨y::k,c.trans (L'Eq.fwd (.m2side n) (c.good h)),?_⟩
    intro z nx; simp only [List.mem_cons,m z nx]; split <;> grind

lemma push_mix' (l : List Addr) (h : FGood (marks l (.mix p q))) :
    ∃ j k, L'Eq (marks l (.mix p q)) (.mix (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],L'Eq.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : p.concl y ≠ none
    · have w := ((unmarked_good h.mark).1.2.2 y).resolve_left n
      refine ⟨y::j,k,c.trans (L'Eq.fwd (.m2mixL (by simpa using n)) (c.good h)),?_,?_⟩
      · intro z u; simp [a z u]
      intro z u; simp [b z u,show z ≠ y by rintro rfl; exact u w]
    have m : q.concl y ≠ none := by simpa [FPT.concl,mixOp,not_not.mp n] using v
    refine ⟨j,y::k,c.trans (L'Eq.fwd (.m2mixR (by simpa using m)) (c.good h)),?_,?_⟩
    · intro z u; simp [a z u,show z ≠ y by rintro rfl; exact n u]
    intro z u; simp [b z u]

lemma push_and' (l : List Addr) (h : FGood (marks l (.and x p q))) :
    ∃ j k, L'Eq (marks l (.and x p q)) (.and x (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ if z = 0::x then x ∈ l else z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ if z = 1::x then x ∈ l else z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],L'Eq.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    obtain ⟨_,_,px,qx,d,_,_⟩ := (unmarked_good h.mark).and_facts
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : y = x
    · subst y
      refine ⟨(0::x)::j,(1::x)::k,c.trans (L'Eq.fwd .m2and (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have n0 : y ≠ 0::x := by rintro rfl; exact v (andOp_zero _ _ _)
    have n1 : y ≠ 1::x := by rintro rfl; exact v (andOp_one _ _ _)
    by_cases m : p.concl y ≠ none
    · have w := (d y).resolve_left m
      refine ⟨y::j,k,c.trans (L'Eq.fwd (.m2andL (by simpa using m) n0) (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have r : q.concl y ≠ none := by
      simpa [FPT.concl,andOp,n,n0,n1,not_not.mp m] using v
    refine ⟨j,y::k,c.trans (L'Eq.fwd (.m2andR (by simpa using r) n1) (c.good h)),?_,?_⟩
    · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
    intro z u; simp only [List.mem_cons,b z u]; split <;> grind


/-! ## Marked leaves -/

lemma NT.markPast {b : Bool} {C : Formula} (n : x ≠ y) :
    NT (.mark x (wkb b y C t)) (wkb b y C (.mark x t)) := by
  cases b
  · exact NT.single (.m2wk n)
  · exact (NT.single .m2comm).trans (NT.single (.m2wk n)).mark

/-- Marks over a stack above ∗ move up by M2; a mark that meets its own weakening
stays on it, and a repeated mark is merged by M2. -/
lemma absorb' (s : MPads S .star p) (h : FGood (.mark x p)) (hx : x ∈ S) :
    ∃ v, L'Eq (.mark x p) v ∧ MPads S .star v := by
  induction s with
  | base => exact (h.1.2 rfl).elim
  | @cons b y C t k d ih =>
    by_cases e : x = y
    · subst y
      cases b
      · exact ⟨_, L'Eq.refl _, .cons (b := true) (fun _ => hx) d⟩
      · exact ⟨_, L'Eq.fwd .m2idem h, .cons k d⟩
    · have c := NT.markPast (b := b) (C := C) (t := t) e h
      obtain ⟨v, f, d'⟩ := ih (c.good h).ofWkb
      exact ⟨_, c.trans (f.inWkb b), .cons k d'⟩

lemma marked_ax' (h : FGood (marks l (.ax x y n))) (m : l ≠ []) (hl : ∀ z ∈ l, z ∈ S) :
    Normal' S (marks l (.ax x y n)) .star := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x ∨ z = y := by
        have v := h.1.2
        simp only [marks,FPT.concl,axOp] at v
        split_ifs at v <;> grind
      exact ⟨_, L'Eq.fwd (.m4 w) h,
        .cons (b := false) (fun e => by cases e) (.cons (b := false) (fun e => by cases e) .base)⟩
    obtain ⟨v, e, s⟩ := ih h.mark d (fun z' hz => hl z' (List.mem_cons_of_mem _ hz))
    have c := e.mark (x := z)
    obtain ⟨v', e', s'⟩ := absorb' s (c.good h) (hl z (by simp))
    exact ⟨v', c.trans e', s'⟩

lemma marked_ident' (h : FGood (marks l (.ident x y A))) (m : l ≠ []) (hl : ∀ z ∈ l, z ∈ S) :
    Normal' S (marks l (.ident x y A)) .star := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x ∨ z = y := by
        have v := h.1.2
        simp only [marks,FPT.concl,axOp] at v
        split_ifs at v <;> grind
      exact ⟨_, L'Eq.fwd (.m4id w) h,
        .cons (b := false) (fun e => by cases e) (.cons (b := false) (fun e => by cases e) .base)⟩
    obtain ⟨v, e, s⟩ := ih h.mark d (fun z' hz => hl z' (List.mem_cons_of_mem _ hz))
    have c := e.mark (x := z)
    obtain ⟨v', e', s'⟩ := absorb' s (c.good h) (hl z (by simp))
    exact ⟨v', c.trans e', s'⟩

/-! ## Conjunctions with a dead conjunct -/

/-- Excision kills every address of the dead set. -/
lemma absent_dead {u : FPT} {f : u.Wire → ι} (h : FGood u) (hf : Function.Injective f)
    {T : Set Addr} (hz : z ∈ T) : (prune u f T).concl z = none := by
  have l := prune_result h hf T
  by_cases m : u.concl z = none
  · exact l.absent z m
  obtain ⟨_, _, a⟩ := slot_of h.1 f m
  exact (l.shows a).2 (fun w => (l.valid a).2 w hz)

lemma mem_pull_input (i : z ∈ Inputs r x) (hx : x ∈ S) : z ∈ pull S r x := by
  simp only [pull, Set.mem_ofPred_eq, i, ite_true]
  exact hx

lemma Normal'.restrict (n : Normal' T t u) (h : FGood t)
    (k : ∀ z ∈ T, u.concl z = none → z ∈ S) : Normal' S t u := by
  obtain ⟨v, e, d⟩ := n
  exact ⟨v, e, d.restrict (e.good h) fun z hz _ hn => k z hz hn⟩

lemma force_ne {D : Prop} (hz : z ∈ force S y D) (n : z ≠ y) : z ∈ S := by
  simpa [force, n] using hz

/-- The left conjunct is dead and `x ∉ S`: M1 marks the right conjunct. -/
lemma dead_left' (h : FGood (.and x p q)) (ox : x ∉ S)
    (lp : Normal' (force S (0::x) (x ∈ S)) p (node a)) (z : a.concl (0::x) = none)
    (r : FGood (.mark (1::x) q) → Normal' (force S (1::x) True) (.mark (1::x) q) (node b))
    (w : b.concl (1::x) = none) : Normal' S (.and x p q) (node (a.join b)) := by
  obtain ⟨b0, A, v, m0, e, l⟩ := lp.dead h.and.1 (by simpa using z) h.and_facts.1
  have : b0 = false := by
    cases b0
    · rfl
    · exact absurd (m0 rfl) (by simp [force, ox])
  subst this
  have c := e.andL (t := q) (x := x)
  have d := c.trans (L'Eq.fwd .m1R (c.good h))
  have t := d.good h
  exact .pre d (normal_both' t ⟨_, L'Eq.refl _, .cons (b := false) (fun e => by cases e) l⟩
    (r t.and.2) z w (fun _ hz n => force_ne hz n) (fun _ hz n => force_ne hz n)
    (fun h0 _ => by simpa [force] using h0))

/-- The right conjunct is dead and `x ∉ S`: M1 marks the left conjunct. -/
lemma dead_right' (h : FGood (.and x p q)) (ox : x ∉ S)
    (rq : Normal' (force S (1::x) (x ∈ S)) q (node b)) (w : b.concl (1::x) = none)
    (l : FGood (.mark (0::x) p) → Normal' (force S (0::x) True) (.mark (0::x) p) (node a))
    (z : a.concl (0::x) = none) : Normal' S (.and x p q) (node (a.join b)) := by
  obtain ⟨b1, B, v, m1, e, r⟩ := rq.dead h.and.2 (by simpa using w) h.and_facts.2.1
  have : b1 = false := by
    cases b1
    · rfl
    · exact absurd (m1 rfl) (by simp [force, ox])
  subst this
  have c := e.andR (t := p) (x := x)
  have d := c.trans (L'Eq.fwd .m1L (c.good h))
  have t := d.good h
  exact .pre d (normal_both' t (l t.and.1) ⟨_, L'Eq.refl _, .cons (b := false) (fun e => by cases e) r⟩
    z w (fun _ hz n => force_ne hz n) (fun _ hz n => force_ne hz n)
    (fun _ h1 => by simpa [force] using h1))

/-! ## Lemma R′_F -/

/-- **Lemma R′_F before fixing the order of the stack.** Marking the live roots of
`S` is equivalent, without M3, to a stack over the excised proof whose marked
weakenings lie in `S`. -/
theorem local_prune' (u : FPT) (o : u.Ordinary) (h : FGood u) (f : u.Wire → ι)
    (hf : Function.Injective f) (S : Set Addr) (l : List Addr) (w : FGood (marks l u))
    (c : Covers u l S) : Normal' S (marks l u) (node (prune u f S)) := by
  induction u generalizing S l with
  | ax x y n =>
    have hl : ∀ z ∈ l, z ∈ S := fun z hz =>
      (c z (by simpa using ((marks_wf l _).mp w.1).2 z hz)).mp hz
    simp only [prune]
    split
    next a =>
      apply marked_ax' w ?_ hl
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [FPT.concl,axOp])).mpr a)
      exact List.not_mem_nil ((c y (by simp [FPT.concl,axOp,show y ≠ x from Ne.symm h.1])).mpr a)
    next a =>
      cases l with
      | nil => exact Normal'.refl _
      | cons z l =>
        have m : (FPT.ax x y n).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [FPT.concl,axOp] at m
        split_ifs at m <;> grind
  | ident x y A =>
    have hl : ∀ z ∈ l, z ∈ S := fun z hz =>
      (c z (by simpa using ((marks_wf l _).mp w.1).2 z hz)).mp hz
    simp only [prune]
    split
    next a =>
      apply marked_ident' w ?_ hl
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [FPT.concl,axOp])).mpr a)
      exact List.not_mem_nil
        ((c y (by simp [FPT.concl,axOp,show y ≠ x from Ne.symm h.1.2])).mpr a)
    next a =>
      cases l with
      | nil => exact Normal'.refl _
      | cons z l =>
        have m : (FPT.ident x y A).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [FPT.concl,axOp] at m
        split_ifs at m <;> grind
  | star => exact o.elim
  | mark => exact o.elim
  | wk x A p ih =>
    obtain ⟨b, k, hb, e, d⟩ := push_wk' (p := p) (x := x) (A := A) l w
    apply Normal'.pre e
    refine Normal'.addWkb (fun e' => (c x (by simp [FPT.concl, addRoot])).mp (hb.mp e')) ?_
    refine ih o h.wk f hf S k (e.good w).ofWkb ?_
    intro z m
    have n : z ≠ x := by rintro rfl; exact m (by simpa using h.1.2)
    exact (d z n).trans (c z (by simp only [FPT.concl,addRoot,n,ite_false]; exact m))
  | un r x p ih =>
    obtain ⟨k, e, d⟩ := push_un' (p := p) (x := x) (r := r) l w
    have a := covers_un (p := p) (r := r) (x := x) (unmarked_good w) c d
    have m := ih o h.un f hf (pull S r x) k (e.good w).un a
    apply Normal'.pre e
    simpa only [prune, marks_concl] using normal_rebuild' (e.good w) m
      (fun hx z i => absent_dead h.un hf (mem_pull_input i hx))
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j, k, e, a, b⟩ := push_mix' (p := p) (q := q) l w
    apply Normal'.pre e
    have v := e.good w
    exact normal_mix' v
      (ip o.1 h.mix.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective) S j v.mix.1
        (fun z m => (a z m).trans (c z (mix_ne_none_left m))))
      (iq o.2 h.mix.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective) S k v.mix.2
        (fun z m => (b z m).trans (c z (mix_ne_none_right m))))
  | and x p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j, k, e, a, b⟩ := push_and' (p := p) (q := q) (x := x) l w
    obtain ⟨d, g⟩ := covers_and (p := p) (q := q) (x := x) (unmarked_good w) c a b
    have v := e.good w
    have lp := ip o.1 h.and.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective)
    have rq := iq o.2 h.and.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective)
    have a0 := absent_forced h.and.1 (hf.comp Sum.inl_injective) S (0::x)
    have a1 := absent_forced h.and.2 (hf.comp Sum.inr_injective) S (1::x)
    apply Normal'.pre e
    simp only [prune]
    split
    next m =>
      by_cases hx : x ∈ S
      · have e1 : force S (1::x) (x ∈ S) = force S (1::x) True := by rw [eq_true hx]
        exact normal_both' v (lp _ j v.and.1 d) (rq _ k v.and.2 (e1 ▸ g)) m a1
          (fun _ hz n => force_ne hz n) (fun _ hz n => force_ne hz n) (fun _ _ => hx)
      · exact dead_left' v hx (lp _ j v.and.1 d) m (fun t => rq _ ((1::x)::k) t (add_force g)) a1
    next m =>
      split
      next n =>
        have hx : x ∉ S := by
          intro hx
          apply m
          exact absent_dead h.and.1 (hf.comp Sum.inl_injective) (by simp [force, hx])
        exact dead_right' v hx (rq _ k v.and.2 g) n (fun t => lp _ ((0::x)::j) t (add_force d)) a0
      next n =>
        refine normal_pair' v ((lp _ j v.and.1 d).restrict v.and.1 ?_)
          ((rq _ k v.and.2 g).restrict v.and.2 ?_) m n
        · intro z hz hn
          refine force_ne hz ?_
          rintro rfl
          rw [node_concl] at hn
          exact m hn
        · intro z hz hn
          refine force_ne hz ?_
          rintro rfl
          rw [node_concl] at hn
          exact n hn

/-- **Lemma R′_F.** Marking the live occurrences of `S` is equivalent, by O1–O4, M1,
M2, M4 and M5 alone, to the missing weakenings over the excised proof. Some of these
weakenings keep their marks, at addresses of `S`. -/
theorem lemmaR'_F (h : FGood u) (o : u.Ordinary) (S : Set Addr) :
    ∃ v, L'Eq (marks (select u S) u) v ∧ MPads S (baseOf (excise u S)) v ∧
      v.concl = u.concl := by
  have w : FGood (marks (select u S) u) :=
    ⟨(marks_wf _ _).mpr ⟨h.1, fun z m => ((mem_select u S z).mp m).2⟩,
      by rw [marks_concl]; exact h.2⟩
  have c : Covers u (select u S) S := by
    intro z m; simp [m]
  obtain ⟨v, e, d⟩ := local_prune' u o h _root_.id Function.injective_id S _ w c
  refine ⟨v, e, ?_, ?_⟩
  · have k : node (prune u _root_.id S) = baseOf (excise u S) := node_eq _
    rw [← k]; exact d
  · rw [← e.structural.2, marks_concl]

/-- **Theorem L′_F (Proposition L′).** Every ordinary well-formed full proof is
equivalent to its garbage collection by O1–O4, M1, M2, M4 and M5. M3 is not used. -/
theorem theoremL'_F (h : FGood u) (o : u.Ordinary) : L'Eq u (gc u) := by
  have c : Covers u [] ∅ := by intro z _; simp
  have r := local_prune' u o h _root_.id Function.injective_id ∅ [] h c
  have e : node (prune u _root_.id ∅) = excCore u := by
    rw [node_eq]; exact congrArg baseOf (ε_core o)
  rw [e] at r
  exact r.finish h (restore_pads _ _ .base) (gc_proves h o).good
    (gc_proves h o).2.1

/-! ## Every vertex is a proof of the conclusion -/

/-- Chains without M3 through well-formed proofs of `Γ`. -/
def L'Path (Γ : ASeq) : FPT → FPT → Prop := PathIn (fun v => FProves v Γ) LStep'

lemma LStep'.proves (s : LStep' p q) : FProves p Γ ↔ FProves q Γ := by
  obtain ⟨w, c⟩ := s.step.structural
  unfold FProves
  rw [w, c]

lemma L'Eq.path (e : L'Eq p q) (h : FProves p Γ) : L'Path Γ p q :=
  PathIn.of_eqvGen e (fun s => s.proves) h

/-- **Theorem L′_F, with every vertex a well-formed proof of `Γ`.** -/
theorem theoremL'_F_path (h : FProves u Γ) (o : u.Ordinary) : L'Path Γ u (gc u) :=
  (theoremL'_F h.good o).path h

/-- On an embedded LK*W proof, the chain ends at the embedded LK*W garbage collection. -/
theorem theoremL'_F_ofW {w : WPT} (h : WGood w) : L'Eq (ofW w) (ofW (Weak.gc w)) := by
  rw [← gc_ofW h]
  exact theoremL'_F (ofW_good h) (ofW_ordinary w)

/-! ## Theorem C‡_F without M3 -/

/-- The generators of Theorem C‡_F with M3 removed: the 24 rotation families, E,
binary D and the rules of `LRule'`, in arbitrary contexts. -/
inductive CStep' : FPT → FPT → Prop where
  | loc {p q : FPT} : LRule' p q → FGood p → CStep' p q
  | perm {p q : FPT} : Rotation p q → CStep' p q
  | eConj {p q : Addr} {A B : Formula} (h : FGood (.ident p q (.conj A B))) :
      CStep' (.ident p q (.conj A B))
        (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | eDisj {p q : Addr} {A B : Formula} (h : FGood (.ident p q (.disj A B))) :
      CStep' (.ident p q (.disj A B))
        (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | d {x : Addr} {ρ : FPT} (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))) :
      CStep' (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))
        (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))))
  | ctx {p q : FPT} (C : Context) : CStep' p q → CStep' (C.plug p) (C.plug q)

theorem CStep'.step (s : CStep' p q) : Step p q := by
  induction s with
  | loc m h => exact .localRule m.lrule.rule h
  | perm m => exact .perm m
  | eConj h => exact .localRule .eConj h
  | eDisj h => exact .localRule .eDisj h
  | d h => exact .localRule .d h
  | ctx C _ ih => exact .ctx C ih

/-- Marked equivalence without M3. -/
def MarkedEq' : FPT → FPT → Prop := Relation.EqvGen CStep'

namespace MarkedEq'

lemma one (s : CStep' p q) : MarkedEq' p q := .rel _ _ s
lemma refl (p : FPT) : MarkedEq' p p := Relation.EqvGen.refl _

lemma ctx (C : Context) (e : MarkedEq' p q) : MarkedEq' (C.plug p) (C.plug q) := by
  induction e with
  | rel _ _ s => exact one (.ctx C s)
  | refl => exact refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

lemma markedEq (e : MarkedEq' p q) : MarkedEq p q := by
  induction e with
  | rel _ _ s => exact MarkedEq.one s.step
  | refl => exact MarkedEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma of_l'Eq (e : L'Eq p q) : MarkedEq' p q := by
  induction e with
  | rel _ _ s =>
    induction s with
    | rule m h => exact one (.loc m h)
    | ctx C _ ih => exact ih.ctx C
  | refl => exact refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

lemma of_excEqF (e : ExcEqF p q) : MarkedEq' p q := by
  induction e with
  | rel _ _ s =>
    obtain ⟨C, _, r⟩ := s
    apply ctx C
    cases r with
    | rot m _ => exact one (.perm m)
    | eConj h => exact one (.eConj h)
    | eDisj h => exact one (.eDisj h)
    | d h _ => exact one (.d h)
    | gc h o => exact of_l'Eq (theoremL'_F h o)
  | refl => exact refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

end MarkedEq'

/-- **Theorem C‡_F without M3.** Two ordinary full proofs of `Γ` have isomorphic
hubs iff they are related by the 24 families, E, binary D and the local rules
other than M3, in contexts. -/
theorem hubIso_iff_markedEq' (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) : HubIso p q ↔ MarkedEq' p q :=
  ⟨fun h => MarkedEq'.of_excEqF ((theoremBF hp hq op oq).mp h),
    fun e => (hubIso_iff_markedEq hp hq op oq).mpr e.markedEq⟩

/-- **Theorem C‡_F without M3, fixed-target Annals version.** -/
theorem annalsIso_iff_markedEq' (hp : FProves p Γ) (hq : FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) :
    (toCombinatorialProof hp op).toData.Iso (toCombinatorialProof hq oq).toData ↔
      MarkedEq' p q :=
  (annalsIso_iff_hubIso hp hq op oq).trans (hubIso_iff_markedEq' hp hq op oq)

end PWS.LKStar.Weak.Full
