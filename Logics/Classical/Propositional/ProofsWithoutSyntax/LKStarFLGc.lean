import ProofsWithoutSyntax.LKStarFLRed

/-! # Theorem L_F: directed local garbage collection for full proofs

`G5_FULL.md` §3 and `G5_LOCAL.md` §6, for full unit-free LK. This ports
`LKStarMPush` and `LKStarMLocal`: marks are pushed through the rules, a dead
atomic axiom or compound identity is erased by M4, and the excised proof
reappears under a stack of weakenings.

* `lemmaR_F`: marking the selected addresses of an ordinary well-formed full
  proof reduces to the stack of missing weakenings over the excised proof.
* `theoremL_F`: `LRed π (gc π)`, with the excision-based `gc` of
  `LKStarFCollect`, using only O1–O4 and M1–M5.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type} {p q t u v w : FPT} {x y z : Addr} {A B : Formula} {r : URule}
  {a b : Part ι} {S : Set Addr} {l : List Addr} {n : ℕ}

lemma marks_append (a b : List Addr) (t : FPT) : marks (a ++ b) t = marks a (marks b t) := by
  induction a <;> simp [marks, *]

lemma unmarked_good (h : FGood (marks l t)) : FGood t := by
  exact ⟨((marks_wf _ _).mp h.1).1,by simpa using h.2⟩

lemma push_wk (l : List Addr) (h : FGood (marks l (.wk x A p))) :
    ∃ k, LRed (marks l (.wk x A p)) (.wk x A (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ z ∈ l) := by
  induction l with
  | nil => exact ⟨[],LRed.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      exact ⟨k,c.trans (LRed.single .m3 (c.good h)),fun z v => by simp [v,m z v]⟩
    exact ⟨y::k,c.trans (LRed.single (.m2wk n) (c.good h)),fun z v => by simp [m z v]⟩

lemma push_un (l : List Addr) (h : FGood (marks l (.un r x p))) :
    ∃ k, LRed (marks l (.un r x p)) (.un r x (marks k p)) ∧
      ∀ z, z ≠ x → (z ∈ k ↔ if z ∈ Inputs r x then x ∈ l else z ∈ l) := by
  induction l with
  | nil => exact ⟨[],LRed.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨k,e,m⟩ := ih h.mark
    have c := e.mark (x:=y)
    by_cases n : y = x
    · subst y
      refine ⟨Inputs r x ++ k,by rw [marks_append]; exact c.trans (LRed.single .m2un (c.good h)),?_⟩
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
    refine ⟨y::k,c.trans (LRed.single (.m2side n) (c.good h)),?_⟩
    intro z nx; simp only [List.mem_cons,m z nx]; split <;> grind

lemma push_mix (l : List Addr) (h : FGood (marks l (.mix p q))) :
    ∃ j k, LRed (marks l (.mix p q)) (.mix (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],LRed.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : p.concl y ≠ none
    · have w := ((unmarked_good h.mark).1.2.2 y).resolve_left n
      refine ⟨y::j,k,c.trans (LRed.single (.m2mixL (by simpa using n)) (c.good h)),?_,?_⟩
      · intro z u; simp [a z u]
      intro z u; simp [b z u,show z ≠ y by rintro rfl; exact u w]
    have m : q.concl y ≠ none := by simpa [FPT.concl,mixOp,not_not.mp n] using v
    refine ⟨j,y::k,c.trans (LRed.single (.m2mixR (by simpa using m)) (c.good h)),?_,?_⟩
    · intro z u; simp [a z u,show z ≠ y by rintro rfl; exact n u]
    intro z u; simp [b z u]

lemma push_and (l : List Addr) (h : FGood (marks l (.and x p q))) :
    ∃ j k, LRed (marks l (.and x p q)) (.and x (marks j p) (marks k q)) ∧
      (∀ z, p.concl z ≠ none → (z ∈ j ↔ if z = 0::x then x ∈ l else z ∈ l)) ∧
      (∀ z, q.concl z ≠ none → (z ∈ k ↔ if z = 1::x then x ∈ l else z ∈ l)) := by
  induction l with
  | nil => exact ⟨[],[],LRed.refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨j,k,e,a,b⟩ := ih h.mark
    have c := e.mark (x:=y)
    obtain ⟨_,_,px,qx,d,_,_⟩ := (unmarked_good h.mark).and_facts
    have v := h.1.2
    rw [marks_concl] at v
    by_cases n : y = x
    · subst y
      refine ⟨(0::x)::j,(1::x)::k,c.trans (LRed.single .m2and (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have n0 : y ≠ 0::x := by rintro rfl; exact v (andOp_zero _ _ _)
    have n1 : y ≠ 1::x := by rintro rfl; exact v (andOp_one _ _ _)
    by_cases m : p.concl y ≠ none
    · have w := (d y).resolve_left m
      refine ⟨y::j,k,c.trans (LRed.single (.m2andL (by simpa using m) n0) (c.good h)),?_,?_⟩
      · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
      intro z u; simp only [List.mem_cons,b z u]; split <;> grind
    have r : q.concl y ≠ none := by
      simpa [FPT.concl,andOp,n,n0,n1,not_not.mp m] using v
    refine ⟨j,y::k,c.trans (LRed.single (.m2andR (by simpa using r) n1) (c.good h)),?_,?_⟩
    · intro z u; simp only [List.mem_cons,a z u]; split <;> grind
    intro z u; simp only [List.mem_cons,b z u]; split <;> grind

/-- On a stack above ∗ all markers are absorbed by M2 and M3. -/
lemma absorb (s : Pads .star p) (h : FGood (.mark x p)) : LRed (.mark x p) p := by
  induction s with
  | base => exact (h.1.2 rfl).elim
  | @wk y A p _ ih =>
    by_cases e : x = y
    · subst y; exact LRed.single .m3 h
    have c := LRed.single (.m2wk e) h
    exact c.trans (ih (c.good h).wk).wk

lemma marked_ax (h : FGood (marks l (.ax x y n))) (m : l ≠ []) :
    Normal (marks l (.ax x y n)) .star := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x ∨ z = y := by
        have v := h.1.2
        simp only [marks,FPT.concl,axOp] at v
        split_ifs at v <;> grind
      exact ⟨_,LRed.single (.m4 w) h,.wk (.wk .base)⟩
    obtain ⟨v,e,s⟩ := ih h.mark d
    have c := e.mark (x:=z)
    exact ⟨v,c.trans (absorb s (c.good h)),s⟩

/-- M4 on a compound identity: a marked identity collapses onto ∗. -/
lemma marked_ident (h : FGood (marks l (.ident x y A))) (m : l ≠ []) :
    Normal (marks l (.ident x y A)) .star := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x ∨ z = y := by
        have v := h.1.2
        simp only [marks,FPT.concl,axOp] at v
        split_ifs at v <;> grind
      exact ⟨_,LRed.single (.m4id w) h,.wk (.wk .base)⟩
    obtain ⟨v,e,s⟩ := ih h.mark d
    have c := e.mark (x:=z)
    exact ⟨v,c.trans (absorb s (c.good h)),s⟩

/-- The first premise has lost its operand. Expose that weakening and mark the
second premise while its complete proof is still present. -/
lemma dead_left (h : FGood (.and x p q)) (l : Normal p (node a)) (z : a.concl (0::x) = none)
    (r : FGood (.mark (1::x) q) → Normal (.mark (1::x) q) (node b))
    (w : b.concl (1::x) = none) : Normal (.and x p q) (node (a.join b)) := by
  obtain ⟨A,v,e,s⟩ := l.dead h.and.1 (by simpa using z) h.and_facts.1
  have c := e.andL (x:=x) (t:=q)
  have d := c.trans (LRed.single .m1R (c.good h))
  have t := d.good h
  exact .pre d (normal_both t ⟨_,LRed.refl _,.wk s⟩ (r t.and.2) z w)

lemma dead_right (h : FGood (.and x p q)) (r : Normal q (node b)) (w : b.concl (1::x) = none)
    (l : FGood (.mark (0::x) p) → Normal (.mark (0::x) p) (node a))
    (z : a.concl (0::x) = none) : Normal (.and x p q) (node (a.join b)) := by
  obtain ⟨B,v,e,s⟩ := r.dead h.and.2 (by simpa using w) h.and_facts.2.1
  have c := e.andR (x:=x) (t:=p)
  have d := c.trans (LRed.single .m1L (c.good h))
  have t := d.good h
  exact .pre d (normal_both t (l t.and.1) ⟨_,LRed.refl _,.wk s⟩ z w)

/-- Excision cannot retain an occurrence explicitly forced out. -/
lemma absent_forced {u : FPT} {f : u.Wire → ι} (h : FGood u) (hf : Function.Injective f)
    (S : Set Addr) (x : Addr) : (prune u f (force S x True)).concl x = none := by
  have l := prune_result h hf (force S x True)
  by_cases m : u.concl x = none
  · exact l.absent x m
  obtain ⟨_,_,a⟩ := slot_of h.1 f m
  exact (l.shows a).2 (fun w => (l.valid a).2 w (by simp [force]))

/-- A list represents the forced set on live roots. Order, repetitions and the
behaviour of the predicate outside the domain are irrelevant. -/
def Covers (p : FPT) (l : List Addr) (S : Set Addr) :=
  ∀ z, p.concl z ≠ none → (z ∈ l ↔ z ∈ S)

lemma add_force {D : Prop} (h : Covers p l (force S x D)) : Covers p (x::l) (force S x True) := by
  intro z m
  have e := h z m
  by_cases n : z = x <;> simp [force,n] at e ⊢; assumption

lemma covers_un (h : FGood (.un r x p)) (c : Covers (.un r x p) l S) {k : List Addr}
    (d : ∀ z, z ≠ x → (z ∈ k ↔ if z ∈ Inputs r x then x ∈ l else z ∈ l)) :
    Covers p k (pull S r x) := by
  intro z m
  have nx : z ≠ x := by rintro rfl; exact m h.1.2.2
  rw [d z nx]
  simp only [pull,Set.mem_ofPred_eq]
  split
  · exact c x h.un_seq
  next n => exact c z (wconcl_un_ne_none_of m n h.1.2.2)

lemma covers_and (h : FGood (.and x p q)) (c : Covers (.and x p q) l S) {j k : List Addr}
    (d : ∀ z, p.concl z ≠ none → (z ∈ j ↔ if z = 0::x then x ∈ l else z ∈ l))
    (e : ∀ z, q.concl z ≠ none → (z ∈ k ↔ if z = 1::x then x ∈ l else z ∈ l)) :
    Covers p j (force S (0::x) (x ∈ S)) ∧ Covers q k (force S (1::x) (x ∈ S)) := by
  obtain ⟨a,b,px,qx,_,p1,q0⟩ := h.and_facts
  have mx : (FPT.and x p q).concl x ≠ none := by simpa [FPT.concl] using andSeq_live a b
  constructor
  · intro z m
    rw [d z m]
    simp only [force,Set.mem_ofPred_eq]
    split
    · exact c x mx
    next n =>
      apply c
      rw [and_concl_of_ne (by rintro rfl; exact m px) n (by rintro rfl; exact m p1)]
      exact or_ne_none_left m
  intro z m
  rw [e z m]
  simp only [force,Set.mem_ofPred_eq]
  split
  · exact c x mx
  next n =>
    apply c
    rw [and_concl_of_ne (by rintro rfl; exact m qx) (by rintro rfl; exact m q0) n]
    simp [m]

/-- Lemma R_F before prescribing an order for the final weakening stack. -/
theorem local_prune (u : FPT) (o : u.Ordinary) (h : FGood u) (f : u.Wire → ι)
    (hf : Function.Injective f) (S : Set Addr) (l : List Addr) (w : FGood (marks l u))
    (c : Covers u l S) : Normal (marks l u) (node (prune u f S)) := by
  induction u generalizing S l with
  | ax x y n =>
    simp only [prune]
    split
    next a =>
      apply marked_ax w
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [FPT.concl,axOp])).mpr a)
      exact List.not_mem_nil ((c y (by simp [FPT.concl,axOp,show y ≠ x from Ne.symm h.1])).mpr a)
    next a =>
      cases l with
      | nil => exact Normal.refl _
      | cons z l =>
        have m : (FPT.ax x y n).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [FPT.concl,axOp] at m
        split_ifs at m <;> grind
  | ident x y A =>
    simp only [prune]
    split
    next a =>
      apply marked_ident w
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [FPT.concl,axOp])).mpr a)
      exact List.not_mem_nil
        ((c y (by simp [FPT.concl,axOp,show y ≠ x from Ne.symm h.1.2])).mpr a)
    next a =>
      cases l with
      | nil => exact Normal.refl _
      | cons z l =>
        have m : (FPT.ident x y A).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [FPT.concl,axOp] at m
        split_ifs at m <;> grind
  | star => exact o.elim
  | mark => exact o.elim
  | wk x A p ih =>
    obtain ⟨k,e,d⟩ := push_wk (p:=p) (x:=x) (A:=A) l w
    apply Normal.pre e
    apply Normal.wk
    refine ih o h.wk f hf S k (e.good w).wk ?_
    intro z m
    have n : z ≠ x := by rintro rfl; exact m (by simpa using h.1.2)
    exact (d z n).trans (c z (by simp only [FPT.concl,addRoot,n,ite_false]; exact m))
  | un r x p ih =>
    obtain ⟨k,e,d⟩ := push_un (p:=p) (x:=x) (r:=r) l w
    have a := covers_un (p:=p) (r:=r) (x:=x) (unmarked_good w) c d
    have m := ih o h.un f hf (pull S r x) k (e.good w).un a
    apply Normal.pre e
    simpa only [prune,marks_concl] using normal_rebuild (e.good w) m
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j,k,e,a,b⟩ := push_mix (p:=p) (q:=q) l w
    apply Normal.pre e
    have v := e.good w
    exact normal_mix v
      (ip o.1 h.mix.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective) S j v.mix.1
        (fun z m => (a z m).trans (c z (mix_ne_none_left m))))
      (iq o.2 h.mix.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective) S k v.mix.2
        (fun z m => (b z m).trans (c z (mix_ne_none_right m))))
  | and x p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j,k,e,a,b⟩ := push_and (p:=p) (q:=q) (x:=x) l w
    obtain ⟨d,g⟩ := covers_and (p:=p) (q:=q) (x:=x) (unmarked_good w) c a b
    have v := e.good w
    have lp := ip o.1 h.and.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective)
    have rq := iq o.2 h.and.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective)
    apply Normal.pre e
    simp only [prune]
    split
    next m =>
      exact dead_left v (lp _ j v.and.1 d) m
        (fun t => rq _ ((1::x)::k) t (add_force g))
        (absent_forced h.and.2 (hf.comp Sum.inr_injective) S _)
    next m =>
      split
      next n =>
        exact dead_right v (rq _ k v.and.2 g) n
          (fun t => lp _ ((0::x)::j) t (add_force d))
          (absent_forced h.and.1 (hf.comp Sum.inl_injective) S _)
      next n => exact normal_pair v (lp _ j v.and.1 d) (rq _ k v.and.2 g) m n

/-! ## Lemma R_F and Theorem L_F -/

lemma restore_pads (Γ : ASeq) (l : List Addr) (d : Pads p t) : Pads p (restore Γ l t) := by
  induction l generalizing t with
  | nil => exact d
  | cons x l ih => exact ih (t := put Γ x t) (.wk d)

/-- The proof kept by excision, or ∗ when nothing survives. -/
def baseOf : Option FPT → FPT
  | none => .star
  | some u => u

lemma node_eq (a : Part ι) : node a = baseOf a.proof := by cases a <;> rfl

/-- The addresses marked in Lemma R_F: the live conclusion occurrences in `S`. -/
def select (p : FPT) (S : Set Addr) : List Addr :=
  ((candidates p).filter fun z => z ∈ S ∧ p.concl z ≠ none).toList

@[simp] lemma mem_select (p : FPT) (S : Set Addr) (z : Addr) :
    z ∈ select p S ↔ z ∈ S ∧ p.concl z ≠ none := by
  simp only [select,Finset.mem_toList,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨covered h.2,h⟩⟩

/-- Lemma R_F with arbitrary input order, repeated marks allowed and arbitrary
output order. The second list enumerates exactly the missing occurrences. -/
theorem lemmaR_order_F (h : FGood u) (o : u.Ordinary) (S : Set Addr) (l k : List Addr)
    (hl : ∀ z, z ∈ l ↔ z ∈ S ∧ u.concl z ≠ none)
    (d : k.Nodup) (e : ∀ z, z ∈ k ↔ u.concl z ≠ none ∧ (baseOf (excise u S)).concl z = none) :
    LRed (marks l u) (restore u.concl k (baseOf (excise u S))) := by
  have w : FGood (marks l u) :=
    ⟨(marks_wf l _).mpr ⟨h.1,fun z m => ((hl z).mp m).2⟩, by rw [marks_concl]; exact h.2⟩
  have c : Covers u l S := by
    intro z m; simp [hl z,m]
  have r := local_prune u o h _root_.id Function.injective_id S l w c
  have a : node (prune u _root_.id S) = baseOf (excise u S) := node_eq _
  rw [← a] at e ⊢
  have v := prune_result h Function.injective_id S
  obtain ⟨p,b,g⟩ := r
  obtain ⟨hw,hc,-⟩ := restore_spec k d (g.good (b.good w)).1 (by simpa using v.subseq h) e
    (_root_.id : (node (prune u _root_.id S)).Wire → _)
  exact Normal.finish ⟨_,b,g⟩ w (restore_pads _ _ .base) ⟨hw,by rw [hc]; exact h.2⟩
    (by rw [hc,marks_concl])

/-- The live conclusion occurrences missing from the excised proof. -/
def missing (u : FPT) (S : Set Addr) : List Addr :=
  ((candidates u).filter fun z => u.concl z ≠ none ∧ (baseOf (excise u S)).concl z = none).toList

/-- **Lemma R_F.** Marking the live occurrences of `S` reduces, by O1–O4 and
M1–M5 only, to the missing weakenings over the excised proof. -/
theorem lemmaR_F (h : FGood u) (o : u.Ordinary) (S : Set Addr) :
    LRed (marks (select u S) u) (restore u.concl (missing u S) (baseOf (excise u S))) := by
  refine lemmaR_order_F h o S _ _ (mem_select u S) (Finset.nodup_toList _) ?_
  intro z
  simp only [missing,Finset.mem_toList,Finset.mem_filter]
  exact ⟨And.right,fun m => ⟨covered m.1,m⟩⟩

theorem lemmaR_F_some (h : FGood u) (o : u.Ordinary) {v : FPT} (e : excise u S = some v) :
    LRed (marks (select u S) u) (restore u.concl (missing u S) v) := by
  have r := lemmaR_F h o S
  rw [e,baseOf] at r
  exact r

theorem lemmaR_F_none (h : FGood u) (o : u.Ordinary) (e : excise u S = none) :
    LRed (marks (select u S) u) (restore u.concl (missing u S) .star) := by
  have r := lemmaR_F h o S
  rw [e,baseOf] at r
  exact r

/-- **Theorem L_F.** Every ordinary well-formed full proof reduces to its
garbage collection by O1–O4 and M1–M5 alone, in the direction of the rules. -/
theorem theoremL_F (h : FGood u) (o : u.Ordinary) : LRed u (gc u) := by
  have d : (dead u).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have e : excise u ∅ = some (excCore u) := ε_core o
  have s := lemmaR_order_F h o ∅ [] (dead u) (by simp) d (by simp [e,baseOf,dead,mem_dead])
  rw [e,baseOf] at s
  exact s

/-! ## Every vertex is a proof of the conclusion -/

/-- Each local step is one local rule, with a well-formed redex, in one context. -/
theorem LStep.exists_ctx (s : LStep p q) :
    ∃ (C : Context) (a b : FPT), LRule a b ∧ FGood a ∧ p = C.plug a ∧ q = C.plug b := by
  induction s with
  | rule m h => exact ⟨.hole, _, _, m, h, rfl, rfl⟩
  | ctx C _ ih =>
    obtain ⟨D, a, b, m, h, rfl, rfl⟩ := ih
    exact ⟨C.comp D, a, b, m, h, (Context.plug_comp C D a).symm, (Context.plug_comp C D b).symm⟩

/-- A local edge between two well-formed proofs of `Γ`. -/
def LEdge (Γ : ASeq) (a b : FPT) : Prop := LStep a b ∧ FProves a Γ ∧ FProves b Γ

/-- Along a directed local reduction from a proof of `Γ`, every vertex is a
well-formed proof of `Γ`. -/
theorem LRed.path {Γ : ASeq} (e : LRed p q) (h : FProves p Γ) :
    Relation.ReflTransGen (LEdge Γ) p q := by
  induction e with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c e s ih =>
    have hb : FProves b Γ := by
      obtain ⟨w, k⟩ := LRed.structural e
      exact ⟨w.mp h.1, k.symm.trans h.2.1, h.2.2⟩
    obtain ⟨w, k⟩ := s.step.structural
    exact ih.tail ⟨s, hb, w.mp hb.1, k.symm.trans hb.2.1, hb.2.2⟩

/-- **Theorem L_F, with every vertex a proof of `Γ`.** -/
theorem theoremL_F_path {Γ : ASeq} (h : FProves u Γ) (o : u.Ordinary) :
    Relation.ReflTransGen (LEdge Γ) u (gc u) :=
  (theoremL_F h.good o).path h

/-! ## Agreement with the LK*W theorem -/

/-- On an embedded LK*W proof, Theorem L_F ends at the embedded LK*W garbage
collection. -/
theorem theoremL_F_ofW {w : WPT} (h : WGood w) : LRed (ofW w) (ofW (Weak.gc w)) := by
  rw [← gc_ofW h]
  exact theoremL_F (ofW_good h) (ofW_ordinary w)

/-- The check against `Marked.theoremL`: the directed full reduction and the
lifted LK*W local equivalence connect the same two trees. -/
theorem theoremL_F_agrees {w : WPT} (h : WGood w) :
    LRed (ofW w) (ofW (Weak.gc w)) ∧ MarkedEq (ofW w) (ofW (Weak.gc w)) :=
  ⟨theoremL_F_ofW h, lift_steps (Marked.theoremL h)⟩

end PWS.LKStar.Weak.Full
