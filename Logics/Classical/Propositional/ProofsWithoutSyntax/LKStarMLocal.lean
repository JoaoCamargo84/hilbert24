import ProofsWithoutSyntax.LKStarMPush

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

variable {l : List Addr} {a b : Part ι} {n : ℕ}

/-- On a stack above ∗ all markers are absorbed by M2 and M3. -/
lemma absorb (s : Pads .star p) (h : MGood (.mark x p)) : LocalEq (.mark x p) p := by
  induction s with
  | base => exact (h.1.2 rfl).elim
  | @wk y A p _ ih =>
    by_cases e : x = y
    · subst y; exact Travel.single .m3 h
    have c := Travel.single (.m2wk e) h
    exact c.trans (ih (c.good h).wk).wk

lemma marked_ax (h : MGood (marks l (.ax x y n))) (m : l ≠ []) :
    Normal (marks l (.ax x y n)) .star := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases d : l = []
    · subst l
      have w : z = x ∨ z = y := by
        have v := h.1.2
        simp only [marks,MPT.concl,axOp] at v
        split_ifs at v <;> grind
      exact ⟨_,Travel.single (.m4 w) h,.wk (.wk .base)⟩
    obtain ⟨v,e,s⟩ := ih h.mark d
    have c := e.mark (x:=z)
    exact ⟨v,c.trans (absorb s (c.good h)),s⟩

/-- The first premise has lost its operand. Expose that weakening and mark the
second premise while its complete proof is still present. -/
lemma dead_left (h : MGood (.and x p q)) (l : Normal p (node a)) (z : a.concl (0::x) = none)
    (r : MGood (.mark (1::x) q) → Normal (.mark (1::x) q) (node b))
    (w : b.concl (1::x) = none) : Normal (.and x p q) (node (a.join b)) := by
  obtain ⟨A,v,e,s⟩ := l.dead h.and.1 (by simpa using z) h.and_facts.1
  have c := e.andL (x:=x) (t:=q)
  have d := c.trans (Travel.single .m1R (c.good h))
  have t := d.good h
  exact .pre d (normal_both t ⟨_,Steps.refl _,.wk s⟩ (r t.and.2) z w)

lemma dead_right (h : MGood (.and x p q)) (r : Normal q (node b)) (w : b.concl (1::x) = none)
    (l : MGood (.mark (0::x) p) → Normal (.mark (0::x) p) (node a))
    (z : a.concl (0::x) = none) : Normal (.and x p q) (node (a.join b)) := by
  obtain ⟨B,v,e,s⟩ := r.dead h.and.2 (by simpa using w) h.and_facts.2.1
  have c := e.andR (x:=x) (t:=p)
  have d := c.trans (Travel.single .m1L (c.good h))
  have t := d.good h
  exact .pre d (normal_both t (l t.and.1) ⟨_,Steps.refl _,.wk s⟩ z w)

/-- The G5b result cannot retain an occurrence explicitly forced out. -/
lemma absent_forced {u : WPT} {f : u.Wire → ι} (h : WGood u) (hf : Function.Injective f)
    (S : Set Addr) (x : Addr) : (prune u f (force S x True)).concl x = none := by
  have l := prune_result h hf (force S x True)
  by_cases m : u.concl x = none
  · exact l.absent x m
  obtain ⟨_,_,a⟩ := Weak.slot_of h.1 f m
  exact (l.shows a).2 (fun w => (l.valid a).2 w (by simp [force]))

/-- A list represents the forced set on live roots. Order, repetitions and the
behaviour of the predicate outside the domain are irrelevant. -/
def Covers (p : MPT) (l : List Addr) (S : Set Addr) :=
  ∀ z, p.concl z ≠ none → (z ∈ l ↔ z ∈ S)

lemma add_force {D : Prop} (h : Covers p l (force S x D)) : Covers p (x::l) (force S x True) := by
  intro z m
  have e := h z m
  by_cases n : z = x <;> simp [force,n] at e ⊢; assumption

lemma covers_un (h : MGood (.un r x p)) (c : Covers (.un r x p) l S) {k : List Addr}
    (d : ∀ z, z ≠ x → (z ∈ k ↔ if z ∈ Inputs r x then x ∈ l else z ∈ l)) :
    Covers p k (pull S r x) := by
  intro z m
  have nx : z ≠ x := by rintro rfl; exact m h.1.2.2
  rw [d z nx]
  simp only [pull,Set.mem_ofPred_eq]
  split
  · exact c x h.un_seq
  next n => exact c z (wconcl_un_ne_none_of m n h.1.2.2)

lemma covers_and (h : MGood (.and x p q)) (c : Covers (.and x p q) l S) {j k : List Addr}
    (d : ∀ z, p.concl z ≠ none → (z ∈ j ↔ if z = 0::x then x ∈ l else z ∈ l))
    (e : ∀ z, q.concl z ≠ none → (z ∈ k ↔ if z = 1::x then x ∈ l else z ∈ l)) :
    Covers p j (force S (0::x) (x ∈ S)) ∧ Covers q k (force S (1::x) (x ∈ S)) := by
  obtain ⟨a,b,px,qx,_,p1,q0⟩ := h.and_facts
  have mx : (MPT.and x p q).concl x ≠ none := by simpa [MPT.concl] using andSeq_live a b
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

/-- Lemma R before prescribing an order for the final weakening stack. -/
theorem local_prune (u : WPT) (h : WGood u) (f : u.Wire → ι) (hf : Function.Injective f)
    (S : Set Addr) (l : List Addr) (w : MGood (marks l (embed u))) (c : Covers (embed u) l S) :
    Normal (marks l (embed u)) (node (prune u f S)) := by
  induction u generalizing S l with
  | ax x y n =>
    simp only [prune]
    split
    next a =>
      apply marked_ax w
      rintro rfl
      rcases a with a|a
      · exact List.not_mem_nil ((c x (by simp [embed,MPT.concl,axOp])).mpr a)
      exact List.not_mem_nil ((c y (by simp [embed,MPT.concl,axOp,show y ≠ x from Ne.symm h.1])).mpr a)
    next a =>
      cases l with
      | nil => exact Normal.refl _
      | cons z l =>
        have m : (embed (.ax x y n)).concl z ≠ none := by simpa using w.1.2
        have v := (c z m).mp (by simp)
        simp only [embed,MPT.concl,axOp] at m
        split_ifs at m <;> grind
  | wk x A p ih =>
    obtain ⟨k,e,d⟩ := push_wk (p:=embed p) (x:=x) (A:=A) l w
    apply Normal.pre e
    apply Normal.wk
    refine ih h.wk f hf S k (e.good w).wk ?_
    intro z m
    have n : z ≠ x := by rintro rfl; exact m (by simpa using h.1.2)
    exact (d z n).trans (c z (by simp only [embed,MPT.concl,addRoot,ite_eq_right n]; exact m))
  | un r x p ih =>
    obtain ⟨k,e,d⟩ := push_un (p:=embed p) (x:=x) (r:=r) l w
    have a := covers_un (p:=embed p) (r:=r) (x:=x) (unmarked_good w) c d
    have m := ih h.un f hf (pull S r x) k (e.good w).un a
    apply Normal.pre e
    simpa only [prune,marks_concl,embed_concl] using normal_rebuild (e.good w) m
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j,k,e,a,b⟩ := push_mix (p:=embed p) (q:=embed q) l w
    apply Normal.pre e
    have v := e.good w
    exact normal_mix v
      (ip h.mix.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective) S j v.mix.1
        (fun z m => (a z m).trans (c z (mix_ne_none_left m))))
      (iq h.mix.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective) S k v.mix.2
        (fun z m => (b z m).trans (c z (mix_ne_none_right m))))
  | and x p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    obtain ⟨j,k,e,a,b⟩ := push_and (p:=embed p) (q:=embed q) (x:=x) l w
    obtain ⟨d,g⟩ := covers_and (p:=embed p) (q:=embed q) (x:=x) (unmarked_good w) c a b
    have v := e.good w
    have lp := ip h.and.1 (f ∘ Sum.inl) (hf.comp Sum.inl_injective)
    have rq := iq h.and.2 (f ∘ Sum.inr) (hf.comp Sum.inr_injective)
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

/-- Reinsert occurrences in the same order as G5b's restore, also above ∗. -/
def put (Γ : ASeq) (x : Addr) (p : MPT) : MPT := .wk x ((Γ x).getD (.lit 0 false)) p

def stack (Γ : ASeq) : List Addr → MPT → MPT
  | [], p => p
  | x::l,p => stack Γ l (put Γ x p)

lemma stack_pads (Γ : ASeq) (l : List Addr) (d : Pads p t) : Pads p (stack Γ l t) := by
  induction l generalizing t with
  | nil => exact d
  | cons x l ih => exact ih (.wk d)

lemma stack_embed (Γ : ASeq) (l : List Addr) (u : WPT) :
    stack Γ l (embed u) = embed (restore Γ l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih => exact ih (Weak.put Γ x u)

lemma stack_spec (l : List Addr) (d : l.Nodup) (hw : t.WF)
    (s : ∀ z, t.concl z = none ∨ t.concl z = Γ z)
    (e : ∀ z, z ∈ l ↔ Γ z ≠ none ∧ t.concl z = none) :
    (stack Γ l t).WF ∧ (stack Γ l t).concl = Γ := by
  induction l generalizing t with
  | nil =>
    refine ⟨hw,?_⟩
    funext z
    rcases s z with a | a
    · have n : Γ z = none := by by_contra b; exact List.not_mem_nil ((e z).mpr ⟨b,a⟩)
      exact a.trans n.symm
    exact a
  | cons x l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    obtain ⟨a,b⟩ := (e x).mp (by simp)
    obtain ⟨A,c⟩ := Option.ne_none_iff_exists'.mp a
    apply ih (t:=put Γ x t) d ⟨hw,b⟩
    · intro z
      by_cases m : z = x
      · simp [put,MPT.concl,addRoot,m,c]
      simpa [put,MPT.concl,addRoot,m] using s z
    intro z
    by_cases m : z = x
    · simp [put,MPT.concl,addRoot,m,n]
    simpa [put,MPT.concl,addRoot,m] using e z

def baseOf : Option PT → MPT
  | none => .star
  | some u => embed (strong u)

lemma node_eq (a : Part ι) : node a = baseOf a.proof := by cases a <;> rfl

/-- Lemma R with arbitrary input order, repeated marks allowed and arbitrary
output order. The second list enumerates exactly Γ⁻. -/
theorem lemmaR_order {u : WPT} (h : WGood u) (S : Set Addr) (l k : List Addr)
    (hl : ∀ z, z ∈ l ↔ z ∈ S ∧ u.concl z ≠ none)
    (d : k.Nodup) (e : ∀ z, z ∈ k ↔ u.concl z ≠ none ∧ (baseOf (excise u S)).concl z = none) :
    LocalEq (marks l (embed u)) (stack u.concl k (baseOf (excise u S))) := by
  have w : MGood (marks l (embed u)) := by
    have a := (embed_good u).mpr h
    exact ⟨(marks_wf l _).mpr ⟨a.1,fun z m => by rw [embed_concl]; exact ((hl z).mp m).2⟩,
      by rw [marks_concl]; exact a.2⟩
  have c : Covers (embed u) l S := by
    intro z m; rw [embed_concl] at m; simp [hl z,m]
  have r := local_prune u h id Function.injective_id S l w c
  have a : node (prune u id S) = baseOf (excise u S) := node_eq _
  rw [← a] at e ⊢
  have v := prune_result h Function.injective_id S
  obtain ⟨p,b,g⟩ := r
  obtain ⟨hw,hc⟩ := stack_spec k d (g.good (b.good w)).1 (by simpa using v.subseq h) e
  exact Normal.finish ⟨_,b,g⟩ w (stack_pads _ _ .base) ⟨hw,by rw [hc]; exact h.2⟩
    (by rw [hc,marks_concl,embed_concl])

def missing (u : WPT) (S : Set Addr) : List Addr :=
  ((candidates u).filter fun z => u.concl z ≠ none ∧ (baseOf (excise u S)).concl z = none).toList

theorem lemmaR {u : WPT} (h : WGood u) (S : Set Addr) :
    LocalEq (marks (select u S) (embed u))
      (stack u.concl (missing u S) (baseOf (excise u S))) := by
  refine lemmaR_order h S _ _ (mem_select u S) (Finset.nodup_toList _) ?_
  intro z
  simp only [missing,Finset.mem_toList,Finset.mem_filter]
  exact ⟨And.right,fun m => ⟨covered m.1,m⟩⟩

theorem lemmaR_some {u : WPT} {v : PT} (h : WGood u) (e : excise u S = some v) :
    LocalEq (marks (select u S) (embed u)) (embed (restore u.concl (missing u S) (strong v))) := by
  have r := lemmaR h S
  rw [e,baseOf,stack_embed] at r
  exact r

theorem lemmaR_none {u : WPT} (h : WGood u) (e : excise u S = none) :
    LocalEq (marks (select u S) (embed u)) (stack u.concl (missing u S) .star) := by
  have r := lemmaR h S
  rw [e] at r
  exact r

/-- Theorem L. No permutations or global collection steps are used. -/
theorem theoremL {u : WPT} (h : WGood u) : LocalEq (embed u) (embed (gc u)) := by
  have d : (dead u).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have e : excise u ∅ = some (core u) := ε_core u
  have s := lemmaR_order h ∅ [] (dead u) (by simp) d (by simp [e,baseOf,dead,mem_dead])
  rw [e,baseOf,stack_embed] at s
  exact s
