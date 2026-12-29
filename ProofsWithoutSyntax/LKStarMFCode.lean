import ProofsWithoutSyntax.LKStarMFK

/-! # Assigning auxiliary occurrences to the Mix nodes

A code records the addresses in preorder. Its correctness below requires
pairwise independent addresses, all apart from the original conclusion.
The list can be permuted as the proof tree rotates.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

variable {l k j : List Addr}

def pad (A B : Formula) : List Addr → MPT → MPT
  | [], p => p
  | x::l, p => .wk x (.conj A B) (pad A B l p)

lemma pad_append : pad A B (l ++ k) p = pad A B l (pad A B k p) := by
  induction l <;> simp [pad, *]

lemma Walk.pad (e : Walk p q) (A B : Formula) (l : List Addr) :
    Walk (Marked.pad A B l p) (Marked.pad A B l q) := by
  induction l with
  | nil => exact e
  | cons _ _ ih => exact ih.wk

lemma perm_pad (a : l.Perm k) : Route (pad A B l p) (pad A B k p) := by
  induction a with
  | nil => exact fun _ => Walk.refl _
  | cons _ _ ih => exact ih.wk
  | swap => exact Route.rule .ww
  | trans _ _ i j => exact i.trans j

lemma pad_good (h : MGood (pad A B l p)) : MGood p := by
  induction l with
  | nil => exact h
  | cons _ _ i => exact i h.wk

lemma pad_live (h : p.concl x ≠ none) : (pad A B l p).concl x ≠ none := by
  induction l with
  | nil => exact h
  | cons z l i =>
    by_cases e : x = z <;> simp [pad,MPT.concl,addRoot,e,i]

lemma pad_mem (a : x ∈ l) : (pad A B l p).concl x ≠ none := by
  induction l with
  | nil => cases a
  | cons z l i =>
    by_cases e : x = z
    · simp [pad,MPT.concl,addRoot,e]
    simp [pad,MPT.concl,addRoot,e,i ((List.mem_cons.mp a).resolve_left e)]

lemma pad_not (a : x ∉ l) : (pad A B l p).concl x = p.concl x := by
  induction l with
  | nil => rfl
  | cons y l i =>
    simp only [List.mem_cons,not_or] at a
    simp [pad,MPT.concl,addRoot,a.1,i a.2]

structure Safe (Γ : ASeq) (l : List Addr) : Prop where
  pairs : l.Pairwise Indep
  apart : ∀ x ∈ l, Apart x Γ

namespace Safe

lemma nil : Safe Γ [] := ⟨.nil, by simp⟩

lemma perm (h : Safe Γ l) (d : l.Perm k) : Safe Γ k :=
  ⟨(d.pairwise_iff Indep.symm).mp h.pairs,
    fun x a => h.apart x (d.mem_iff.mpr a)⟩

lemma left (s : Safe Γ (l ++ k)) : Safe Γ l :=
  ⟨(List.pairwise_append.mp s.pairs).1,fun x a => s.apart x (List.mem_append_left k a)⟩

lemma right (s : Safe Γ (l ++ k)) : Safe Γ k :=
  ⟨(List.pairwise_append.mp s.pairs).2.1,fun x a => s.apart x (List.mem_append_right l a)⟩

lemma tail (s : Safe Γ (x::l)) : Safe Γ l :=
  ⟨(List.pairwise_cons.mp s.pairs).2,fun y a => s.apart y (List.mem_cons_of_mem x a)⟩

lemma head (s : Safe Γ (x::l)) : Apart x Γ := s.apart x (by simp)

lemma sep (s : Safe Γ (x::l)) : ∀ y ∈ l, Indep x y :=
  (List.pairwise_cons.mp s.pairs).1

lemma under {Δ : ASeq} (s : Safe Γ l) (m : ∀ x, Apart x Γ → Apart x Δ) : Safe Δ l :=
  ⟨s.pairs, fun x a => m x (s.apart x a)⟩

lemma un (s : Safe (MPT.un r y p).concl l) (h : MGood (.un r y p)) :
    Safe p.concl l := s.under (fun _ a => a.un h)
lemma wk (s : Safe (MPT.wk y D p).concl l) :
    Safe p.concl l := s.under (fun _ a => a.parent)
lemma andL (s : Safe (MPT.and y p q).concl l) (h : MGood (.and y p q)) :
    Safe p.concl l := s.under (fun _ a => (a.and h).1)
lemma andR (s : Safe (MPT.and y p q).concl l) (h : MGood (.and y p q)) :
    Safe q.concl l := s.under (fun _ a => (a.and h).2)
lemma mixL (s : Safe (MPT.mix p q).concl l) : Safe p.concl l :=
  s.under (fun _ a z m => a z (mix_ne_none_left m))
lemma mixR (s : Safe (MPT.mix p q).concl l) : Safe q.concl l :=
  s.under (fun _ a z m => a z (mix_ne_none_right m))

lemma good (s : Safe p.concl l) (h : MGood p) (A B : Formula) : MGood (pad A B l p) := by
  induction l with
  | nil => exact h
  | cons x l i =>
    apply (i s.tail).add
    intro y a
    by_cases m : y ∈ l
    · exact s.sep y m
    rw [pad_not m] at a
    exact s.head y a

end Safe

lemma safe_pad (h : MGood (pad A B l p)) : Safe p.concl l := by
  induction l with
  | nil => exact .nil
  | cons x l i =>
    have s := i h.wk
    exact ⟨List.pairwise_cons.mpr ⟨fun y a => h.apart y (pad_mem a),s.pairs⟩, by
      intro y m
      rcases List.mem_cons.mp m with rfl | a
      · exact fun z b => h.apart z (pad_live b)
      exact s.apart y a⟩

inductive Code (A B : Formula) : MPT → List Addr → MPT → Prop where
  | ax {x y : Addr} {n : ℕ} : Code A B (.ax x y n) [] (.ax x y n)
  | star : Code A B .star [] .star
  | un {r : URule} {x : Addr} {p u : MPT} {l : List Addr} :
      Code A B p l u → Code A B (.un r x p) l (.un r x u)
  | mark {x : Addr} {p u : MPT} {l : List Addr} :
      Code A B p l u → Code A B (.mark x p) l (.mark x u)
  | wk {x : Addr} {D : Formula} {p u : MPT} {l : List Addr} :
      Code A B p l u → Code A B (.wk x D p) l (.wk x D u)
  | and {x : Addr} {p q u v : MPT} {l k : List Addr} :
      Code A B p l u → Code A B q k v → Code A B (.and x p q) (l++k) (.and x u v)
  | mix {x : Addr} {p q u v : MPT} {l k : List Addr} :
      Code A B p l u → Code A B q k v → Code A B (.mix p q) (x::(l++k)) (K x A B u v)

lemma Code.length (a : Code A B p l u) : l.length = mMixes p := by
  induction a <;> simp [mMixes, *]

lemma Code.empty (a : Code A B p l u) (m : mMixes p = 0) : l = [] ∧ u = p := by
  induction a <;> simp [mMixes] at m <;> simp_all

lemma Code.base (A B : Formula) (m : mMixes p = 0) : Code A B p [] p := by
  induction p with
  | star => exact .star
  | ax => exact .ax
  | wk _ _ _ i => exact .wk (i m)
  | mark _ _ i => exact .mark (i m)
  | un _ _ _ i => exact .un (i m)
  | and _ _ _ i j =>
    simp only [mMixes,Nat.add_eq_zero_iff] at m
    exact .and (i m.1) (j m.2)
  | mix => simp [mMixes] at m

lemma Code.noMix (a : Code A B p l u) : mMixes u = 0 := by
  induction a <;> simp [K,mMixes, *]

lemma Code.marks (a : Code A B p l u) (j : List Addr) :
    Code A B (Marked.marks j p) l (Marked.marks j u) := by
  induction j with
  | nil => exact a
  | cons _ _ i => exact .mark i

lemma Code.of_marks (a : Code A B (Marked.marks j p) l u) :
    ∃ v, Code A B p l v ∧ u = Marked.marks j v := by
  induction j generalizing u with
  | nil => exact ⟨_,a,rfl⟩
  | cons _ _ i =>
    cases a with
    | mark a =>
      obtain ⟨v,c,rfl⟩ := i a
      exact ⟨_,c,rfl⟩

/-- Insert all assignments into a proof. The unrestricted interpretation
is used here to establish structural facts about the resulting tree. -/
lemma enter_pads (C : Context) (h : MGood (pad A B l (C.plug p)))
    (e : ∀ {x : Addr} {t : MPT}, MGood (.wk x (.conj A B) (C.plug t)) →
      MarkedEq (.wk x (.conj A B) (C.plug t)) (C.plug (.wk x (.conj A B) t))) :
    MarkedEq (pad A B l (C.plug p)) (C.plug (pad A B l p)) := by
  induction l with
  | nil => exact Steps.refl _
  | cons x l i =>
    have a := (i h.wk).wk (x:=x) (A:=.conj A B)
    exact a.trans (e (a.good h))

lemma Route.intoMark (n : y ≠ x) :
    Route (.wk y A (.mark x p)) (.mark x (.wk y A p)) := by
  intro h
  have a : MGood (.mark x (.wk y A p)) :=
    ⟨⟨⟨h.wk.1.1,h.1.2⟩,by simp [MPT.concl,addRoot,n.symm,h.wk.1.2]⟩, h.2⟩
  exact (Walk.rule (.m2wk n.symm) a).symm

lemma enter_mixL (h : MGood (.wk x A (.mix p q))) :
    MarkedEq (.wk x A (.mix p q)) (.mix (.wk x A p) q) := by
  have k := h.1.2
  simp only [MPT.concl,mixOp,Option.or_eq_none_iff] at k
  apply Steps.symm
  apply Steps.one
  apply Step.localRule .wmixL
  refine h.build ⟨⟨h.wk.1.1,k.1⟩,h.wk.1.2.1,?_⟩ ?_
  · intro z
    by_cases m : z = x
    · exact .inr (m ▸ k.2)
    simpa [MPT.concl,addRoot,m] using h.wk.1.2.2 z
  funext z
  by_cases m : z = x <;> simp [MPT.concl,addRoot,mixOp,m]

lemma enter_mixR (h : MGood (.wk x A (.mix p q))) :
    MarkedEq (.wk x A (.mix p q)) (.mix p (.wk x A q)) := by
  have a := (Steps.one (Step.perm (.mixComm h.wk))).wk (x:=x) (A:=A)
  have b := a.trans (enter_mixL (a.good h))
  exact b.trans (Steps.one (.perm (.mixComm (b.good h))))

lemma Steps.pad {b : Bool} (e : Steps b p q) (A B : Formula) (l : List Addr) :
    Steps b (Marked.pad A B l p) (Marked.pad A B l q) := by
  induction l with
  | nil => exact e
  | cons _ _ i => exact i.wk

theorem Code.interpret (a : Code A B p l u) (h : MGood (pad A B l p)) :
    MarkedEq (pad A B l p) u := by
  induction a with
  | ax | star => exact Steps.refl _
  | un m i =>
    have e := enter_pads (.un _ _ .hole) h
      (fun b => (Route.intoUn (b.apart _ b.wk.un_seq) b).sound)
    exact e.trans (i (e.good h).un).un
  | wk m i =>
    have e := enter_pads (.wk _ _ .hole) h (fun b => (Walk.rule .ww b).sound)
    exact e.trans (i (e.good h).wk).wk
  | mark m i =>
    have e := enter_pads (.mark _ .hole) h
      (fun b => (Route.intoMark (b.apart _ b.wk.1.2).ne b).sound)
    exact e.trans (i (e.good h).mark).mark
  | @and x p q u v l k _ _ i j =>
    rw [pad_append] at h ⊢
    have a := (enter_pads (.andR x p .hole) (pad_good (l:=l) h)
      (fun b => (Route.intoR (b.apart _ b.wk.and_self) b).sound)).pad A B l
    have b := a.trans (enter_pads (.andL x .hole _) (a.good h)
      (fun w => (Route.intoL (w.apart _ w.wk.and_self) w).sound))
    exact b.trans ((i (b.good h).and.1).andL.trans (j (b.good h).and.2).andR)
  | @mix x p q u v l k _ _ i j =>
    simp only [pad,pad_append] at h ⊢
    have a := (enter_pads (.mixR p .hole) (pad_good (l:=l) h.wk)
      (fun b => enter_mixR b)).pad A B l
    have b := a.trans (enter_pads (.mixL .hole _) (a.good h.wk) (fun w => enter_mixL w))
    have c := (b.trans ((i (b.good h.wk).mix.1).mixL.trans (j (b.good h.wk).mix.2).mixR)).wk
      (x:=x) (A:=.conj A B)
    exact c.trans (Steps.one (.localRule .o4 (goodK (c.good h)))).symm

lemma Code.good (a : Code A B p l u) (h : MGood p) (s : Safe p.concl l) : MGood u :=
  (a.interpret (s.good h A B)).good (s.good h A B)

lemma Code.live (a : Code A B p l u) (h : MGood p) (s : Safe p.concl l)
    (m : p.concl x ≠ none) : u.concl x ≠ none := by
  rw [← (a.interpret (s.good h A B)).structural.2]
  exact pad_live m

end PWS.LKStar.Weak.Marked
