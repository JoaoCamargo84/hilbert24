import ProofsWithoutSyntax.LKStarG12FieldRules
import ProofsWithoutSyntax.LKStarG12Shape

/-! # c3: a weakening cannot pass a contraction of two links

A state follows at most two links. `T.j` says that a contraction has joined them, and the
forgotten set `none` contains the unused roots that were introduced after this contraction. It
stays empty while a positive atom or an earlier unused conjunction is present, because then such a
root can be moved above the contraction. Mix and conjunctions forget it. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Field.Barrier

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch In Closed i₀ i₁)
open PWS.LKStar.Syn.Need.Act (l d)
open PWS.LKStar.G12.Erase (Real)
open PWS.LKStar.G12.Need (Invariant c3_of sound val)
open Fd

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r : URule} {Γ : ASeq} {n : ℕ}

/-- Whether the two links are joined, and which of them are followed. -/
@[ext] structure Tk where
  j : Prop
  U : Set Bool

/-- The sets `some c` hold the roots that the link `c` reaches. -/
abbrev State := Fs (Option Bool) Tk

def used (b : Option Bool → Prop) : Prop := ∃ c : Bool, b (some c)

def none' : State := ⟨fun _ => ∅,⟨False,∅⟩⟩
def one (c : Bool) (x y : Addr) : State := ⟨fun k => if k = some c then {x,y} else ∅,⟨False,{c}⟩⟩

/-- The links are joined, and unused roots can only have been introduced afterwards. -/
def Low (Γ : ASeq) (u : State) : Prop :=
  u.T.j ∧ (∀ z, Γ z ≠ some (l 1)) ∧
    ∀ z, Γ z = some (.conj (l 1) (l 1)) → used (u.b z) ∨ z ∈ u.S none

/-- Weakening at `x`. -/
def W (Γ : ASeq) (x : Addr) (A : Formula) (u : State) : State :=
  ⟨fun k => match k with
    | some c => u.S (some c)
    | none => {z | (Low Γ u ∧ A ≠ l 1) ∧ (z ∈ u.S none ∨ z = x)},u.T⟩

def model : Fd (Option Bool) Tk where
  tr k := k = none
  op _ k a b := match k with
    | some _ => a ∨ b
    | none => a ∧ b
  ext _ a b T := ⟨T.j ∨ ∃ c c', c ≠ c' ∧ a (some c) ∧ b (some c'),T.U⟩
  conOk a b := used a ↔ used b
  con _ a b := used a ∨ used b
  add T T' := ⟨T.j ∨ T'.j,T.U ∪ T'.U⟩
  apart T T' := Disjoint T.U T'.U
  leaf x y _ s := s = none' ∨ ∃ c, s = one c x y
  weak Γ x A u s := s = W Γ x A u
  marks b := ¬ used b

lemma same_used {a b : Option Bool → Prop} (h : model.Same a b) : used a ↔ used b :=
  exists_congr fun c => h (some c) (by simp [model])

lemma low_move {σ : Addr ≃ Addr} {u : State} :
    Low (fun z => Γ (σ.symm z)) (u.move σ) ↔ Low Γ u := by
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact ⟨fun h z => by simpa using h (σ z),fun h z => h _⟩
  · constructor
    · intro h z e
      have := h (σ z) (by simpa using e)
      rwa [move_b,show σ z ∈ (u.move σ).S none ↔ z ∈ u.S none by simp [Fs.move]] at this
    · intro h z e; exact h _ e

theorem laws : model.Laws where
  op_comm k a b := by cases k <;> simp only [model] <;> tauto
  op_assoc k a b c := by cases k <;> simp only [model] <;> tauto
  op_none r k h := by rw [show k = none from h]; simp [model]
  ext_comm a b T := by
    refine Tk.ext (propext (or_congr_right ?_)) rfl
    constructor <;> · rintro ⟨c,c',n,h,h'⟩; exact ⟨c',c,n.symm,h',h⟩
  ext_assoc a b c T := by
    refine Tk.ext (propext ?_) rfl
    simp only [model]
    constructor
    · rintro ((h | ⟨i,j,n,h,h'⟩) | ⟨i,j,n,h | h,h'⟩)
      · exact .inl (.inl h)
      · exact .inr ⟨i,j,n,h,.inl h'⟩
      · exact .inr ⟨i,j,n,h,.inr h'⟩
      · exact .inl (.inr ⟨i,j,n,h,h'⟩)
    · rintro ((h | ⟨i,j,n,h,h'⟩) | ⟨i,j,n,h,h' | h'⟩)
      · exact .inl (.inl h)
      · exact .inr ⟨i,j,n,.inr h,h'⟩
      · exact .inl (.inr ⟨i,j,n,h,h'⟩)
      · exact .inr ⟨i,j,n,.inl h,h'⟩
  ext_swap r r' a b c d T := Tk.ext (propext or_right_comm) rfl
  ext_add r a b T T' := Tk.ext (propext or_right_comm) rfl
  ext_same r a a' b b' T h h' := by
    refine Tk.ext (propext (or_congr_right ?_)) rfl
    refine exists_congr fun c => exists_congr fun c' => and_congr_right fun _ => ?_
    exact and_congr (h (some c) (by simp [model])) (h' (some c') (by simp [model]))
  ok_same h h' := by simp only [model,same_used h,same_used h']
  con_same k _ _ _ _ _ h h' := by simp only [model,same_used h,same_used h']
  add_comm a b := Tk.ext (propext or_comm) (Set.union_comm _ _)
  add_assoc a b c := Tk.ext (propext or_assoc) (Set.union_assoc _ _ _)
  apart_symm h := Disjoint.symm h
  apart_ext _ _ _ _ _ := Iff.rfl
  apart_add _ _ _ := Set.disjoint_union_left
  leaf_roots := by
    rintro x y n s k z (rfl | ⟨c,rfl⟩) m
    · exact m.elim
    · simp only [one] at m; split_ifs at m
      · simpa using m
      · exact m.elim
  weak_roots := by
    rintro Γ x A u s k z rfl m
    cases k with
    | some c => exact .inr m
    | none => exact m.2.symm
  leaf_move := by
    rintro σ x y n s (rfl | ⟨c,rfl⟩)
    · exact .inl rfl
    · refine .inr ⟨c,Fs.ext (funext fun k => ?_) rfl⟩
      ext z; simp only [one,Fs.move]
      split_ifs <;> simp [Equiv.symm_apply_eq]
  weak_move := by
    rintro σ Γ x A u s rfl
    refine Fs.ext (funext fun k => ?_) rfl
    cases k with
    | some c => rfl
    | none =>
      ext z
      simp only [W,Fs.move,Set.mem_setOf_eq,Equiv.symm_apply_eq]
      exact and_congr_left fun _ => and_congr_left fun _ => low_move.symm

lemma same {a b : Option Bool → Prop} (h : model.Same a b) : model.marks a ↔ model.marks b :=
  not_congr (same_used h)

/-! ## The class of formulas -/

/-- The literals `1`, its negation and `5`, and the conjunction of `1` with itself. -/
def Cls (A : Formula) : Prop := A = l 1 ∨ A = d 1 ∨ A = l 5 ∨ A = .conj (l 1) (l 1)

lemma cls_disj : ¬ Cls (.disj A B) := by simp [Cls,l,d]
lemma cls_conj : Cls (.conj A B) ↔ A = l 1 ∧ B = l 1 := by simp [Cls,l,d]
lemma closed_cls : Closed Cls :=
  ⟨fun h => by have h := cls_conj.mp h; exact ⟨.inl h.1,.inl h.2⟩,fun h => (cls_disj h).elim⟩

lemma no_or (h : MGood (.un r x p)) (i : In Cls (MPT.un r x p).concl) (n : r ≠ .ctr) : False := by
  obtain ⟨C,e⟩ := Option.ne_none_iff_exists'.mp h.un_seq
  have k := i x C e
  simp only [MPT.concl,unOp_self] at e
  cases r with
  | or₀ | or₁ =>
    simp only [URule.seq,Option.map_eq_some_iff] at e
    obtain ⟨a,-,rfl⟩ := e; exact cls_disj k
  | or₂ =>
    simp only [URule.seq] at e
    split at e
    · cases e; exact cls_disj k
    · cases e
  | ctr => exact n rfl

/-! ## Followed links -/

lemma colour {u : State} (e : model.eval p u) {c : Bool} (m : z ∈ u.S (some c)) : c ∈ u.T.U := by
  induction p generalizing u z c with
  | star => exact e.elim
  | ax x y n =>
    rcases e with rfl | ⟨c',rfl⟩
    · exact m.elim
    · simp only [one] at m; split_ifs at m with h
      · cases h; rfl
      · exact m.elim
  | mark x p i => exact i e.1 m
  | wk x A p i => obtain ⟨u,e,rfl⟩ := e; exact i (u := u) (z := z) e m
  | un r x p i =>
    obtain ⟨u,e,rfl⟩ := e
    show c ∈ u.T.U
    by_cases f : z = x
    · subst f; exact (mem_un_self.mp m).elim (i e) (i e)
    · exact i e ((mem_un f).mp m).1
  | mix p q i j =>
    obtain ⟨u,v,e,f,-,rfl⟩ := e
    exact (mem_mix.mp m).2.imp (i e) (j f)
  | and x p q i j =>
    obtain ⟨u,v,e,f,a,b,rfl⟩ := e
    by_cases g : z = x
    · subst g
      obtain ⟨-,m⟩ := mem_and_self.mp m
      have m : used (u.b (0::z)) ∧ used (v.b (1::z)) := m.elim (fun m => ⟨m,b.mp m⟩) fun m => ⟨b.mpr m,m⟩
      obtain ⟨⟨c₀,m₀⟩,⟨c₁,m₁⟩⟩ := m
      have h₀ : c₀ ∈ u.T.U := i (c := c₀) e m₀
      have h₁ : c₁ ∈ v.T.U := j (c := c₁) f m₁
      have ne : c₀ ≠ c₁ := by rintro rfl; exact Set.disjoint_left.mp a h₀ h₁
      by_cases k : c = c₀
      · exact .inl (k ▸ h₀)
      · refine .inr ?_
        have : c = c₁ := by cases c <;> cases c₀ <;> cases c₁ <;> simp_all
        exact this ▸ h₁
    · exact ((mem_and g).mp m).2.1.imp (i e) (j f)

/-- Joined links are both followed. -/
lemma full {u : State} (e : model.eval p u) (h : u.T.j) (c : Bool) : c ∈ u.T.U := by
  induction p generalizing u with
  | star => exact e.elim
  | ax x y n => rcases e with rfl | ⟨c',rfl⟩ <;> exact h.elim
  | mark x p i => exact i e.1 h
  | wk x A p i => obtain ⟨u,e,rfl⟩ := e; exact i (u := u) e h
  | un r x p i =>
    obtain ⟨u,e,rfl⟩ := e
    show c ∈ u.T.U
    rcases h with h | ⟨a,b,n,ha,hb⟩
    · exact i e h
    · have ha := colour e ha
      have hb := colour e hb
      by_cases k : c = a
      · exact k ▸ ha
      · have : c = b := by cases a <;> cases b <;> cases c <;> simp_all
        exact this ▸ hb
  | mix p q i j | and x p q i j =>
    first
    | (obtain ⟨u,v,e,f,-,rfl⟩ := e; exact h.elim (fun h => .inl (i e h)) fun h => .inr (j f h))
    | (obtain ⟨u,v,e,f,-,-,rfl⟩ := e; exact h.elim (fun h => .inl (i e h)) fun h => .inr (j f h))

/-- A proof without followed links beside one that has joined both. -/
lemma idle {u v : State} (e : model.eval p u) (f : model.eval q v) (a : Disjoint u.T.U v.T.U)
    (h : u.T.j) (z : Addr) : ¬ used (v.b z) := by
  rintro ⟨c,m⟩
  exact Set.disjoint_left.mp a (full e h c) (colour f m)

/-- Such a proof has a positive root. -/
lemma true_root (h : MGood p) (f : p.StarFree) (i : In Cls p.concl) :
    ∃ z, p.concl z = some (l 1) ∨ p.concl z = some (.conj (l 1) (l 1)) := by
  obtain ⟨z,A,e,k⟩ := sound h.1 f fun n => n = 1
  refine ⟨z,?_⟩
  rcases i z A e with rfl | rfl | rfl | rfl
  · exact .inl e
  · exact absurd rfl k
  · exact absurd k (by simp [val,l])
  · exact .inr e

/-- Mix is never low. -/
lemma mix_not_low (h : MGood (.mix p q)) (g : (MPT.mix p q).StarFree)
    (i : In Cls (MPT.mix p q).concl) {u v : State} (e : model.eval p u) (f : model.eval q v)
    (a : Disjoint u.T.U v.T.U) : ¬ Low (MPT.mix p q).concl (model.mix u v) := by
  rintro ⟨j,n,k⟩
  have dn (z) : z ∉ (model.mix u v).S none := fun m => (mem_mix.mp m).1 rfl
  have side {t t' : MPT} {w w' : State} (ht : MGood t) (gt : t.StarFree) (it : In Cls t.concl)
      (c : ∀ z A, t.concl z = some A → (MPT.mix p q).concl z = some A ∧ t'.concl z = none)
      (no : ∀ z, ¬ used (w.b z)) (e' : model.eval t' w') (g' : t'.WF)
      (m : ∀ z, used ((model.mix u v).b z) → used (w.b z) ∨ used (w'.b z)) : False := by
    obtain ⟨z,e | e⟩ := true_root ht gt it
    · exact n z (c z _ e).1
    · rcases k z (c z _ e).1 with k | k
      · rcases m z k with m | ⟨c',m⟩
        · exact no z m
        · exact absent laws g' (c z _ e).2 e' _ m
      · exact dn z k
  have un (z) (m : used ((model.mix u v).b z)) : used (u.b z) ∨ used (v.b z) := by
    obtain ⟨c,m⟩ := m
    exact (mem_mix.mp m).2.imp (fun m => ⟨c,m⟩) fun m => ⟨c,m⟩
  rcases j with j | j
  · refine side h.mix.2 g.2 (PWS.LKStar.G12.Need.In.mixR h i) (fun z A k => ?_) (idle e f a j) e h.mix.1.1
      fun z m => (un z m).symm
    have := (h.1.2.2 z).resolve_right (by simp [k])
    exact ⟨by simp [MPT.concl,mixOp,this,k],this⟩
  · refine side h.mix.1 g.1 (PWS.LKStar.G12.Need.In.mixL i) (fun z A k => ?_) (idle f e a.symm j) f
      h.mix.2.1 un
    exact ⟨by simp [MPT.concl,mixOp,k],(h.1.2.2 z).resolve_left (by simp [k])⟩

/-- A conjunction is never low. -/
lemma and_not_low (h : MGood (.and x p q)) (i : In Cls (MPT.and x p q).concl) {u v : State}
    (e : model.eval p u) (f : model.eval q v) (a : Disjoint u.T.U v.T.U)
    (b : model.conOk (u.b (0::x)) (v.b (1::x))) : ¬ Low (MPT.and x p q).concl (model.and x u v) := by
  rintro ⟨j,-,k⟩
  obtain ⟨A,hA⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
  obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
  have c : (MPT.and x p q).concl x = some (.conj A B) := by simp [MPT.concl,andSeq,andV,hA,hB]
  have g := cls_conj.mp (i x _ c)
  rw [g.1,g.2] at c
  have no : ¬ used (u.b (0::x)) ∧ ¬ used (v.b (1::x)) := by
    rcases j with j | j
    · have := idle e f a j (1::x); exact ⟨fun m => this (b.mp m),this⟩
    · have := idle f e a.symm j (0::x); exact ⟨this,fun m => this (b.mpr m)⟩
  rcases k x c with ⟨c,k⟩ | k
  · exact (mem_and_self.mp k).2.elim no.1 no.2
  · exact (mem_and_self.mp k).1 rfl

end PWS.LKStar.G12.Field.Barrier
