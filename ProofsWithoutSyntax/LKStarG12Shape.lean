import ProofsWithoutSyntax.LKStarG12Count

/-! # c3: a weakening stays below a conjunction

Without `wandL` and `wandR` the weakened literal `5` cannot enter a premise of the conjunction of
the atoms `1` and `2`. The function `shape` records which literals a proof has, and whether it is
such a conjunction below which there are only contractions, weakenings and marks. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Need

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch In Closed drop_equiv comm_spec assoc_spec)
open PWS.LKStar.Syn.Need.Act (l d)
open PWS.LKStar.G12.Erase (Real)

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r : URule} {n : ℕ} {σ : Addr → Addr}
  {G H : Formula → Prop} {Γ : ASeq}

/-! ## Soundness -/

def val (v : ℕ → Prop) : Formula → Prop
  | .lit n false => v n
  | .lit n true => ¬ v n
  | .conj A B => val v A ∧ val v B
  | .disj A B => val v A ∨ val v B

/-- A proof without `∗` has a true root under every valuation. -/
theorem sound (h : p.WF) (f : p.StarFree) (v : ℕ → Prop) :
    ∃ z A, p.concl z = some A ∧ val v A := by
  induction p with
  | star => exact f.elim
  | ax a b n =>
    by_cases k : v n
    · exact ⟨a,.lit n false,by simp [MPT.concl,axOp],k⟩
    · exact ⟨b,.lit n true,by simp [MPT.concl,axOp,Ne.symm h],k⟩
  | mark x p i => exact i h.1 f
  | wk x A p i =>
    obtain ⟨z,B,e,k⟩ := i h.1 f
    have : z ≠ x := by rintro rfl; rw [h.2] at e; cases e
    exact ⟨z,B,by simp [MPT.concl,addRoot,this,e],k⟩
  | mix p q i j =>
    obtain ⟨z,B,e,k⟩ := i h.1 f.1
    exact ⟨z,B,by simp [MPT.concl,mixOp,e],k⟩
  | un r x p i =>
    obtain ⟨z,B,e,k⟩ := i h.1 f
    have n : z ≠ x := by rintro rfl; rw [h.2.2] at e; cases e
    by_cases m : z ∈ Inputs r x
    · obtain ⟨C,hC⟩ := Option.ne_none_iff_exists'.mp h.2.1
      refine ⟨x,C,by simpa only [MPT.concl,unOp_self] using hC,?_⟩
      cases r with
      | or₀ D =>
        obtain rfl := List.mem_singleton.mp m
        simp only [URule.seq,e,Option.map_some,Option.some.injEq] at hC
        subst hC; exact .inl k
      | or₁ D =>
        obtain rfl := List.mem_singleton.mp m
        simp only [URule.seq,e,Option.map_some,Option.some.injEq] at hC
        subst hC; exact .inr k
      | or₂ =>
        simp only [URule.seq] at hC
        split at hC
        · rename_i A' B' a b
          cases hC
          simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
            or_false] at m
          rcases m with rfl | rfl
          · rw [a] at e; cases e; exact .inl k
          · rw [b] at e; cases e; exact .inr k
        · cases hC
      | ctr =>
        simp only [URule.seq] at hC
        split at hC
        · rename_i A' B' a b
          split_ifs at hC with g
          cases hC
          simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
            or_false] at m
          rcases m with rfl | rfl
          · rw [a] at e; cases e; exact k
          · rw [b,g.1] at e; cases e; exact k
        · cases hC
    · exact ⟨z,B,by simp only [MPT.concl]; rwa [unOp_of_ne _ _ n m],k⟩
  | and x p q i j =>
    obtain ⟨z,B,e,k⟩ := i h.1 f.1
    obtain ⟨w,C,e',k'⟩ := j h.2.1 f.2
    have n : z ≠ x := by rintro rfl; rw [h.2.2.2.2.1] at e; cases e
    have n' : w ≠ x := by rintro rfl; rw [h.2.2.2.2.2.1] at e'; cases e'
    have o : z ≠ 1::x := by
      rintro rfl; exact (h.2.2.2.2.2.2 _).elim (by simp [e]) h.2.2.2.1
    have o' : w ≠ 0::x := by
      rintro rfl; exact (h.2.2.2.2.2.2 _).elim h.2.2.1 (by simp [e'])
    by_cases m : z = 0::x
    · by_cases m' : w = 1::x
      · subst m m'
        exact ⟨x,.conj B C,by simp [MPT.concl,andSeq,andV,e,e'],k,k'⟩
      · refine ⟨w,C,?_,k'⟩
        rw [Weak.Marked.and_concl_of_ne n' o' m',e',(h.2.2.2.2.2.2 w).resolve_right (by simp [e'])]
        rfl
    · exact ⟨z,B,by rw [Weak.Marked.and_concl_of_ne n m o,e]; rfl,k⟩

/-! ## Sets of formulas -/

lemma in_readdress {τ : Addr ≃ Addr} (h : Respects τ p) :
    In G (p.readdress τ).concl ↔ In G p.concl := by
  constructor
  · intro k z A e
    exact k (τ z) A (by rw [concl_readdress τ p h,Equiv.symm_apply_apply]; exact e)
  · intro k z A e
    rw [concl_readdress τ p h] at e; exact k _ A e

lemma in_ctr (h : MGood (.un .ctr x p)) : In G (MPT.un .ctr x p).concl ↔ In G p.concl := by
  obtain ⟨C,a,b,k⟩ := Perm.ctr_seq_ne_none h.1.2.1
  have s : (MPT.un .ctr x p).concl x = some C := by
    simp [MPT.concl,URule.seq,a,b,k]
  constructor
  · intro m z A e
    by_cases i : z ∈ Inputs .ctr x
    · have : A = C := by
        simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
          or_false] at i
        rcases i with rfl | rfl
        · rw [a] at e; cases e; rfl
        · rw [b] at e; cases e; rfl
      exact this ▸ m x C s
    have n : z ≠ x := by rintro rfl; rw [h.1.2.2] at e; cases e
    exact m z A (by simp only [MPT.concl]; rwa [unOp_of_ne _ _ n i])
  · intro m z A e
    by_cases n : z = x
    · subst n; rw [s] at e; cases e; exact m _ _ a
    by_cases i : z ∈ Inputs .ctr x
    · obtain ⟨d,-,rfl⟩ := List.mem_map.mp i
      rw [h.child_none h.un_seq d] at e; cases e
    · exact m z A (by simpa only [MPT.concl,unOp_of_ne _ _ n i] using e)

/-! ## Shapes -/

inductive Sh | one | two | out | bad
  deriving DecidableEq

def Pair (n : ℕ) (A : Formula) : Prop := A = l n ∨ A = d n
def Low (A : Formula) : Prop := A = .conj (l 1) (l 2) ∨ A = d 1 ∨ A = d 2 ∨ A = l 5

def Of : Sh → Formula → Prop
  | .one => Pair 1
  | .two => Pair 2
  | .out => Low
  | .bad => fun _ => False

def wkS (A : Formula) (s : Sh) : Sh := if Of s A then s else .bad

def mixS : Sh → Sh → Sh
  | .one,.one => .one
  | .two,.two => .two
  | _,_ => .bad

def shape : MPT → Sh
  | .ax _ _ n => if n = 1 then .one else if n = 2 then .two else .bad
  | .star => .bad
  | .wk _ A p => wkS A (shape p)
  | .mark _ p => shape p
  | .un r _ p => if r = .ctr then shape p else .bad
  | .mix p q => mixS (shape p) (shape q)
  | .and x p q => if shape p = .one ∧ shape q = .two ∧ In Low (MPT.and x p q).concl then .out
      else .bad

lemma shape_in (h : MGood p) (n : shape p ≠ .bad) : In (Of (shape p)) p.concl := by
  induction p with
  | star => exact (n rfl).elim
  | ax a b m =>
    intro z A e
    simp only [shape] at n ⊢
    simp only [MPT.concl,axOp] at e
    split_ifs at * with h₁ h₂ h₃ h₄ <;> first | exact (n rfl).elim | (cases e; done) | skip
    all_goals cases e; subst_vars; simp [Of,Pair,l,d]
  | wk x B p i =>
    simp only [shape,wkS] at n ⊢
    split_ifs at n ⊢ with k
    · intro z A e
      by_cases m : z = x
      · simp only [MPT.concl,addRoot,m,ite_true] at e; cases e; exact k
      · exact i h.wk n z A (by simpa [MPT.concl,addRoot,m] using e)
    · exact (n rfl).elim
  | mark x p i => exact i h.mark n
  | un r x p i =>
    simp only [shape] at n ⊢
    split_ifs at n ⊢ with k
    · subst k; exact (in_ctr h).mpr (i h.un n)
    · exact (n rfl).elim
  | mix p q i j =>
    have a := i h.mix.1
    have b := j h.mix.2
    simp only [shape] at n ⊢
    revert n a b
    cases shape p <;> cases shape q <;> simp only [mixS,ne_eq,not_true_eq_false,false_implies,
      implies_true,reduceCtorEq,not_false_eq_true,true_implies]
    all_goals
      intro a b z A e
      cases f : p.concl z with
      | some B =>
        simp only [MPT.concl,mixOp,f,Option.some_or,Option.some.injEq] at e
        subst e; exact a z _ f
      | none =>
        simp only [MPT.concl,mixOp,f,Option.none_or] at e
        exact b z A e
  | and x p q =>
    simp only [shape] at n ⊢
    split_ifs at n ⊢ with k
    · exact k.2.2
    · exact (n rfl).elim

/-- A proof with one of the two atoms has a positive root. -/
lemma positive (h : MGood p) (f : p.StarFree) :
    (shape p = .one → ∃ z, p.concl z = some (l 1)) ∧
      (shape p = .two → ∃ z, p.concl z = some (l 2)) := by
  obtain ⟨z,A,e,k⟩ := sound h.1 f fun _ => True
  constructor <;>
  · intro s
    have := shape_in h (by simp [s]) z A e
    rw [s] at this
    rcases this with rfl | rfl
    · exact ⟨z,e⟩
    · exact (k trivial).elim

lemma shape_readdress {τ : Addr ≃ Addr} (h : Respects τ p) : shape (p.readdress τ) = shape p := by
  induction p with
  | ax | star => rfl
  | wk x A p i => simp only [MPT.readdress,shape]; rw [i fun y a => h y a]
  | mark x p i => exact i fun y a => h y a
  | un r x p i => simp only [MPT.readdress,shape]; rw [i fun y a => h y (.inr a)]
  | mix p q i j =>
    simp only [MPT.readdress,shape]; rw [i fun y a => h y (.inl a),j fun y a => h y (.inr a)]
  | and x p q i j =>
    have c := in_readdress (G := Low) h
    simp only [MPT.readdress] at c
    simp only [MPT.readdress,shape]
    rw [i fun y a => h y (.inr (.inl a)),j fun y a => h y (.inr (.inr a)),c]

lemma shape_and_bad (h : shape p ≠ .one ∨ shape q ≠ .two) : shape (.and x p q) = .bad := by
  simp only [shape]; rw [if_neg]; tauto

lemma shape_and_cases : shape (.and x p q) = .out ∨ shape (.and x p q) = .bad := by
  simp only [shape]; split_ifs <;> simp

lemma shape_out : shape (.and x p q) = .out ↔
    shape p = .one ∧ shape q = .two ∧ In Low (MPT.and x p q).concl := by
  rw [shape]
  by_cases c : shape p = .one ∧ shape q = .two ∧ In Low (MPT.and x p q).concl
  · rw [if_pos c]; exact iff_of_true rfl c
  · rw [if_neg c]; exact iff_of_false (by simp) c

lemma wkS_mix (s s' : Sh) : mixS (wkS A s) s' = wkS A (mixS s s') := by
  by_cases k : Of s A
  · rw [wkS,if_pos k]
    cases s <;> cases s' <;> simp only [wkS,mixS] <;>
      first | exact (if_pos k).symm | exact (ite_self _).symm
  · rw [wkS,if_neg k]
    cases s <;> cases s' <;> simp only [wkS,mixS] <;>
      first | exact (if_neg k).symm | exact (ite_self _).symm

lemma wkS_conj (s s' : Sh) : wkS (.conj A B) (mixS s s') = .bad := by
  have a : ∀ n, ¬ Pair n (.conj A B) := by simp [Pair,l,d]
  cases s <;> cases s' <;> simp only [wkS,mixS,Of] <;>
    first | exact if_neg (a _) | exact ite_self _

def axS (n : ℕ) : Sh := if n = 1 then .one else if n = 2 then .two else .bad

lemma of_axS (n : ℕ) : Of .one (l n) = (n = 1) ∧ Of .two (l n) = (n = 2) ∧
    Of .one (d n) = (n = 1) ∧ Of .two (d n) = (n = 2) := by simp [Of,Pair,l,d]

lemma out_ax (n : ℕ) (b : ¬ Low (l n) ∨ ¬ Low (d n)) : wkS (l n) (wkS (d n) .out) = .bad := by
  by_cases k : Low (d n)
  · rw [show wkS (d n) .out = .out from if_pos k]; exact if_neg (b.resolve_right (not_not.mpr k))
  · rw [show wkS (d n) .out = .bad from if_neg k]; exact ite_self _

lemma absorb_ax (n : ℕ) (s : Sh) : mixS (axS n) s = wkS (l n) (wkS (d n) s) := by
  have a := of_axS n
  have b : ¬ Low (l n) ∨ ¬ Low (d n) := by
    by_cases h : n = 5
    · subst h; right; simp [Low,l,d]
    · left; simp [Low,l,d,h]
  by_cases h : n = 1
  · subst h
    cases s
    case out => rw [out_ax _ b]; rfl
    all_goals simp [axS,wkS,mixS,a]
  by_cases h' : n = 2
  · subst h'
    cases s
    case out => rw [out_ax _ b]; rfl
    all_goals simp [axS,wkS,mixS,a]
  cases s
  case out => rw [out_ax _ b]; simp [axS,h,h',mixS]
  all_goals simp [axS,wkS,mixS,a,h,h']

lemma shape_congr {p' q' : MPT} (a : shape p = shape p') (b : shape q = shape q')
    (c : (MPT.and x p q).concl = (MPT.and x p' q').concl) :
    shape (.and x p q) = shape (.and x p' q') := by
  have : shape (.and x p q) = .out ↔ shape (.and x p' q') = .out := by
    rw [shape_out,shape_out,a,b,c]
  rcases shape_and_cases (x := x) (p := p) (q := q) with e | e
  · rw [e,this.mp e]
  · rw [e]; refine (shape_and_cases.resolve_left fun f => ?_).symm
    rw [this.mpr f] at e; cases e

lemma mix_bad (h : shape p = .out ∨ shape p = .bad) : shape (.mix p q) = .bad := by
  simp only [shape]; rcases h with h | h <;> rw [h] <;> rfl

lemma mixS_comm (s s' : Sh) : mixS s s' = mixS s' s := by cases s <;> cases s' <;> rfl

lemma shape_low (h : In Low (MPT.and x p q).concl) (e : p.concl z = some A ∨ q.concl z = some A)
    (n : z ≠ x) (n₀ : z ≠ 0::x) (n₁ : z ≠ 1::x) (g : MGood (.and x p q)) : Low A := by
  refine h z A ?_
  rw [Weak.Marked.and_concl_of_ne n n₀ n₁]
  rcases e with e | e
  · rw [e]; rfl
  · rw [(g.1.2.2.2.2.2.2 z).resolve_right (by simp [e]),e]; rfl

lemma not_low : ¬ Low (l 1) ∧ ¬ Low (l 2) := by simp [Low,l,d]

/-- Mix with a premise of the conjunction leaves a root of the wrong kind. -/
lemma ma_bad (h : MGood (.mix (.and x p q) t)) (f : t.StarFree) :
    shape (.and x (.mix p t) q) = .bad ∧ shape (.and x p (.mix q t)) = .bad := by
  have g₀ := (Rotation.ma00 h).good
  have g₁ := (Rotation.ma01 h).good
  have away {z : Addr} (m : t.concl z ≠ none) : z ≠ x ∧ ∀ i, z ≠ i::x := by
    have s := h.mix.1.and_self
    constructor
    · rintro rfl; exact (h.1.2.2 _).elim s m
    · rintro i rfl
      exact mix_ne_none_right (t₁ := .and x p q) m (h.child_none (mix_ne_none_left s) i)
  constructor
  · by_contra k
    have c := shape_out.mp (shape_and_cases.resolve_right k)
    have : shape t = .one := by
      have := c.1; simp only [shape] at this; revert this; cases shape p <;> cases shape t <;> simp [mixS]
    obtain ⟨z,e⟩ := (positive h.mix.2 f).1 this
    have a := away (z := z) (by simp [e])
    have m := (g₀.and.1.1.2.2 z).resolve_right (by simp [e])
    exact not_low.1 (shape_low c.2.2 (.inl (by simp [MPT.concl,mixOp,m,e])) a.1 (a.2 0) (a.2 1) g₀)
  · by_contra k
    have c := shape_out.mp (shape_and_cases.resolve_right k)
    have : shape t = .two := by
      have := c.2.1; simp only [shape] at this; revert this; cases shape q <;> cases shape t <;> simp [mixS]
    obtain ⟨z,e⟩ := (positive h.mix.2 f).2 this
    have a := away (z := z) (by simp [e])
    have m := (g₁.and.2.1.2.2 z).resolve_right (by simp [e])
    exact not_low.2 (shape_low c.2.2 (.inr (by simp [MPT.concl,mixOp,m,e])) a.1 (a.2 0) (a.2 1) g₁)

lemma shape_o2 {c c' : ℕ} (b : Copies c' c) (h : MGood (.un .ctr x (.wk (c'::x) A p))) :
    shape (.un .ctr x (.wk (c'::x) A p)) = shape (p.readdress (dropCopy x c)) := by
  have so := only_copy b h
  obtain ⟨τ,a,e,-,-⟩ := drop_equiv h.un.wk so.1
  rw [e,shape_readdress a]
  simp only [shape,ite_true,wkS]
  by_cases k : shape p = .bad
  · rw [k]; split_ifs <;> rfl
  · rw [if_pos (shape_in h.un.wk k _ _ so.2.1)]

lemma un_bad (h : r ≠ .ctr) : shape (.un r x p) = .bad := if_neg h
lemma wk_bad (h : shape p = .bad) : shape (.wk x A p) = .bad := by
  simp only [shape,wkS,h]; split_ifs <;> rfl

lemma disj_bad : shape (.wk x (.disj A B) p) = .bad := by
  simp only [shape,wkS]
  rw [if_neg]
  cases shape p <;> simp [Of,Pair,Low,l,d]

theorem shape_inv : Invariant shape (fun _ => True) (fun n => n = .wandL ∨ n = .wandR) where
  ctx {p q} C c e _ := by
    clear * - c e
    induction C with
    | hole => exact e
    | andL x C t i =>
      have k : (MPT.and x (C.plug p) t).concl = (MPT.and x (C.plug q) t).concl :=
        plug_concl (.andL x C t) c
      simp only [Context.plug,shape,i,k]
    | andR x t C i =>
      have k : (MPT.and x t (C.plug p)).concl = (MPT.and x t (C.plug q)).concl :=
        plug_concl (.andR x t C) c
      simp only [Context.plug,shape,i,k]
    | _ => rename_i i; simp only [Context.plug,shape,i]
  rule {n p q} k o e h g tr f f' := by
    cases e
    case exchange => exact (k.1 rfl).elim
    case swap => exact (k.2.1 rfl).elim
    case drop => exact (k.2.2 rfl).elim
    case wandL => exact (o (.inl rfl)).elim
    case wandR => exact (o (.inr rfl)).elim
    case o2a => exact shape_o2 (.inl ⟨rfl,rfl⟩) h
    case o2b => exact shape_o2 (.inr ⟨rfl,rfl⟩) h
    case ww => simp only [shape,wkS]; split_ifs <;> simp_all
    case wun_or0 => rw [un_bad (by simp),wk_bad (un_bad (by simp))]
    case wun_or1 => rw [un_bad (by simp),wk_bad (un_bad (by simp))]
    case wun_or2 => rw [un_bad (by simp),wk_bad (un_bad (by simp))]
    case wun_ctr => simp only [shape,ite_true]
    case wmixL => exact wkS_mix _ _
    case wmixR =>
      simp only [shape]
      rw [mixS_comm,wkS_mix,mixS_comm]
    case o4 =>
      rename_i x A B p q
      have a : shape (.wk x (.conj A B) (.mix p q)) = .bad := wkS_conj _ _
      rw [a]
      by_contra k
      have c := shape_out.mp (shape_and_cases.resolve_right k)
      have : shape p = .one := by
        have := c.1; simp only [shape,wkS] at this; split_ifs at this; exact this
      obtain ⟨z,e⟩ := (positive g.wk.mix.1 f.1).1 this
      have i := g.apart z (mix_ne_none_left (by simp [e]))
      refine not_low.1 (shape_low c.2.2 (z := z) (.inl ?_) ?_ ?_ ?_ h)
      · have : z ≠ 0::x := by rintro rfl; exact i.1 (List.suffix_cons _ _)
        simp [MPT.concl,addRoot,this,e]
      · rintro rfl; exact i.1 (List.suffix_refl _)
      · rintro rfl; exact i.1 (List.suffix_cons _ _)
      · rintro rfl; exact i.1 (List.suffix_cons _ _)
    case o3a => rw [un_bad (by simp),un_bad (by simp)]
    case o3b => rw [un_bad (by simp),un_bad (by simp)]
    case o3c => rw [un_bad (by simp),disj_bad]
    case o3d => rw [un_bad (by simp),disj_bad]
    case exch =>
      rename_i a c x y m n
      simp only [shape,wkS,dax]
      by_cases m1 : m = 1 <;> by_cases m2 : m = 2 <;> by_cases n1 : n = 1 <;> by_cases n2 : n = 2 <;>
        simp_all [Of,Pair,l,d]
    case absorb => exact absorb_ax _ _
    all_goals first | rfl | simp [shape,marks,dax]
  rot {p q} e h g _ f := by
    cases e with
    | uu i _ => simp only [shape]; split_ifs <;> rfl
    | mixL _ =>
      simp only [shape]; split_ifs
      · rfl
      · rfl
    | mixR _ =>
      simp only [shape]; split_ifs
      · rfl
      · exact mixS_comm _ _
    | @andL s x y P Q i _ =>
      by_cases k : s = .ctr
      · subst k
        have c := in_ctr (G := Low) g
        rw [(Rotation.andL i h).sound.2.2.concl] at c
        simp only [shape,ite_true,c]
      · rw [un_bad k,shape_and_bad (.inl (by rw [un_bad k]; simp))]
    | @andR s x y P Q i _ =>
      by_cases k : s = .ctr
      · subst k
        have c := in_ctr (G := Low) g
        rw [(Rotation.andR i h).sound.2.2.concl] at c
        simp only [shape,ite_true,c]
      · rw [un_bad k,shape_and_bad (.inr (by rw [un_bad k]; simp))]
    | aa00 | aa01 | aa10 | aa11 =>
      rw [shape_and_bad,shape_and_bad]
      · first
          | exact .inl (by rcases shape_and_cases with e | e <;> rw [e] <;> simp)
          | exact .inr (by rcases shape_and_cases with e | e <;> rw [e] <;> simp)
      · first
          | exact .inl (by rcases shape_and_cases with e | e <;> rw [e] <;> simp)
          | exact .inr (by rcases shape_and_cases with e | e <;> rw [e] <;> simp)
    | ma00 _ => rw [mix_bad shape_and_cases,(ma_bad h f.2).1]
    | ma01 _ => rw [mix_bad shape_and_cases,(ma_bad h f.2).2]
    | @ma10 y P Q R _ =>
      have a := (ma_bad (Rotation.mixComm h).good f.1).1
      have b : shape (.mix R (.and y P Q)) = shape (.mix (.and y P Q) R) := mixS_comm _ _
      rw [b,mix_bad shape_and_cases,← a]
      refine shape_congr (mixS_comm _ _) rfl ?_
      have c : (MPT.mix P R).concl = (MPT.mix R P).concl :=
        (mixOp_comm _ _ g.and.1.1.2.2).symm
      exact plug_concl (.andL y .hole Q) c
    | @ma11 y P Q R _ =>
      have a := (ma_bad (Rotation.mixComm h).good f.1).2
      have b : shape (.mix R (.and y P Q)) = shape (.mix (.and y P Q) R) := mixS_comm _ _
      rw [b,mix_bad shape_and_cases,← a]
      refine shape_congr rfl (mixS_comm _ _) ?_
      have c : (MPT.mix Q R).concl = (MPT.mix R Q).concl :=
        (mixOp_comm _ _ g.and.2.1.2.2).symm
      exact plug_concl (.andR y P .hole) c
    | mixComm _ => exact mixS_comm _ _
    | @mixAssoc P Q R _ =>
      simp only [shape]; cases shape P <;> cases shape Q <;> cases shape R <;> rfl
    | ctrComm _ => simp only [shape]; rw [shape_readdress (comm_spec h).1]
    | ctrAssoc _ => simp only [shape]; rw [shape_readdress (assoc_spec h).1]

/-- One of the two exchanges of a weakening with a conjunction is needed. -/
theorem wand_needed (𝓝 : List Schema) (sub : 𝓝 ⊆ linear) (a : s_wandL ∉ 𝓝) (b : s_wandR ∉ 𝓝) :
    ¬ Presents 𝓝 := by
  obtain ⟨ha,hb,i⟩ := PWS.LKStar.Syn.Need.Check.same_spec (n := 12)
    (a := .wk [4] (l 5) (.and [1] (.ax [0,1] [2] 1) (.ax [1,1] [3] 2)))
    (b := .and [1] (.wk [4] (l 5) (.ax [0,1] [2] 1)) (.ax [1,1] [3] 2)) (by decide +kernel)
  refine needed_of shape_inv all_closed ha hb (all_in _) i ?_ 𝓝 sub
    (by rintro _ (rfl | rfl) <;> assumption)
  have e : shape (embed (.and [1] (.wk [4] (l 5) (.ax [0,1] [2] 1)) (.ax [1,1] [3] 2))) = .bad :=
    shape_and_bad (.inl (by simp [embed,shape,wkS,Of,Pair,l,d]))
  rw [e]
  have low : In Low (MPT.and [1] (.ax [0,1] [2] 1) (.ax [1,1] [3] 2)).concl := by
    intro z A e
    simp only [MPT.concl,andOp,andSeq,andV,axOp] at e
    split_ifs at e <;> simp_all [Low,l,d] <;> grind
  simp [embed,shape,wkS,Of,low,Low,l]

end PWS.LKStar.G12.Need
