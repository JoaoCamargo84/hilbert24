import ProofsWithoutSyntax.LKStarG11BarrierNeed
import ProofsWithoutSyntax.LKStarG11AndMarkNeed
import ProofsWithoutSyntax.LKStarG11SideMarkNeed
import ProofsWithoutSyntax.LKStarG11WeakMark
import ProofsWithoutSyntax.LKStarG11OrWeak

/-! # `m3` is needed in the small family, and the small family is irredundant

A formula is bad if it contains one fixed literal. The conjunctions considered here have two bad
conjuncts, so `m6R` applies only to proofs that already have a mark at a bad root. Without `m3`,
`m1R` and `m1L` no step starting from a proof without such marks gives an unused root the mark
that `m6R` needs. The invariant is the presence of a mark at a bad root and, if there is none,
the set of states of `Act.right_needed`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.LiveMark

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (change on₀ conR laws_right)

variable {p q : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {n : ℕ}

def Bad : Formula → Prop
  | .lit n b => n = 5 ∧ b = false
  | .conj A B | .disj A B => Bad A ∨ Bad B

/-- The dual of the fixed literal does not occur, and conjunctions have two bad conjuncts. -/
def Even : Formula → Prop
  | .lit n b => ¬ (n = 5 ∧ b = true)
  | .conj A B => (Even A ∧ Bad A) ∧ Even B ∧ Bad B
  | .disj A B => Even A ∧ Even B

lemma closed : Closed Even := ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h => h⟩

def At (o : Option Formula) : Prop := ∃ A, o = some A ∧ Bad A

lemma at_some : At (some A) ↔ Bad A := by simp [At]

/-- A mark at a bad root. -/
def BM : MPT → Prop
  | .ax .. | .star => False
  | .un _ _ p | .wk _ _ p => BM p
  | .and _ p q | .mix p q => BM p ∨ BM q
  | .mark x p => BM p ∨ At (p.concl x)

abbrev M : Act := change on₀ conR

def F (p : MPT) : Prop × (Set Addr → Prop) := (BM p,fun s => ¬ BM p ∧ M.sem.eval p s)

lemma F_eq (a : BM p ↔ BM q) (b : ¬ BM p → M.sem.eval p = M.sem.eval q) : F p = F q := by
  refine Prod.ext (propext a) (funext fun s => propext ?_)
  change (¬ BM p ∧ _) ↔ (¬ BM q ∧ _)
  rw [← a]
  exact and_congr_right fun n => by rw [b n]

lemma F_iff (h : F p = F q) : (BM p ↔ BM q) ∧ (¬ BM p → M.sem.eval p = M.sem.eval q) := by
  have a : BM p ↔ BM q := iff_of_eq (congrArg Prod.fst h)
  refine ⟨a,fun n => funext fun s => propext ?_⟩
  have := congrFun (congrArg Prod.snd h) s
  change (¬ BM p ∧ _) = (¬ BM q ∧ _) at this
  rw [← a] at this
  simpa [n] using this

lemma BM_readdress {τ : Addr ≃ Addr} (d : Respects τ p) : BM (p.readdress τ) ↔ BM p := by
  induction p with
  | ax | star => rfl
  | un _ _ _ i => exact i fun y a => d y (.inr a)
  | wk _ _ _ i => exact i fun y a => d y a
  | mark x p i =>
    refine or_congr (i fun y a => d y a) ?_
    rw [concl_readdress τ p fun y a => d y a,Equiv.symm_apply_apply]
  | and _ _ _ i j => exact or_congr (i fun y a => d y (.inr (.inl a))) (j fun y a => d y (.inr (.inr a)))
  | mix _ _ i j => exact or_congr (i fun y a => d y (.inl a)) (j fun y a => d y (.inr a))

lemma ctx (C : Context) (c : p.concl = q.concl) (e : F p = F q) :
    F (C.plug p) = F (C.plug q) := by
  obtain ⟨a,b⟩ := F_iff e
  have k := fun C : Context => plug_concl C c
  have m : BM (C.plug p) ↔ BM (C.plug q) := by
    induction C with
    | hole => exact a
    | _ => rename_i i; simp only [Context.plug,BM,i,k]
  have l : BM p → BM (C.plug p) := by
    intro h
    induction C with
    | hole => exact h
    | _ => rename_i i; simp only [Context.plug,BM] at *; tauto
  exact F_eq m fun n => Sem.ctx _ C (b fun h => n (l h))

lemma rot (e : Rotation p q) (h : MGood p) (m : mMixes p = 0) : F p = F q := by
  refine F_eq ?_ fun _ => Act.rot laws_right e h m
  cases e with
  | ctrComm _ => exact (BM_readdress (comm_spec h).1).symm
  | ctrAssoc _ => exact (BM_readdress (assoc_spec h).1).symm
  | _ => simp only [BM] <;> tauto

/-- The schemes that the invariant does not have. -/
def out (n : Nm) : Prop := n = .m1R ∨ n = .m1L ∨ n = .m3 ∨ n = .m2un_or0 ∨ n = .m2un_or1

lemma dax_none {a b : Addr} (h : MGood (.ax a b n)) (g : In Even (MPT.ax a b n).concl) :
    ¬ BM (dax a b n) ∧ ¬ BM (.mark b (.ax a b n)) := by
  have ab : a ≠ b := h.1
  have hb : (MPT.ax a b n).concl b = some (.lit n true) := by simp [MPT.concl,axOp,ab.symm]
  have ha : (MPT.ax a b n).concl a = some (.lit n false) := by simp [MPT.concl,axOp]
  have k := g b _ hb
  constructor
  · rintro (k' | ⟨A,e,f⟩)
    · exact k'
    · rw [ha] at e; cases e; exact k ⟨f.1,rfl⟩
  · rintro (k' | ⟨A,e,f⟩)
    · exact k'
    · rw [hb] at e; cases e; exact absurd f.2 (by simp)

lemma input_bad (h : MGood (.and x p q)) (g : In Even (MPT.and x p q).concl) :
    At (p.concl (0::x)) ∧ At (q.concl (1::x)) ∧ At ((MPT.and x p q).concl x) := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
  obtain ⟨B,b⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
  have e : (MPT.and x p q).concl x = some (.conj A B) := by
    simp [MPT.concl,andOp_self,andSeq,andV,a,b]
  have k := g x _ e
  exact ⟨⟨A,a,k.1.2⟩,⟨B,b,k.2.2⟩,⟨_,e,.inl k.1.2⟩⟩

lemma at_side (h : MGood (.mark y (.un r x p))) (n : y ≠ x) :
    At ((MPT.un r x p).concl y) ↔ At (p.concl y) := by
  have c (d : ℕ) : y ≠ d::x := fun e => h.1.2 (e ▸ h.mark.child_none h.mark.un_seq d)
  rw [Direct.un_away n (c _) (c _)]

lemma bm_rule {k : Nm} (o : ¬ out k) (e : R k p q) (h : MGood p) (h' : MGood q)
    (g : In Even p.concl) (m : mMixes p = 0) (m' : mMixes q = 0) : BM p ↔ BM q := by
  cases e with
  | wmixL | wmixR | m2mixL | m2mixR | absorb => simp [mMixes] at m
  | o4 => simp [mMixes] at m'
  | m1R => exact (o (.inl rfl)).elim
  | m1L => exact (o (.inr (.inl rfl))).elim
  | m3 => exact (o (.inr (.inr (.inl rfl)))).elim
  | m2un_or0 => exact (o (.inr (.inr (.inr (.inl rfl))))).elim
  | m2un_or1 => exact (o (.inr (.inr (.inr (.inr rfl))))).elim
  | exchange => rfl
  | swap => exact or_comm
  | drop =>
    have g₀ := (g.andL closed h).wk h.and.1
    have k := (dax_none h.and.1.wk.mark g₀).1
    exact ⟨fun a => a.elim (fun a => (k a).elim) id,.inr⟩
  | o2a =>
    obtain ⟨τ,a,e,-⟩ := drop_equiv h.un.wk (only_copy (c := 3) (.inl ⟨rfl,rfl⟩) h).1
    rw [e]; exact (BM_readdress a).symm
  | o2b =>
    obtain ⟨τ,a,e,-⟩ := drop_equiv h.un.wk (only_copy (c := 2) (.inr ⟨rfl,rfl⟩) h).1
    rw [e]; exact (BM_readdress a).symm
  | ww | wun_or0 | wun_or1 | wun_or2 | wun_ctr | wandL | wandR | o3a | o3b | o3c | o3d => rfl
  | @m2un_or2 x p =>
    have w := h.mark.1.2.1
    obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp
      (URule.input_ne_none w (z := 0::x) (by simp [URule.digits]))
    obtain ⟨B,b⟩ := Option.ne_none_iff_exists'.mp
      (URule.input_ne_none w (z := 1::x) (by simp [URule.digits]))
    have e : (MPT.un .or₂ x p).concl x = some (.disj A B) := by
      simp [MPT.concl,unOp_self,URule.seq,a,b]
    change BM p ∨ At ((MPT.un .or₂ x p).concl x) ↔ (BM p ∨ At (p.concl (1::x))) ∨ At (p.concl (0::x))
    rw [e,a,b,at_some,at_some,at_some]; simp only [Bad]; tauto
  | @m2un_ctr x p =>
    obtain ⟨A,a,b,e⟩ := Barrier.ctr_copies h.mark
    change BM p ∨ At ((MPT.un .ctr x p).concl x) ↔ (BM p ∨ At (p.concl (3::x))) ∨ At (p.concl (2::x))
    rw [e,a,b]; tauto
  | m2side_or0 n | m2side_or1 n | m2side_or2 n | m2side_ctr n => exact or_congr_right (at_side h n)
  | m2wk n =>
    refine or_congr_right ?_
    simp [MPT.concl,addRoot,n]
  | m2and =>
    have k := input_bad h.mark g
    exact iff_of_true (.inr k.2.2) (.inl (.inr k.1))
  | @m2andL x y p q a n =>
    have w := h.mark
    have nx : y ≠ x := by rintro rfl; exact a w.1.2.2.2.2.1
    have e := (Barrier.concl_and w).left y a n
    change (BM p ∨ BM q) ∨ At ((MPT.and x p q).concl y) ↔ (BM p ∨ At (p.concl y)) ∨ BM q
    rw [e]; tauto
  | @m2andR x y p q a n =>
    have e := (Barrier.concl_and h.mark).right y a n
    change (BM p ∨ BM q) ∨ At ((MPT.and x p q).concl y) ↔ BM p ∨ (BM q ∨ At (q.concl y))
    rw [e]; tauto
  | @m2comm x y p =>
    change (BM p ∨ At (p.concl x)) ∨ At (p.concl y) ↔ (BM p ∨ At (p.concl y)) ∨ At (p.concl x)
    tauto
  | @m2idem x p =>
    change (BM p ∨ At (p.concl x)) ∨ At (p.concl x) ↔ BM p ∨ At (p.concl x)
    tauto
  | flip =>
    have k := dax_none h.mark g
    exact iff_of_false k.2 k.1
  | @exch a b x y m₀ n₀ =>
    have g₀ := (g.wk h).wk h.wk
    have k := dax_none h.wk.wk.mark g₀
    refine iff_of_false k.1 ?_
    -- the literal of the second axiom is introduced by the second weakening
    rintro (a | ⟨A,e,f⟩)
    · exact a
    · have e' : (MPT.ax a b m₀).concl a = some (.lit m₀ false) := by simp [MPT.concl,axOp]
      rw [e'] at e
      cases e
      have := (g.wk h) b (.lit m₀ true) (by simp [MPT.concl,addRoot])
      exact this ⟨f.1,rfl⟩
  | m6R =>
    have k := input_bad h g
    exact iff_of_true (.inl (.inr k.1)) (.inl (.inr k.1))
  | m6L =>
    have k := input_bad h g
    exact iff_of_true (.inr (.inr k.2.1)) (.inr (.inr k.2.1))

theorem invariant : Invariant F Even out where
  ctx C c e _ := ctx C c e
  rot e h _ _ m := rot e h m
  rule {k p q} o e h h' g m m' _ := by
    refine F_eq (bm_rule o e h h' g m m') fun n => ?_
    by_cases f : k = .m6R
    · subst f
      cases e with
      | m6R => exact (n (.inl (.inr (input_bad h g).1))).elim
    · exact Act.rule laws_right (fun a => a.elim (fun a => o (.inl a)) f) e h h' m m'

/-! ## Two proofs -/

open Act (l d)
open Weak.WPT

def badB : Formula → Bool
  | .lit n b => n == 5 && !b
  | .conj A B | .disj A B => badB A || badB B

def evenB : Formula → Bool
  | .lit n b => !(n == 5 && b)
  | .conj A B => (evenB A && badB A) && (evenB B && badB B)
  | .disj A B => evenB A && evenB B

lemma bad_ofB : ∀ A : Formula, badB A = true → Bad A
  | .lit _ _,h => by simpa [badB,Bad] using h
  | .conj A B,h | .disj A B,h => by
    simp only [badB,Bool.or_eq_true] at h
    exact h.imp (bad_ofB A) (bad_ofB B)

lemma even_ofB : ∀ A : Formula, evenB A = true → Even A
  | .lit _ _,h => by simpa [evenB,Even,imp_iff_not_or] using h
  | .conj A B,h => by
    simp only [evenB,Bool.and_eq_true] at h
    exact ⟨⟨even_ofB A h.1.1,bad_ofB A h.1.2⟩,even_ofB B h.2.1,bad_ofB B h.2.2⟩
  | .disj A B,h => by
    simp only [evenB,Bool.and_eq_true] at h
    exact ⟨even_ofB A h.1,even_ofB B h.2⟩

lemma BM_embed (a : Weak.WPT) : ¬ BM (embed a) := by
  induction a <;> simp_all [embed,BM]

/-- Without `m3` a part of the family needs `m1R`, `m1L` or a rule for marks at a one-sided
disjunction. -/
theorem m3_needed_of (𝓝 : List Schema) (sub : 𝓝 ⊆ mixless) (a : s_m3 ∉ 𝓝) (b : s_m1R ∉ 𝓝)
    (c : s_m1L ∉ 𝓝) (d₀ : s_m2un_or0 ∉ 𝓝) (d₁ : s_m2un_or1 ∉ 𝓝) : ¬ FreePresents 𝓝 := by
  obtain ⟨ha,hb,i⟩ := Check.same_spec (n := 12)
    (a := Act.side (Weak.WPT.un (.or₁ (l 5)) [1,0] (ax [3] [1,1,0] 1)))
    (b := wk [0] (.conj (l 5) (.disj (l 5) (d 1))) (wk [3] (l 1) (ax [1] [2] 0)))
    (by decide +kernel)
  refine needed_of invariant closed ha hb rfl rfl
    (Direct.in_of even_ofB (by decide +kernel)) i ?_ 𝓝 sub
    (by rintro _ (rfl | rfl | rfl | rfl | rfl) <;> assumption)
  intro e
  have k := (F_iff e).2 (BM_embed _)
  revert k
  refine Act.ne_of (M := M) (z := [3]) ⟨_,⟨∅,_,Act.eval_wk.mpr (.inl rfl),
    ⟨{[3],[1,1,0]},.inr rfl,True,?_,rfl⟩,True,?_,rfl⟩,?_⟩
    (fun _ h => Act.eval_wk.mp (Act.eval_wk.mp h)) (by decide) (by decide)
  · simp [M,change,on₀,i₁]
  · simp [M,change,conR,Act.unS]
  · simp [Act.andS,Act.unS,i₀,i₁]

end LiveMark

/-! ## The small family is irredundant -/

/-- **No scheme of `small` can be left out.** The fixed moves are the 24 rotations, and the
vertices are the Mix-free marked proofs without `∗`. -/
theorem small_irredundant : ∀ S ∈ small, Needed FreePresents small S := by
  have up {S : Schema} (h : Needed FreePresents mixless S) := h.mono small_subset
  have no := spare_not_small
  have two {S T : Schema} (h : ∀ 𝓝, 𝓝 ⊆ mixless → S ∉ 𝓝 → T ∉ 𝓝 → ¬ FreePresents 𝓝)
      (m : T ∈ spare) : Needed FreePresents small S := fun 𝓝 s o =>
    h 𝓝 (fun _ a => small_subset (s a)) o fun a => no T m (s a)
  intro S m
  simp only [small,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact up Direct.drop_needed
  · exact two (fun 𝓝 s a b => Act.o2_needed 𝓝 s b a) (T := s_o2a) (by simp [spare])
  · exact up Direct.ww_needed
  · exact up OrWeak.wun_or2_needed
  · exact up Barrier.wun_ctr_needed
  · exact up Direct.wandL_needed
  · exact up Direct.wandR_needed
  · exact up Act.o3a_needed
  · exact up Act.o3b_needed
  · exact two (fun 𝓝 s a b => Act.o3cd_needed 𝓝 s b a) (T := s_o3c) (by simp [spare])
  · exact up Act.m2un_or2_needed
  · exact up Act.m2un_ctr_needed
  · exact up SideMark.m2side_or2_needed
  · exact up SideMark.m2side_ctr_needed
  · exact up WeakMark.m2wk_needed
  · exact up Act.m2and_needed
  · exact up AndMark.m2andL_needed
  · exact up AndMark.m2andR_needed
  · exact fun 𝓝 s o => LiveMark.m3_needed_of 𝓝 (fun _ a => small_subset (s a)) o
      (fun a => no s_m1R (by simp [spare]) (s a)) (fun a => no s_m1L (by simp [spare]) (s a))
      (fun a => no s_m2un_or0 (by simp [spare]) (s a)) (fun a => no s_m2un_or1 (by simp [spare]) (s a))
  · exact up Act.flip_needed
  · exact two (fun 𝓝 s a b => Act.right_needed 𝓝 s b a) (T := s_m1R) (by simp [spare])
  · exact two (fun 𝓝 s a b => Act.left_needed 𝓝 s b a) (T := s_m1L) (by simp [spare])

end PWS.LKStar.Syn.Need
