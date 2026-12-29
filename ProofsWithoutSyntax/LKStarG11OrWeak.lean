import ProofsWithoutSyntax.LKStarG11Direct

/-! # A weakening beside a disjunction of two contacts

Without conjunctions a proof has one axiom. Its contacts are read off the usual active roots.
The invariant records whether a disjunction joined both contacts before the literal `5` was
introduced. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.OrWeak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (l d change on₀ con₀ unS mem_unS mem_unS_self mem_unS_child)
open Direct Weak.WPT

variable {p q : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {n : Nm} {s s' : Set Addr}

abbrev M : Act := change on₀ con₀

lemma laws : M.Laws (fun _ => False) := by
  constructor <;> simp only [change,on₀,con₀,false_or,or_false] <;>
    first | exact Act.dead₀ | exact fun _ => Act.flip₀ | (intros; tauto) | skip
  all_goals exact fun a b c m o h k => ⟨b ∨ c,Iff.rfl,by tauto⟩

theorem inv (G : Formula → Prop) : Invariant M.sem.eval G (fun _ => False) := Act.invariant laws G

/-- Formulas without conjunction and without the atom `5`. -/
def Clean : Formula → Prop
  | .lit n _ => n ≠ 5
  | .disj A B => Clean A ∧ Clean B
  | .conj _ _ => False

/-- The literal `5`, or a clean formula. -/
def Good : Formula → Prop
  | .lit n b => n = 5 → b = false
  | .disj A B => Clean A ∧ Clean B
  | .conj _ _ => False

lemma good_of : ∀ A, Clean A → Good A
  | .lit _ _,h => fun e => (h e).elim
  | .disj _ _,h => h
  | .conj _ _,h => h

lemma closed : Closed Good := ⟨fun h => h.elim,fun h => ⟨good_of _ h.1,good_of _ h.2⟩⟩

/-- The literal `5` has been introduced. -/
def seen : MPT → Prop
  | .ax .. | .star | .mix .. | .and .. => False
  | .un _ _ p | .mark _ p => seen p
  | .wk _ A p => seen p ∨ A = .lit 5 false

/-- Both inputs are contacts. -/
def Both (x : Addr) (p : MPT) : Prop := ∃ s, M.sem.eval p s ∧ 0::x ∈ s ∧ 1::x ∈ s

/-- A disjunction joined two contacts before the literal `5` was introduced. -/
def flag : MPT → Prop
  | .ax .. | .star | .mix .. | .and .. => False
  | .un r x p => flag p ∨ r = .or₂ ∧ ¬ seen p ∧ Both x p
  | .wk _ _ p | .mark _ p => flag p

def alive (p : MPT) : Prop := ∃ s, M.sem.eval p s ∧ s.Nonempty

def F (p : MPT) : (Set Addr → Prop) × Prop × Prop :=
  (M.sem.eval p,alive p ∧ seen p,alive p ∧ flag p)

lemma eq_iff : F p = F q ↔ M.sem.eval p = M.sem.eval q ∧
    (alive p → (seen p ↔ seen q) ∧ (flag p ↔ flag q)) := by
  constructor
  · intro e
    have a : M.sem.eval p = M.sem.eval q := congrArg Prod.fst e
    have b := congrArg (Prod.fst ∘ Prod.snd) e
    have c := congrArg (Prod.snd ∘ Prod.snd) e
    simp only [F,Function.comp_apply,eq_iff_iff] at b c
    have k : alive p ↔ alive q := by simp only [alive,a]
    exact ⟨a,fun h => by tauto⟩
  · rintro ⟨a,b⟩
    have k : alive p ↔ alive q := by simp only [alive,a]
    refine Prod.ext a (Prod.ext (propext ?_) (propext ?_)) <;> simp only [F] <;> tauto

lemma unS_empty {o : Prop} (h : ¬ o) : unS r x ∅ o = ∅ := by
  ext z
  by_cases f : z = x
  · subst f; simp [mem_unS_self,h]
  · rw [mem_unS f]; simp

lemma on_empty {o : Prop} (h : M.on r False False o) : ¬ o := by
  cases r <;> simpa [change,on₀] using h

/-- A state after a unary rule has contacts only if the state before has. -/
lemma nonempty_un {u : Set Addr} {o : Prop} (h : M.on r (i₀ r::x ∈ u) (i₁ r::x ∈ u) o)
    (k : (unS r x u o).Nonempty) : u.Nonempty := by
  rw [Set.nonempty_iff_ne_empty] at k ⊢
  rintro rfl
  exact k (unS_empty (on_empty h))

lemma alive_un (h : alive (.un r x p)) : alive p := by
  obtain ⟨s,⟨u,e,o,k,rfl⟩,n⟩ := h
  exact ⟨u,e,nonempty_un k n⟩

lemma alive_mark (h : alive (.mark x p)) : alive p := by
  obtain ⟨s,e,n⟩ := h
  exact ⟨s,(Act.eval_mark.mp e).1,n⟩

lemma alive_wk (h : alive (.wk x A p)) : alive p := by
  obtain ⟨s,e,n⟩ := h
  exact ⟨s,Act.eval_wk.mp e,n⟩

lemma ctx (C : Context) (e : F p = F q) : F (C.plug p) = F (C.plug q) := by
  induction C with
  | hole => exact e
  | wk y A C i =>
    obtain ⟨a,b⟩ := eq_iff.mp i
    refine eq_iff.mpr ⟨?_,fun h => ?_⟩
    · simp only [Context.plug,Sem.eval,a]
    · have := b (alive_wk h); simp only [Context.plug,seen,flag]; tauto
  | mark y C i =>
    obtain ⟨a,b⟩ := eq_iff.mp i
    refine eq_iff.mpr ⟨?_,fun h => ?_⟩
    · simp only [Context.plug,Sem.eval,a]
    · have := b (alive_mark h); simp only [Context.plug,seen,flag]; tauto
  | un r y C i =>
    obtain ⟨a,b⟩ := eq_iff.mp i
    refine eq_iff.mpr ⟨?_,fun h => ?_⟩
    · simp only [Context.plug,Sem.eval,a]
    · have := b (alive_un h); simp only [Context.plug,seen,flag,Both,a]; tauto
  | andL y C q i | andR y q C i =>
    obtain ⟨a,b⟩ := eq_iff.mp i
    exact eq_iff.mpr ⟨by simp only [Context.plug,Sem.eval,a],fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  | mixL | mixR => exact eq_iff.mpr ⟨rfl,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

/-! ## One axiom -/

def Thread : MPT → Prop
  | .ax .. | .star => True
  | .un _ _ p | .mark _ p | .wk _ _ p => Thread p
  | .and .. | .mix .. => False

lemma thread (h : MGood p) (g : In Good p.concl) (m : mMixes p = 0) : Thread p := by
  induction p with
  | ax | star => trivial
  | mix => simp [mMixes] at m
  | and => exact (no_conj (by simp [Good]) h g).elim
  | mark x p i => exact i h.mark g m
  | wk x A p i => exact i h.wk (g.wk h) m
  | un r x p i => exact i h.un (g.un closed h) m

lemma uniq (t : Thread p) (e : M.sem.eval p s) (e' : M.sem.eval p s') (n : s.Nonempty)
    (n' : s'.Nonempty) : s = s' := by
  induction p generalizing s s' with
  | ax a b k =>
    rcases e with rfl | rfl
    · exact (Set.not_nonempty_empty n).elim
    rcases e' with rfl | rfl
    · exact (Set.not_nonempty_empty n').elim
    rfl
  | star => exact e.elim
  | mix | and => exact t.elim
  | mark x p i => exact i t (Act.eval_mark.mp e).1 (Act.eval_mark.mp e').1 n n'
  | wk x A p i => exact i t (Act.eval_wk.mp e) (Act.eval_wk.mp e') n n'
  | un r x p i =>
    obtain ⟨u,e,o,k,rfl⟩ := e
    obtain ⟨u',e',o',k',rfl⟩ := e'
    obtain rfl := i t e e' (nonempty_un k n) (nonempty_un k' n')
    have : o ↔ o' := by
      cases r <;> simp only [change,on₀] at k k' <;> exact k.trans k'.symm
    rw [propext this]

lemma seen_of (h : MGood p) (g : In Good p.concl) (m : mMixes p = 0)
    (e : p.concl z = some (.lit 5 false)) : seen p := by
  induction p generalizing z with
  | ax a b n =>
    exfalso
    have ab : a ≠ b := h.1
    have g' := g b (.lit n true) (by simp [MPT.concl,axOp,ab.symm])
    simp only [MPT.concl,axOp] at e
    split_ifs at e <;> cases e
    exact absurd (g' rfl) (by simp)
  | star => cases e
  | mix => simp [mMixes] at m
  | and => exact (no_conj (by simp [Good]) h g).elim
  | mark y p i => exact i h.mark g m e
  | wk y B p i =>
    by_cases k : z = y
    · subst k
      exact .inr (by simpa [MPT.concl,addRoot] using e)
    · exact .inl (i h.wk (g.wk h) m (by simpa [MPT.concl,addRoot,k] using e))
  | un r y p i =>
    refine i (z := if z = y then i₀ r::y else z) h.un (g.un closed h) m ?_
    by_cases f : z = y
    · subst f
      rw [if_pos rfl]
      have e' : r.seq z p.concl = some (.lit 5 false) := by simpa only [MPT.concl,unOp_self] using e
      cases r with
      | or₀ D =>
        simp only [URule.seq] at e'
        obtain ⟨A,-,k⟩ := Option.map_eq_some_iff.mp e'
        cases k
      | or₁ D =>
        simp only [URule.seq] at e'
        obtain ⟨A,-,k⟩ := Option.map_eq_some_iff.mp e'
        cases k
      | or₂ => simp only [URule.seq] at e'; split at e' <;> cases e'
      | ctr =>
        obtain ⟨B,b,b',k⟩ := ctr_seq_ne_none h.1.2.1
        rw [ctr_seq_eq b b' k] at e'; exact b.trans e'
    · rw [if_neg f]
      have : z ∉ r.digits.map (· :: y) := by
        intro a; simp only [MPT.concl,unOp,f,a,if_true,if_false] at e; cases e
      simp only [MPT.concl] at e
      rwa [unOp_of_ne _ _ f this] at e

@[simp] lemma seen_addr (σ : Addr → Addr) (p : MPT) : seen (p.readdress σ) ↔ seen p := by
  induction p <;> simp [MPT.readdress, seen, *]

lemma flag_addr {τ : Addr ≃ Addr} (d : Respects τ p) : flag (p.readdress τ) ↔ flag p := by
  induction p with
  | ax | star | mix | and => rfl
  | mark x p i => exact i fun y a => d y a
  | wk x A p i => exact i fun y a => d y a
  | un r x p i =>
    have dp : Respects τ p := fun y a => d y (.inr a)
    refine or_congr (i dp) (and_congr_right fun _ => and_congr (not_congr (seen_addr _ _)) ?_)
    have dx := d x (.inl rfl)
    constructor
    · rintro ⟨s,e,a,b⟩
      rw [← M.equi.symm τ s] at e a b
      refine ⟨_,(M.equi.eval dp).mp e,?_,?_⟩
      · change τ.symm (0::τ x) ∈ M.equi.act τ.symm s at a
        rwa [← dx,Equiv.symm_apply_apply] at a
      · change τ.symm (1::τ x) ∈ M.equi.act τ.symm s at b
        rwa [← dx,Equiv.symm_apply_apply] at b
    · rintro ⟨s,e,a,b⟩
      refine ⟨_,(M.equi.eval dp).mpr e,?_,?_⟩
      · change τ.symm (0::τ x) ∈ s
        rwa [← dx,Equiv.symm_apply_apply]
      · change τ.symm (1::τ x) ∈ s
        rwa [← dx,Equiv.symm_apply_apply]

/-- An independent rule does not change whether both inputs are contacts. -/
lemma both_un (i : Indep x y) : Both x (.un r y p) ↔ Both x p := by
  constructor
  · rintro ⟨s,⟨u,e,o,-,rfl⟩,a,b⟩
    exact ⟨u,e,(mem_unS_child i).mp a,(mem_unS_child i).mp b⟩
  · rintro ⟨u,e,a,b⟩
    have : ∃ o, M.on r (i₀ r::y ∈ u) (i₁ r::y ∈ u) o := by
      cases r <;> exact ⟨_,Iff.rfl⟩
    obtain ⟨o,k⟩ := this
    exact ⟨_,⟨u,e,o,k,rfl⟩,(mem_unS_child i).mpr a,(mem_unS_child i).mpr b⟩

lemma clean_ne (h : Clean A) : A ≠ .lit 5 false := by rintro rfl; exact h rfl

theorem invariant : Invariant F Good (· = .wun_or2) where
  ctx C _ e _ := ctx C e
  rule {n p q} o e h h' g m m' sf := by
    refine eq_iff.mpr ⟨(inv Good).rule id e h h' g m m' sf,fun al => ?_⟩
    have nc : ∀ A B, ¬ Good (.conj A B) := by simp [Good]
    cases e with
    | wun_or2 => exact (o rfl).elim
    | wmixL | wmixR | m2mixL | m2mixR | absorb => simp [mMixes] at m
    | o4 => simp [mMixes] at m'
    | exchange => exact (nc _ _ (g _ _ (if_pos rfl))).elim
    | swap | drop | wandL | wandR | m1R | m1L | m6R | m6L => exact (no_conj nc h g).elim
    | m2and | m2andL | m2andR => exact (no_conj nc h.mark g).elim
    | ww => exact ⟨or_right_comm,Iff.rfl⟩
    | wun_or0 | wun_or1 | wun_ctr | m2comm | m2idem | m2wk | m2un_or0 | m2un_or1
    | m2un_ctr | m2side_or0 | m2side_or1 | m2side_ctr | flip | m3 => simp [seen,flag,dax]
    | @m2un_or2 x p =>
      refine ⟨Iff.rfl,or_congr_right (iff_of_false ?_ ?_)⟩
      · rintro ⟨-,-,u,e,a,b⟩
        obtain ⟨s,k,n⟩ := al
        obtain ⟨⟨u',e',o,c,rfl⟩,nx⟩ := Act.eval_mark.mp k
        obtain rfl := uniq (thread h.mark.un (In.un closed h.mark g) m) e e' ⟨_,a⟩ (nonempty_un c n)
        exact nx (mem_unS_self.mpr (c.mpr (.inl a)))
      · rintro ⟨-,-,u,e,a,-⟩
        exact (Act.eval_mark.mp e).2 a
    | @m2side_or2 x y p n =>
      refine ⟨Iff.rfl,or_congr_right (and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩)⟩
      · rintro ⟨u,e,a,b⟩
        obtain ⟨s,k,n'⟩ := al
        obtain ⟨⟨u',e',o,c,rfl⟩,ny⟩ := Act.eval_mark.mp k
        obtain rfl := uniq (thread h.mark.un (In.un closed h.mark g) m) e e' ⟨_,a⟩ (nonempty_un c n')
        refine ⟨u,Act.eval_mark.mpr ⟨e,fun l => ny ((mem_unS n).mpr ⟨l,?_,?_⟩)⟩,a,b⟩ <;>
          · rintro rfl; have := h.1.2; simp [MPT.concl,unOp,URule.digits,i₀,i₁] at this
      · rintro ⟨u,e,a,b⟩; exact ⟨u,(Act.eval_mark.mp e).1,a,b⟩
    | @o3a x A p =>
      have k := h.1.2.1
      have a : A ≠ .lit 5 false := by
        obtain ⟨B,b⟩ := Option.ne_none_iff_exists'.mp k
        have g' := g x B (by simpa only [MPT.concl,unOp_self] using b)
        simp only [URule.seq,MPT.concl,addRoot,if_true] at b
        split at b
        · rename_i C D c _; cases c; cases b; exact clean_ne g'.1
        · cases b
      refine ⟨by simp [seen,a],?_⟩
      simp only [flag]
      refine or_congr_right (iff_of_false ?_ (by simp))
      rintro ⟨-,-,u,e,l,-⟩
      exact Act.absent h.un.wk.1 h.un.1.2 (Act.eval_wk.mp e) l
    | @o3b x A p =>
      have k := h.1.2.1
      have a : A ≠ .lit 5 false := by
        obtain ⟨B,b⟩ := Option.ne_none_iff_exists'.mp k
        have g' := g x B (by simpa only [MPT.concl,unOp_self] using b)
        simp only [URule.seq,MPT.concl,addRoot,if_true] at b
        split at b
        · rename_i C D _ c; cases c; cases b; exact clean_ne g'.2
        · cases b
      refine ⟨by simp [seen,a],?_⟩
      simp only [flag]
      refine or_congr_right (iff_of_false ?_ (by simp))
      rintro ⟨-,-,u,e,-,l⟩
      exact Act.absent h.un.wk.1 h.un.1.2 (Act.eval_wk.mp e) l
    | @o3c x A B p =>
      have a := clean_ne (g x (.disj A B) (by
        simp [MPT.concl,unOp,URule.seq,addRoot])).1
      simp [seen,flag,a]
    | @o3d x A B p =>
      have a := clean_ne (g x (.disj A B) (by
        simp [MPT.concl,unOp,URule.seq,addRoot])).2
      simp [seen,flag,a]
    | @exch a b x y k n =>
      have ba : b ≠ a := by rintro rfl; have := h.1.2; simp [MPT.concl,addRoot] at this
      have g₁ := g b (.lit k true) (by simp [MPT.concl,addRoot,ba])
      have xy : x ≠ y := h.wk.wk.1.1
      have g₂ := ((g.wk h).wk h.wk) y (.lit n true) (by simp [dax,MPT.concl,axOp,xy.symm])
      have k5 : k ≠ 5 := fun f => absurd (g₁ f) (by simp)
      have n5 : n ≠ 5 := fun f => absurd (g₂ f) (by simp)
      simp [seen,flag,dax,k5,n5]
    | @o2a x A p =>
      have gp := (g.un closed h).wk h.un
      obtain ⟨B,b,c,-⟩ := ctr_seq_ne_none h.1.2.1
      obtain rfl : A = B := by simpa [MPT.concl,addRoot] using b
      obtain ⟨τ,a,e,-⟩ := drop_equiv h.un.wk (only_copy (.inl ⟨rfl,rfl⟩) h).1
      rw [e,flag_addr a,seen_addr]
      refine ⟨⟨fun k => k.elim id ?_,.inl⟩,by simp [flag]⟩
      rintro rfl
      exact seen_of h.un.wk gp m (z := 3::x) (by simpa [MPT.concl,addRoot] using c)
    | @o2b x A p =>
      have gp := (g.un closed h).wk h.un
      obtain ⟨B,c,b,-⟩ := ctr_seq_ne_none h.1.2.1
      obtain rfl : A = B := by simpa [MPT.concl,addRoot] using b
      obtain ⟨τ,a,e,-⟩ := drop_equiv h.un.wk (only_copy (.inr ⟨rfl,rfl⟩) h).1
      rw [e,flag_addr a,seen_addr]
      refine ⟨⟨fun k => k.elim id ?_,.inl⟩,by simp [flag]⟩
      rintro rfl
      exact seen_of h.un.wk gp m (z := 2::x) (by simpa [MPT.concl,addRoot] using c)
  rot {p q} e h h' g m := by
    refine eq_iff.mpr ⟨(inv Good).rot e h h' g m,fun al => ?_⟩
    have nc : ∀ A B, ¬ Good (.conj A B) := by simp [Good]
    cases e with
    | mixL | mixR | ma00 | ma01 | ma10 | ma11 | mixComm | mixAssoc => simp [mMixes] at m
    | andL | andR | aa00 | aa01 | aa10 | aa11 => exact (no_conj nc h g).elim
    | uu i _ =>
      refine ⟨Iff.rfl,?_⟩
      simp only [flag,seen,both_un i,both_un i.symm]; tauto
    | ctrComm =>
      refine ⟨(seen_addr _ _).symm,?_⟩
      simp only [flag,flag_addr (comm_spec h).1]; simp
    | ctrAssoc =>
      refine ⟨(seen_addr _ _).symm,?_⟩
      simp only [flag,flag_addr (assoc_spec h).1]; simp

def goodB : Formula → Bool
  | .lit n b => n != 5 || !b
  | .disj (.lit n _) (.lit m _) => n != 5 && m != 5
  | _ => false

lemma good_ofB (A : Formula) (h : goodB A = true) : Good A := by
  unfold goodB at h
  split at h
  · rename_i n b; intro e; subst e; simpa using h
  · simpa [Good,Clean] using h
  · cases h

theorem wun_or2_needed : Needed FreePresents mixless s_wun_or2 := by
  obtain ⟨ha,hb,i⟩ := Check.same_spec (n := 9) (a := un .or₂ [4] (wk [5] (l 5) (ax [0,4] [1,4] 1)))
    (b := wk [5] (l 5) (un .or₂ [4] (ax [0,4] [1,4] 1))) (by decide +kernel)
  refine needed_one (n := .wun_or2) invariant closed ha hb rfl rfl
    (in_of good_ofB (by decide +kernel)) i ?_
  intro e
  have k := (eq_iff.mp e).2 ⟨_,⟨_,Act.eval_wk.mpr (.inr rfl),True,?_,rfl⟩,[4],mem_unS_self.mpr trivial⟩
  · have := k.2.mpr (.inr ⟨rfl,id,_,.inr rfl,by simp,by simp⟩)
    rcases this with h | ⟨-,h,-⟩
    · exact h
    · exact h (.inr rfl)
  · simp [change,on₀,i₀,i₁]

end PWS.LKStar.Syn.Need.OrWeak
