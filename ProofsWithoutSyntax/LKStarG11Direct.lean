import ProofsWithoutSyntax.LKStarG11Models

/-! # Invariants read off a proof

The number of conjunctions, the order of two weakenings, and the position of one weakening beside
a disjunction or a conjunction. Each is an invariant on proofs whose formulas are simple enough. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn.Need.Direct

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open Act (l d) 
open Weak.WPT

variable {p q : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {n : Nm}

lemma away (i : Indep x y) (d : ℕ) : Indep y (d::x) := by
  refine ⟨fun h => ?_,fun h => i.1 ((List.suffix_cons d x).trans h)⟩
  rcases List.suffix_cons_iff.mp h with h | h
  · exact i.1 (h ▸ List.suffix_cons d x)
  · exact i.2 h

/-! ## Conjunctions -/

theorem ands : Invariant mAnds (fun _ => True) (· = .drop) where
  ctx C _ e h := by clear h; induction C <;> simp_all [Context.plug,mAnds]
  rule o e _ _ _ m m' _ := by
    cases e <;> first
      | (simp [mMixes] at m; done)
      | (simp [mMixes,K] at m'; done)
      | (exact (o rfl).elim)
      | (simp [K,dax,mAnds] <;> omega)
  rot e _ _ _ m := by
    cases e <;> first
      | (simp [mMixes] at m; done)
      | (simp [mAnds] <;> omega)

theorem drop_needed : Needed FreePresents mixless s_drop := by
  obtain ⟨ha,hb,i⟩ := Check.same_spec (n := 9) (a := Act.side (ax [1,0] [3] 1))
    (b := wk [0] (.conj (l 5) (l 1)) (wk [3] (d 1) (ax [1] [2] 0))) (by decide +kernel)
  exact needed_one (n := .drop) ands ⟨fun _ => ⟨trivial,trivial⟩,fun _ => ⟨trivial,trivial⟩⟩ ha hb
    rfl rfl (fun _ _ _ => trivial) i (by decide)

/-! ## Two weakenings -/

/-- The first weakening by one of two literals, counted from the axiom. -/
def special : Formula → Bool
  | .lit n b => !b && (n == 5 || n == 6)
  | _ => false

def first : MPT → Option Formula
  | .ax .. | .star | .mix .. | .and .. => none
  | .un _ _ p | .mark _ p => first p
  | .wk _ A p => (first p).or (if special A then some A else none)

def Lits : Formula → Prop
  | .lit n b => b = true → n ≠ 5 ∧ n ≠ 6
  | _ => False

lemma closed_lits : Closed Lits := ⟨fun h => h.elim,fun h => h.elim⟩

@[simp] lemma first_addr (σ : Addr → Addr) (p : MPT) : first (p.readdress σ) = first p := by
  induction p <;> simp [MPT.readdress, first, *]

lemma no_conj {G : Formula → Prop} (n : ∀ A B, ¬ G (.conj A B)) (h : MGood (.and x p q))
    (g : In G (MPT.and x p q).concl) : False := by
  have k := h.1.2.2.1
  have k' := h.1.2.2.2.1
  obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp k
  obtain ⟨B,e'⟩ := Option.ne_none_iff_exists'.mp k'
  exact n A B (g x _ (by simp [MPT.concl,andOp_self,andSeq,andV,e,e']))

lemma no_disj {G : Formula → Prop} (n : ∀ A B, ¬ G (.disj A B)) (h : MGood (.un r x p))
    (g : In G (MPT.un r x p).concl) : r = .ctr := by
  have k := h.1.2.1
  obtain ⟨C,e⟩ := Option.ne_none_iff_exists'.mp k
  have := g x C (by simp only [MPT.concl,unOp_self]; exact e)
  cases r with
  | ctr => rfl
  | or₀ B =>
    simp only [URule.seq] at e
    obtain ⟨A,-,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (n _ _ this).elim
  | or₁ B =>
    simp only [URule.seq] at e
    obtain ⟨A,-,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (n _ _ this).elim
  | or₂ =>
    simp only [URule.seq] at e
    split at e
    · cases e; exact (n _ _ this).elim
    · cases e

lemma un_away (n : z ≠ x) (a : z ≠ i₀ r::x) (b : z ≠ i₁ r::x) :
    (MPT.un r x p).concl z = p.concl z := by
  simp only [MPT.concl]
  exact unOp_of_ne _ _ n (by cases r <;> simp_all [URule.digits,i₀,i₁])

/-- A root with a literal that no axiom has comes from a weakening. -/
lemma first_of (h : MGood p) (g : In Lits p.concl) (m : mMixes p = 0) (e : p.concl z = some A)
    (s : special A = true) : first p ≠ none := by
  induction p generalizing z with
  | ax a b n =>
    exfalso
    have : ∀ k, special (.lit k true) = false := fun k => rfl
    have ab : a ≠ b := h.1
    have g' := g b (.lit n true) (by simp [MPT.concl,axOp,ab.symm]) rfl
    simp only [MPT.concl,axOp] at e
    split_ifs at e <;> cases e <;> simp [special] at s
    tauto
  | star => cases e
  | mix => simp [mMixes] at m
  | mark y p i => exact i h.mark g m e
  | wk y B p i =>
    by_cases k : z = y
    · subst k
      obtain rfl : B = A := by simpa [MPT.concl,addRoot] using e
      simp [first,s]
    · have := i h.wk (g.wk h) m (by simpa [MPT.concl,addRoot,k] using e)
      intro f
      simp only [first,Option.or_eq_none_iff] at f
      exact this f.1
  | un r y p i =>
    obtain rfl := no_disj (by simp [Lits]) h g
    obtain ⟨B,b,b',k⟩ := ctr_seq_ne_none h.1.2.1
    by_cases f : z = y
    · subst f
      have : B = A := by
        have e' : URule.ctr.seq z p.concl = some A := by simpa only [MPT.concl,unOp_self] using e
        rw [ctr_seq_eq b b' k] at e'; exact Option.some_injective _ e'
      exact i h.un (g.un closed_lits h) m (this ▸ b)
    · have a : z ≠ 2::y ∧ z ≠ 3::y := by
        constructor <;> rintro rfl <;> simp [MPT.concl,unOp,URule.digits] at e
      exact i h.un (g.un closed_lits h) m (by rwa [un_away (r := .ctr) f a.1 a.2] at e)
  | and y p q => exact (no_conj (by simp [Lits]) h g).elim

lemma or_drop {a : Option Formula} (h : special A = true → a ≠ none) :
    a.or (if special A then some A else none) = a := by
  by_cases s : special A = true
  · cases a <;> simp_all
  · simp [s]

theorem order : Invariant first Lits (· = .ww) where
  ctx C _ e h := by clear h; induction C <;> simp_all [Context.plug,first]
  rule {n p q} o e h h' g m m' _ := by
    have nc : ∀ A B, ¬ Lits (.conj A B) := by simp [Lits]
    have nd : ∀ A B, ¬ Lits (.disj A B) := by simp [Lits]
    cases e with
    | ww => exact (o rfl).elim
    | wmixL | wmixR | m2mixL | m2mixR | absorb => simp [mMixes] at m
    | o4 => simp [mMixes] at m'
    | exchange => exact (nc _ _ (g _ _ (if_pos rfl))).elim
    | swap | drop | wandL | wandR | m1R | m1L | m6R | m6L => exact (no_conj nc h g).elim
    | m2and | m2andL | m2andR => exact (no_conj nc h.mark g).elim
    | wun_or0 | wun_or1 | wun_or2 | wun_ctr | m2comm | m2idem | m2wk | m2un_or0 | m2un_or1
    | m2un_or2 | m2un_ctr | m2side_or0 | m2side_or1 | m2side_or2 | m2side_ctr | flip => rfl
    | o3a | o3b | o3c | o3d => cases no_disj nd h g
    | m3 => rfl
    | @exch a b x y k n =>
      have g₁ : Lits (.lit k true) := g b _ (by
        have : b ≠ a := by
          rintro rfl; have := h.1.2; simp [MPT.concl,addRoot] at this
        simp [MPT.concl,addRoot,this])
      have g₂ : Lits (.lit n true) := by
        have e : (dax x y n).concl y = some (.lit n true) := by
          have xy : x ≠ y := h.wk.wk.1.1
          simp [dax,MPT.concl,axOp,xy.symm]
        exact g.wk h |>.wk h.wk |> fun g => g y _ e
      have a₁ := g₁ rfl
      have a₂ := g₂ rfl
      simp [first,special,dax,a₁,a₂]
    | @o2a x A p =>
      have gp := (g.un closed_lits h).wk h.un
      obtain ⟨B,b,c,-⟩ := ctr_seq_ne_none h.1.2.1
      obtain rfl : A = B := by simpa [MPT.concl,addRoot] using b
      simp only [first,first_addr]
      exact or_drop fun s => first_of h.un.wk gp m (z := 3::x)
        (by simpa [MPT.concl,addRoot] using c) s
    | @o2b x A p =>
      have gp := (g.un closed_lits h).wk h.un
      obtain ⟨B,c,b,-⟩ := ctr_seq_ne_none h.1.2.1
      obtain rfl : A = B := by simpa [MPT.concl,addRoot] using b
      simp only [first,first_addr]
      exact or_drop fun s => first_of h.un.wk gp m (z := 2::x)
        (by simpa [MPT.concl,addRoot] using c) s
  rot e h _ g m := by
    have nc : ∀ A B, ¬ Lits (.conj A B) := by simp [Lits]
    cases e with
    | mixL | mixR | ma00 | ma01 | ma10 | ma11 | mixComm | mixAssoc => simp [mMixes] at m
    | uu => rfl
    | ctrComm | ctrAssoc => simp [first]
    | andL | andR | aa00 | aa01 | aa10 | aa11 => exact (no_conj nc h g).elim

/-- Every root satisfies a decidable property. -/
def allRoots (f : Formula → Bool) (a : Weak.WPT) : Bool :=
  (Check.keys (embed a)).all fun z => (a.concl z).all f

lemma in_of {f : Formula → Bool} {G : Formula → Prop} (k : ∀ A, f A = true → G A) {a : Weak.WPT}
    (h : allRoots f a = true) : In G a.concl := by
  intro z A e
  have m : z ∈ Check.keys (embed a) := Check.mem_keys (by rw [embed_concl,e]; simp)
  have := List.all_eq_true.mp h z m
  rw [e] at this
  exact k A (by simpa using this)

theorem ww_needed : Needed FreePresents mixless s_ww := by
  obtain ⟨ha,hb,i⟩ := Check.same_spec (n := 9) (a := wk [4] (l 5) (wk [5] (l 6) (ax [1] [2] 0)))
    (b := wk [5] (l 6) (wk [4] (l 5) (ax [1] [2] 0))) (by decide +kernel)
  refine needed_one (n := .ww) order closed_lits ha hb rfl rfl
    (in_of (f := fun A => match A with | .lit n b => !b || (n != 5 && n != 6) | _ => false)
      ?_ (by decide +kernel)) i (by decide)
  intro A h
  cases A with
  | lit n b => intro e; subst e; simpa using h
  | _ => cases h

/-! ## A weakening beside a conjunction -/

/-- Negative literals only, apart from the root at `i`, and the literal `5` is among them. -/
def Pure (Γ : ASeq) (i : Addr) : Prop :=
  (∃ z, z ≠ i ∧ Γ z = some (.lit 5 false)) ∧ ∀ z A, z ≠ i → Γ z = some A → ∃ n, A = .lit n false

/-- A conjunction whose premise on one side (`true` for the left) is pure. -/
def Has (s : Bool) : MPT → Prop
  | .ax .. | .star => False
  | .un _ _ p | .wk _ _ p | .mark _ p => Has s p
  | .mix p q => Has s p ∨ Has s q
  | .and x p q => Has s p ∨ Has s q ∨ if s then Pure p.concl (0::x) else Pure q.concl (1::x)

/-- Literals and conjunctions of positive literals. -/
def Pos : Formula → Prop
  | .lit _ _ => True
  | .conj (.lit _ true) (.lit _ true) => True
  | _ => False

lemma closed_pos : Closed Pos := by
  constructor
  · intro A B h
    unfold Pos at h
    split at h <;> simp_all [Pos]
  · intro A B h; exact h.elim

lemma conj_pos (h : Pos (.conj A B)) : (∃ n, A = .lit n true) ∧ ∃ n, B = .lit n true := by
  unfold Pos at h
  split at h <;> simp_all

/-- A premise has a root that is not a negative literal. -/
lemma nonneg (h : p.WF) (s : p.StarFree) : ∃ z A, p.concl z = some A ∧ ∀ n, A ≠ .lit n false := by
  induction p with
  | ax a b n =>
    have ab : a ≠ b := h
    exact ⟨b,_,by simp [MPT.concl,axOp,ab.symm]; rfl,by simp⟩
  | star => exact s.elim
  | mark x p i => exact i h.1 s
  | wk x A p i =>
    obtain ⟨z,B,e,k⟩ := i h.1 s
    have : z ≠ x := by rintro rfl; rw [h.2] at e; cases e
    exact ⟨z,B,by simpa [MPT.concl,addRoot,this] using e,k⟩
  | mix p q i j =>
    obtain ⟨z,B,e,k⟩ := i h.1 s.1
    exact ⟨z,B,by simp [MPT.concl,mixOp,e],k⟩
  | and x p q i j =>
    obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp h.2.2.1
    obtain ⟨B,e'⟩ := Option.ne_none_iff_exists'.mp h.2.2.2.1
    exact ⟨x,.conj A B,by simp [MPT.concl,andOp_self,andSeq,andV,e,e'],by simp⟩
  | un r x p i =>
    obtain ⟨z,B,e,k⟩ := i h.1 s
    obtain ⟨C,c⟩ := Option.ne_none_iff_exists'.mp h.2.1
    have cx : (MPT.un r x p).concl x = some C := by simpa only [MPT.concl,unOp_self] using c
    by_cases a : z = i₀ r::x ∨ z = i₁ r::x
    · refine ⟨x,C,cx,?_⟩
      cases r with
      | or₀ D =>
        simp only [URule.seq] at c
        obtain ⟨A,-,rfl⟩ := Option.map_eq_some_iff.mp c
        simp
      | or₁ D =>
        simp only [URule.seq] at c
        obtain ⟨A,-,rfl⟩ := Option.map_eq_some_iff.mp c
        simp
      | or₂ =>
        simp only [URule.seq] at c
        split at c <;> cases c
        simp
      | ctr =>
        obtain ⟨D,d,d',l⟩ := ctr_seq_ne_none h.2.1
        rw [ctr_seq_eq d d' l] at c
        obtain rfl := Option.some_injective _ c
        obtain rfl : B = D := by
          rcases a with rfl | rfl
          · exact Option.some_injective _ (e.symm.trans d)
          · exact Option.some_injective _ (e.symm.trans d')
        exact k
    · push Not at a
      have n : z ≠ x := by rintro rfl; rw [h.2.2] at e; cases e
      exact ⟨z,B,by rw [un_away n a.1 a.2]; exact e,k⟩

lemma not_pure {Γ : ASeq} {i : Addr} (n : z ≠ i) (e : Γ z = some A) (k : ∀ n, A ≠ .lit n false) :
    ¬ Pure Γ i := fun h => by
  obtain ⟨m,f⟩ := h.2 z A n e; exact k m f

/-- A premise with a weakened conjunct is not pure. -/
lemma not_pure_wk (h : p.WF) (s : p.StarFree) (n : p.concl x = none) :
    ¬ Pure (MPT.wk x A p).concl x := by
  obtain ⟨z,B,e,k⟩ := nonneg h s
  have : z ≠ x := by rintro rfl; rw [n] at e; cases e
  exact not_pure this (by simpa [MPT.concl,addRoot,this] using e) k

lemma pure_readdress {τ : Addr ≃ Addr} (d : Respects τ p) :
    Pure (p.readdress τ).concl (τ x) ↔ Pure p.concl x := by
  have cc (z) : (p.readdress τ).concl (τ z) = p.concl z := by
    rw [concl_readdress _ _ d,Equiv.symm_apply_apply]
  constructor
  · rintro ⟨⟨z,n,e⟩,k⟩
    obtain ⟨z,rfl⟩ := τ.surjective z
    exact ⟨⟨z,fun f => n (f ▸ rfl),(cc z).symm.trans e⟩,fun w A n e =>
      k (τ w) A (fun f => n (τ.injective f)) ((cc w).trans e)⟩
  · rintro ⟨⟨z,n,e⟩,k⟩
    refine ⟨⟨τ z,fun f => n (τ.injective f),(cc z).trans e⟩,fun w A n e => ?_⟩
    obtain ⟨w,rfl⟩ := τ.surjective w
    exact k w A (fun f => n (f ▸ rfl)) ((cc w).symm.trans e)

lemma has_readdress {s : Bool} {τ : Addr ≃ Addr} (d : Respects τ p) :
    Has s (p.readdress τ) ↔ Has s p := by
  induction p with
  | ax | star => rfl
  | un r x p i => exact i fun y a => d y (.inr a)
  | wk x A p i => exact i fun y a => d y a
  | mark x p i => exact i fun y a => d y a
  | mix p q i j => exact or_congr (i fun y a => d y (.inl a)) (j fun y a => d y (.inr a))
  | and x p q i j =>
    have dx := d x (.inl rfl)
    refine or_congr (i fun y a => d y (.inr (.inl a))) (or_congr (j fun y a => d y (.inr (.inr a))) ?_)
    cases s
    · simpa [dx] using pure_readdress (x := 1::x) fun y a => d y (.inr (.inr a))
    · simpa [dx] using pure_readdress (x := 0::x) fun y a => d y (.inr (.inl a))

/-- A contraction away from the conjunct does not change purity. -/
lemma pure_ctr (h : MGood (.un .ctr y p)) {i : Addr} (n : Indep y i) :
    Pure (MPT.un .ctr y p).concl i ↔ Pure p.concl i := by
  obtain ⟨A,a,b,k⟩ := ctr_seq_ne_none h.1.2.1
  have cy : (MPT.un .ctr y p).concl y = some A := by
    simp only [MPT.concl,unOp_self]; exact ctr_seq_eq a b k
  have n₂ := (n.cons_ne 2)
  have n₃ := (n.cons_ne 3)
  have c₂ : (MPT.un .ctr y p).concl (2::y) = none := by simp [MPT.concl,unOp,URule.digits]
  have c₃ : (MPT.un .ctr y p).concl (3::y) = none := by simp [MPT.concl,unOp,URule.digits]
  have ny := h.1.2.2
  constructor
  · rintro ⟨⟨z,m,e⟩,l⟩
    refine ⟨?_,fun w B m e => ?_⟩
    · by_cases f : z = y
      · subst f
        rw [cy] at e; rw [e] at a
        exact ⟨2::z,n₂,a⟩
      · exact ⟨z,m,by rwa [un_away (r := .ctr) f (by rintro rfl; rw [show i₀ .ctr::y = 2::y from rfl,c₂] at e; cases e)
          (by rintro rfl; rw [show i₁ .ctr::y = 3::y from rfl,c₃] at e; cases e)] at e⟩
    · by_cases f₂ : w = 2::y
      · subst f₂; rw [a] at e; exact l y B n.ne (cy.trans e)
      by_cases f₃ : w = 3::y
      · subst f₃; rw [b] at e; exact l y B n.ne (cy.trans e)
      exact l w B m (by rwa [un_away (r := .ctr) (fun f => by rw [f,ny] at e; cases e) f₂ f₃])
  · rintro ⟨⟨z,m,e⟩,l⟩
    refine ⟨?_,fun w B m e => ?_⟩
    · by_cases f₂ : z = 2::y
      · subst f₂; rw [a] at e; exact ⟨y,n.ne,cy.trans e⟩
      by_cases f₃ : z = 3::y
      · subst f₃; rw [b] at e; exact ⟨y,n.ne,cy.trans e⟩
      exact ⟨z,m,by rwa [un_away (r := .ctr) (by rintro rfl; rw [ny] at e; cases e) f₂ f₃]⟩
    · by_cases f : w = y
      · subst f; rw [cy] at e; exact l (2::w) B n₂ (a.trans e)
      · exact l w B m (by rwa [un_away (r := .ctr) f (by rintro rfl; rw [show i₀ .ctr::y = 2::y from rfl,c₂] at e; cases e)
          (by rintro rfl; rw [show i₁ .ctr::y = 3::y from rfl,c₃] at e; cases e)] at e)

/-- The conjuncts of a conjunction in `Pos` are positive literals. -/
lemma inputs_pos (h : MGood (.and x p q)) (g : In Pos (MPT.and x p q).concl) :
    (∃ n, p.concl (0::x) = some (.lit n true)) ∧ ∃ n, q.concl (1::x) = some (.lit n true) := by
  obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
  obtain ⟨B,e'⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
  obtain ⟨⟨n,rfl⟩,m,rfl⟩ := conj_pos (g x (.conj A B) (by simp [MPT.concl,andOp_self,andSeq,andV,e,e']))
  exact ⟨⟨n,e⟩,m,e'⟩

lemma not_pure_and (h : MGood (.and y p q)) {i : Addr} (n : y ≠ i) :
    ¬ Pure (MPT.and y p q).concl i := by
  obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
  obtain ⟨B,e'⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
  exact not_pure (z := y) (A := .conj A B) n (by simp [MPT.concl,andOp_self,andSeq,andV,e,e']) (by simp)

theorem beside (s : Bool) : Invariant (Has s) Pos (· = if s then .wandL else .wandR) where
  ctx C c e h := by
    clear h; induction C with
    | hole => exact e
    | andL y C q i | andR y q C i =>
      simp only [Context.plug,Has,plug_concl C c,i]
    | _ => rename_i i; simp only [Context.plug,Has,i]
  rule {n p q} o e h h' g m m' sf := by
    apply propext
    have nd : ∀ A B, ¬ Pos (.disj A B) := by simp [Pos]
    have K' {x A B} {p q : MPT} (h : MGood (K x A B p q)) (sp : p.StarFree) (sq : q.StarFree) :
        Has s (K x A B p q) ↔ Has s p ∨ Has s q := by
      have a := not_pure_wk (A := A) h.and.1.wk.1 sp h.and.1.1.2
      have b := not_pure_wk (A := B) h.and.2.wk.1 sq h.and.2.1.2
      cases s <;> simp [K,Has,a,b]
    cases e with
    | wmixL | wmixR | m2mixL | m2mixR | absorb => simp [mMixes] at m
    | o4 => simp [mMixes] at m'
    | exchange =>
      have sf : _ ∧ _ := sf
      simp only [Has] 
      rw [K' h.wk sf.1 sf.2,K' h'.wk sf.1 sf.2]
    | swap =>
      have sf : _ ∧ _ := sf
      rw [K' h sf.1 sf.2,K' h' sf.2 sf.1]; exact or_comm
    | drop =>
      have sf : _ ∧ _ := sf
      rw [K' h sf.1 sf.2]; simp [Has,dax]
    | wandL =>
      cases s
      · rfl
      · exact (o rfl).elim
    | wandR =>
      cases s
      · exact (o rfl).elim
      · rfl
    | @o2a x A p =>
      obtain ⟨τ,a,e,-⟩ := drop_equiv h.un.wk (only_copy (.inl ⟨rfl,rfl⟩) h).1
      rw [e,has_readdress a]; rfl
    | @o2b x A p =>
      obtain ⟨τ,a,e,-⟩ := drop_equiv h.un.wk (only_copy (.inr ⟨rfl,rfl⟩) h).1
      rw [e,has_readdress a]; rfl
    | o3a | o3b | o3c | o3d => cases no_disj nd h g
    | _ => rfl
  rot {p q} e h h' g m := by
    apply propext
    have nd : ∀ A B, ¬ Pos (.disj A B) := by simp [Pos]
    cases e with
    | mixL | mixR | ma00 | ma01 | ma10 | ma11 | mixComm | mixAssoc => simp [mMixes] at m
    | uu => rfl
    | ctrComm k => exact (has_readdress (comm_spec h).1).symm
    | ctrAssoc k => exact (has_readdress (assoc_spec h).1).symm
    | @andL r x y P Q i _ =>
      obtain rfl := no_disj nd h.and.1 (g.andL closed_pos h)
      cases s
      · rfl
      · simp only [Has,if_true,pure_ctr h.and.1 (away i 0)]
    | @andR r x y P Q i _ =>
      obtain rfl := no_disj nd h.and.2 (g.andR closed_pos h)
      cases s
      · simp only [Has,pure_ctr h.and.2 (away i 1)]
      · rfl
    | @aa00 x y P Q R i k _ =>
      obtain ⟨⟨a,ha⟩,b,hb⟩ := inputs_pos h.and.1 (g.andL closed_pos h)
      obtain ⟨c,hc⟩ := (inputs_pos h g).1
      rw [Weak.Marked.and_concl_of_ne (i.cons_ne 0) (i.cons_ne_cons 0 0) (i.cons_ne_cons 0 1)] at hc
      have hx : P.concl (0::x) = some (.lit c true) := by
        obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp k
        rw [e] at hc ⊢; exact hc
      have n₁ : ∀ e, ¬ Pure P.concl (e::y) := fun e => not_pure (i.cons_ne_cons 0 e) hx (by simp)
      have n₂ : ∀ e, ¬ Pure P.concl (e::x) := fun e => not_pure (i.symm.cons_ne_cons 0 e) ha (by simp)
      have n₃ : ∀ e, ¬ Pure (MPT.and y P Q).concl (e::x) := fun e => not_pure_and h.and.1 (i.symm.ne_cons e)
      have n₄ := fun e => not_pure_and h'.and.1 (i.ne_cons e)
      cases s <;> simp only [Has, n₁, n₂, n₃, n₄, if_true, if_false, Bool.false_eq_true] <;> tauto
    | @aa01 x y P Q R i k _ =>
      obtain ⟨⟨a,ha⟩,b,hb⟩ := inputs_pos h.and.1 (g.andL closed_pos h)
      obtain ⟨c,hc⟩ := (inputs_pos h g).1
      rw [Weak.Marked.and_concl_of_ne (i.cons_ne 0) (i.cons_ne_cons 0 0) (i.cons_ne_cons 0 1)] at hc
      have hx : Q.concl (0::x) = some (.lit c true) := by
        have : P.concl (0::x) = none := (h.and.1.1.2.2.2.2.2.2 _).resolve_right k
        rwa [this] at hc
      have n₁ : ∀ e, ¬ Pure Q.concl (e::y) := fun e => not_pure (i.cons_ne_cons 0 e) hx (by simp)
      have n₂ : ∀ e, ¬ Pure Q.concl (e::x) := fun e => not_pure (i.symm.cons_ne_cons 1 e) hb (by simp)
      have n₃ : ∀ e, ¬ Pure (MPT.and y P Q).concl (e::x) := fun e => not_pure_and h.and.1 (i.symm.ne_cons e)
      have n₄ := fun e => not_pure_and h'.and.2 (i.ne_cons e)
      cases s <;> simp only [Has, n₁, n₂, n₃, n₄, if_true, if_false, Bool.false_eq_true] <;> tauto
    | @aa10 x y P Q R i k _ =>
      obtain ⟨⟨a,ha⟩,b,hb⟩ := inputs_pos h.and.2 (g.andR closed_pos h)
      obtain ⟨c,hc⟩ := (inputs_pos h g).2
      rw [Weak.Marked.and_concl_of_ne (i.cons_ne 1) (i.cons_ne_cons 1 0) (i.cons_ne_cons 1 1)] at hc
      have hx : P.concl (1::x) = some (.lit c true) := by
        obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp k
        rw [e] at hc ⊢; exact hc
      have n₁ : ∀ e, ¬ Pure P.concl (e::y) := fun e => not_pure (i.cons_ne_cons 1 e) hx (by simp)
      have n₂ : ∀ e, ¬ Pure P.concl (e::x) := fun e => not_pure (i.symm.cons_ne_cons 0 e) ha (by simp)
      have n₃ : ∀ e, ¬ Pure (MPT.and y P Q).concl (e::x) := fun e => not_pure_and h.and.2 (i.symm.ne_cons e)
      have n₄ := fun e => not_pure_and h'.and.1 (i.ne_cons e)
      cases s <;> simp only [Has, n₁, n₂, n₃, n₄, if_true, if_false, Bool.false_eq_true] <;> tauto
    | @aa11 x y P Q R i k _ =>
      obtain ⟨⟨a,ha⟩,b,hb⟩ := inputs_pos h.and.2 (g.andR closed_pos h)
      obtain ⟨c,hc⟩ := (inputs_pos h g).2
      rw [Weak.Marked.and_concl_of_ne (i.cons_ne 1) (i.cons_ne_cons 1 0) (i.cons_ne_cons 1 1)] at hc
      have hx : Q.concl (1::x) = some (.lit c true) := by
        have : P.concl (1::x) = none := (h.and.2.1.2.2.2.2.2.2 _).resolve_right k
        rwa [this] at hc
      have n₁ : ∀ e, ¬ Pure Q.concl (e::y) := fun e => not_pure (i.cons_ne_cons 1 e) hx (by simp)
      have n₂ : ∀ e, ¬ Pure Q.concl (e::x) := fun e => not_pure (i.symm.cons_ne_cons 1 e) hb (by simp)
      have n₃ : ∀ e, ¬ Pure (MPT.and y P Q).concl (e::x) := fun e => not_pure_and h.and.2 (i.symm.ne_cons e)
      have n₄ := fun e => not_pure_and h'.and.2 (i.ne_cons e)
      cases s <;> simp only [Has, n₁, n₂, n₃, n₄, if_true, if_false, Bool.false_eq_true] <;> tauto

def simpleB : Formula → Bool
  | .lit _ _ => true
  | .conj (.lit _ true) (.lit _ true) => true
  | _ => false

lemma pos_of (A : Formula) (h : simpleB A = true) : Pos A := by
  unfold simpleB at h
  split at h <;> simp_all [Pos]

theorem wandL_needed : Needed FreePresents mixless s_wandL := by
  obtain ⟨ha,hb,i⟩ := Check.same_spec (n := 9)
    (a := and [4] (wk [5] (l 5) (ax [6] [0,4] 1)) (ax [7] [1,4] 2))
    (b := wk [5] (l 5) (and [4] (ax [6] [0,4] 1) (ax [7] [1,4] 2))) (by decide +kernel)
  refine needed_one (n := .wandL) (beside true) closed_pos ha hb rfl rfl
    (in_of pos_of (by decide +kernel)) i ?_
  intro e
  have : Has true (embed (and [4] (wk [5] (l 5) (ax [6] [0,4] 1)) (ax [7] [1,4] 2))) := by
    refine .inr (.inr ⟨⟨[5],by decide,rfl⟩,fun z A n e => ?_⟩)
    simp only [embed,MPT.concl,addRoot,axOp] at e
    split_ifs at e <;> cases e
    · exact ⟨5,rfl⟩
    · exact ⟨1,rfl⟩
  rw [e] at this
  rcases this with h | h | ⟨⟨z,-,h⟩,-⟩
  · exact h
  · exact h
  · change axOp _ _ _ _ z = _ at h
    unfold axOp at h
    split_ifs at h <;> cases h

theorem wandR_needed : Needed FreePresents mixless s_wandR := by
  obtain ⟨ha,hb,i⟩ := Check.same_spec (n := 9)
    (a := and [4] (ax [7] [0,4] 2) (wk [5] (l 5) (ax [6] [1,4] 1)))
    (b := wk [5] (l 5) (and [4] (ax [7] [0,4] 2) (ax [6] [1,4] 1))) (by decide +kernel)
  refine needed_one (n := .wandR) (beside false) closed_pos ha hb rfl rfl
    (in_of pos_of (by decide +kernel)) i ?_
  intro e
  have : Has false (embed (and [4] (ax [7] [0,4] 2) (wk [5] (l 5) (ax [6] [1,4] 1)))) := by
    refine .inr (.inr ⟨⟨[5],by decide,rfl⟩,fun z A n e => ?_⟩)
    simp only [embed,MPT.concl,addRoot,axOp] at e
    split_ifs at e <;> cases e
    · exact ⟨5,rfl⟩
    · exact ⟨1,rfl⟩
  rw [e] at this
  rcases this with h | h | ⟨⟨z,-,h⟩,-⟩
  · exact h
  · exact h
  · change axOp _ _ _ _ z = _ at h
    unfold axOp at h
    split_ifs at h <;> cases h

end PWS.LKStar.Syn.Need.Direct
