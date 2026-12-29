import ProofsWithoutSyntax.LKStarG11UnitKeep

/-! # G11-b: the exchange schemes and the values

The exchange keeps the values in two cases. If a conjunction needs both conjuncts and the weakened
conjunct has value false, the whole copy has value false. If one conjunct is enough and weakened
formulas have value false, only the union of the leaves above `x` counts, and the exchange keeps
it. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {p q t u h ρ ρ' : FPT} {x y z a b c : Addr} {A B C D : Formula} {Γ : ASeq} {r : URule}
  {s : Bool} {S : Set Addr}

namespace Val

variable {v : Vl} {G : Formula → Prop}

/-- Readdressing inside an upward closed set changes no value outside it. -/
theorem ev_moved {σ : Addr → Addr} (up : ∀ y ∈ S, ∀ d : ℕ, d :: y ∈ S)
    (into : ∀ y ∈ S, σ y ∈ S) (fix : ∀ y, y ∉ S → σ y = y) (t : FPT)
    (out : ∀ y, t.Principals y → y ∉ S → ∀ d : ℕ, d :: y ∉ S) :
    ∀ z, z ∉ S → (ev v (t.readdress σ) z ↔ ev v t z) := by
  have key (y z : Addr) (hz : z ∉ S) : z = σ y ↔ z = y := by
    by_cases m : y ∈ S
    · exact ⟨fun e => (hz (e ▸ into y m)).elim,fun e => (hz (e ▸ m)).elim⟩
    · rw [fix y m]
  induction t with
  | star => exact fun _ _ => .rfl
  | mark _ t ih => exact ih out
  | one a | ax a b n | ident a b A =>
    intro z hz; simp only [FPT.readdress,ev,key _ z hz]
  | wk y A t ih =>
    intro z hz; simp only [FPT.readdress,ev,key _ z hz,ih out z hz,ne_eq]
  | mix t u it iu =>
    intro z hz
    exact or_congr (it (fun y m => out y (.inl m)) z hz) (iu (fun y m => out y (.inr m)) z hz)
  | un r y t ih =>
    intro z hz
    have I := ih fun y m => out y (.inr m)
    by_cases m : y ∈ S
    · have n (w : Addr) (hw : w ∈ S) : z ≠ w := fun e => hz (e ▸ hw)
      have i (w : Addr) (hw : w ∈ S) : z ∉ Inputs r w := fun i => by
        obtain ⟨d,-,rfl⟩ := mem_inputs.mp i; exact hz (up _ hw d)
      change ev v (.un r (σ y) _) z ↔ _
      rw [ev_un_of (n _ (into y m)) (i _ (into y m)),ev_un_of (n _ m) (i _ m)]; exact I z hz
    · have c := out y (.inl rfl) m
      change ev v (.un r (σ y) _) z ↔ _
      rw [fix y m]
      by_cases n : z = y
      · subst n; rw [ev_un_self,ev_un_self]; exact rv_congr fun d _ => I _ (c d)
      by_cases i : z ∈ Inputs r y
      · exact iff_of_false (ev_un_input i) (ev_un_input i)
      · rw [ev_un_of n i,ev_un_of n i]; exact I z hz
  | and y t u it iu =>
    intro z hz
    have I := it fun y m => out y (.inr (.inl m))
    have J := iu fun y m => out y (.inr (.inr m))
    change ev v (.and (σ y) _ _) z ↔ _
    by_cases m : y ∈ S
    · have n (w : Addr) (hw : w ∈ S) : z ≠ w := fun e => hz (e ▸ hw)
      rw [ev_and_of (n _ (into y m)) (n _ (up _ (into y m) 0)) (n _ (up _ (into y m) 1)),
        ev_and_of (n _ m) (n _ (up _ m 0)) (n _ (up _ m 1))]
      exact or_congr (I z hz) (J z hz)
    · have c := out y (.inl rfl) m
      rw [fix y m]
      by_cases n : z = y
      · subst n; rw [ev_and_self,ev_and_self]; exact op_congr (I _ (c 0)) (J _ (c 1))
      by_cases n₀ : z = 0::y
      · subst n₀; simp [ev]
      by_cases n₁ : z = 1::y
      · subst n₁; simp [ev]
      rw [ev_and_of n n₀ n₁,ev_and_of n n₀ n₁]; exact or_congr (I z hz) (J z hz)

/-! ## Leaves -/

/-- The counting axiom ends. -/
def ends (v : Vl) : FPT → Addr → Prop
  | .one a, l => l = a ∧ v.T
  | .ax a c n, l => (l = a ∧ v.L n false) ∨ (l = c ∧ v.L n true)
  | .ident a c A, l => (l = a ∧ v.s A) ∨ (l = c ∧ v.s A.dual)
  | .un _ _ t, l | .wk _ _ t, l | .mark _ t, l => ends v t l
  | .and _ p q, l | .mix p q, l => ends v p l ∨ ends v q l
  | .star, _ => False

/-- One conjunct is enough, and no weakened formula counts. -/
structure Loose (v : Vl) : Prop where
  one : v.both = false
  none : ∀ n b, ¬ v.W n b

lemma Loose.op (k : Loose v) {P Q : Prop} : v.op P Q ↔ P ∨ Q := by simp [Vl.op,k.one]

lemma Loose.w (k : Loose v) (A : Formula) : ¬ v.w A := by
  induction A with
  | lit => exact k.none _ _
  | top | bot => exact id
  | conj _ _ i j => exact fun h => (k.op.mp h).elim i j
  | disj _ _ i j => exact fun h => h.elim i j

lemma ends_of (k : Loose v) (e : ev v t z) : ∃ l, ends v t l ∧ z <:+ l := by
  induction t generalizing z with
  | one | ax | ident => exact ⟨z,e,List.suffix_refl _⟩
  | star => exact e.elim
  | mark _ _ i => exact i e
  | wk x A t i => exact e.elim (fun e => (k.w _ e.2).elim) fun e => i e.2
  | mix p q i j =>
    rcases e with e | e
    · obtain ⟨l,a,b⟩ := i e; exact ⟨l,.inl a,b⟩
    · obtain ⟨l,a,b⟩ := j e; exact ⟨l,.inr a,b⟩
  | un r x t i =>
    have go {d : ℕ} (e : ev v t (d::x)) : ∃ l, ends v t l ∧ x <:+ l := by
      obtain ⟨l,a,b⟩ := i e; exact ⟨l,a,(List.suffix_cons _ _).trans b⟩
    rcases e with ⟨rfl,e⟩ | ⟨-,-,e⟩
    · cases r with
      | or₀ => exact e.elim go fun e => (k.w _ e).elim
      | or₁ => exact e.elim (fun e => (k.w _ e).elim) go
      | or₂ | ctr => exact e.elim go go
    · exact i e
  | and x p q i j =>
    rcases e with ⟨rfl,e⟩ | ⟨-,-,-,e⟩
    · rcases k.op.mp e with e | e
      · obtain ⟨l,a,b⟩ := i e; exact ⟨l,.inl a,(List.suffix_cons _ _).trans b⟩
      · obtain ⟨l,a,b⟩ := j e; exact ⟨l,.inr a,(List.suffix_cons _ _).trans b⟩
    · rcases e with e | e
      · obtain ⟨l,a,b⟩ := i e; exact ⟨l,.inl a,b⟩
      · obtain ⟨l,a,b⟩ := j e; exact ⟨l,.inr a,b⟩

lemma of_ends (k : Loose v) (w : t.WF) {l : Addr} (e : ends v t l) : ∃ z, ev v t z ∧ z <:+ l := by
  induction t with
  | one | ax | ident => exact ⟨l,e,List.suffix_refl _⟩
  | star => exact e.elim
  | mark _ _ i => exact i w.1 e
  | wk x A t i =>
    obtain ⟨z,a,b⟩ := i w.1 e
    exact ⟨z,(ev_wk_of (by rintro rfl; exact ev_live w.1 a w.2)).mpr a,b⟩
  | mix p q i j =>
    rcases e with e | e
    · obtain ⟨z,a,b⟩ := i w.1 e; exact ⟨z,.inl a,b⟩
    · obtain ⟨z,a,b⟩ := j w.2.1 e; exact ⟨z,.inr a,b⟩
  | un r x t i =>
    obtain ⟨z,a,b⟩ := i w.1 e
    by_cases m : z ∈ Inputs r x
    · have c : x <:+ z := by obtain ⟨d,-,rfl⟩ := mem_inputs.mp m; exact List.suffix_cons _ _
      refine ⟨x,ev_un_self.mpr ?_,c.trans b⟩
      cases r with
      | or₀ => obtain rfl := List.mem_singleton.mp m; exact .inl a
      | or₁ => obtain rfl := List.mem_singleton.mp m; exact .inr a
      | or₂ | ctr =>
        rcases List.mem_cons.mp m with rfl | m
        · exact .inl a
        · obtain rfl := List.mem_singleton.mp m; exact .inr a
    · exact ⟨z,(ev_un_of (by rintro rfl; exact ev_live w.1 a w.2.2) m).mpr a,b⟩
  | and x p q i j =>
    have go {z} (n : z ≠ x) (f : ev v p z ∨ ev v q z) (b : z <:+ l)
        (f₀ : z = 0::x → ev v p z) (f₁ : z = 1::x → ev v q z) :
        ∃ z, ev v (.and x p q) z ∧ z <:+ l := by
      by_cases n₀ : z = 0::x
      · subst n₀
        exact ⟨x,ev_and_self.mpr (k.op.mpr (.inl (f₀ rfl))),(List.suffix_cons _ _).trans b⟩
      by_cases n₁ : z = 1::x
      · subst n₁
        exact ⟨x,ev_and_self.mpr (k.op.mpr (.inr (f₁ rfl))),(List.suffix_cons _ _).trans b⟩
      exact ⟨z,(ev_and_of n n₀ n₁).mpr f,b⟩
    rcases e with e | e
    · obtain ⟨z,a,b⟩ := i w.1 e
      refine go (by rintro rfl; exact ev_live w.1 a w.2.2.2.2.1) (.inl a) b (fun _ => a) ?_
      rintro rfl
      exact ((w.2.2.2.2.2.2 (1::x)).elim (ev_live w.1 a) w.2.2.2.1).elim
    · obtain ⟨z,a,b⟩ := j w.2.1 e
      refine go (by rintro rfl; exact ev_live w.2.1 a w.2.2.2.2.2.1) (.inr a) b ?_ (fun _ => a)
      rintro rfl
      exact ((w.2.2.2.2.2.2 (0::x)).elim w.2.2.1 (ev_live w.2.1 a)).elim

/-- A root counts exactly when a counting axiom end lies above it. -/
theorem ev_iff_ends (k : Loose v) (g : FGood t) (n : t.concl z ≠ none) :
    ev v t z ↔ ∃ l, ends v t l ∧ z <:+ l := by
  refine ⟨ends_of k,fun ⟨l,e,b⟩ => ?_⟩
  obtain ⟨w,a,c⟩ := of_ends k g.1 e
  have m := ev_live g.1 a
  have : z = w := (List.suffix_or_suffix_of_suffix b c).elim (g.2 z w n m)
    fun s => (g.2 w z m n s).symm
  exact this ▸ a

lemma ends_readdress {σ : Addr → Addr} {l : Addr} :
    ends v (t.readdress σ) l ↔ ∃ m, σ m = l ∧ ends v t m := by
  induction t with
  | one a =>
    simp only [FPT.readdress,ends]
    constructor
    · rintro ⟨rfl,e⟩; exact ⟨a,rfl,rfl,e⟩
    · rintro ⟨m,rfl,rfl,e⟩; exact ⟨rfl,e⟩
  | ax | ident =>
    simp only [FPT.readdress,ends]
    constructor
    · rintro (⟨rfl,e⟩ | ⟨rfl,e⟩)
      exacts [⟨_,rfl,.inl ⟨rfl,e⟩⟩,⟨_,rfl,.inr ⟨rfl,e⟩⟩]
    · rintro ⟨m,rfl,(⟨rfl,e⟩ | ⟨rfl,e⟩)⟩
      exacts [.inl ⟨rfl,e⟩,.inr ⟨rfl,e⟩]
  | star => simp [FPT.readdress,ends]
  | un _ _ _ i | wk _ _ _ i | mark _ _ i => exact i
  | and _ _ _ i j | mix _ _ i j =>
    simp only [FPT.readdress,ends,i,j]
    constructor
    · rintro (⟨m,e,f⟩ | ⟨m,e,f⟩)
      exacts [⟨m,e,.inl f⟩,⟨m,e,.inr f⟩]
    · rintro ⟨m,e,f | f⟩
      exacts [.inl ⟨m,e,f⟩,.inr ⟨m,e,f⟩]

/-! ## The exchange -/

lemma twin_self : ev v (Raw.twin s x A ρ ρ' h) x ↔
    ((if s then v.op (v.w A) (ev v ρ' (1::2::x) ∨ ev v h (1::2::x))
      else v.op (ev v h (0::2::x) ∨ ev v ρ' (0::2::x)) (v.w A)) ∨
    (ev v ρ (3::x) ∨ (if s then v.op (v.w A) (ev v h (1::3::x))
      else v.op (ev v h (0::3::x)) (v.w A)))) := by
  cases s
  · have e₁ : ev v (.and (2::x) (.and (3::x) h (.wk (1::3::x) A ρ')) (.wk (1::2::x) A ρ)) (2::x) ↔
        v.op (ev v h (0::2::x) ∨ ev v ρ' (0::2::x)) (v.w A) := by
      rw [ev_and_self,ev_and_of (by simp) (by simp) (by simp),ev_wk_self,ev_wk_of (by simp)]
    have e₂ : ev v (.and (2::x) (.and (3::x) h (.wk (1::3::x) A ρ')) (.wk (1::2::x) A ρ)) (3::x) ↔
        (v.op (ev v h (0::3::x)) (v.w A) ∨ ev v ρ (3::x)) := by
      rw [ev_and_of (by simp) (by simp) (by simp),ev_and_self,ev_wk_self,ev_wk_of (by simp)]
    refine (ev_un_self (r := .ctr)).trans ((or_congr e₁ e₂).trans ?_)
    simp only [Bool.false_eq_true,if_false]
    tauto
  · have e₁ : ev v (.and (2::x) (.wk (0::2::x) A ρ) (.and (3::x) (.wk (0::3::x) A ρ') h)) (2::x) ↔
        v.op (v.w A) (ev v ρ' (1::2::x) ∨ ev v h (1::2::x)) := by
      rw [ev_and_self,ev_and_of (by simp) (by simp) (by simp),ev_wk_self,ev_wk_of (by simp)]
    have e₂ : ev v (.and (2::x) (.wk (0::2::x) A ρ) (.and (3::x) (.wk (0::3::x) A ρ') h)) (3::x) ↔
        (ev v ρ (3::x) ∨ v.op (v.w A) (ev v h (1::3::x))) := by
      rw [ev_and_of (by simp) (by simp) (by simp),ev_and_self,ev_wk_self,ev_wk_of (by simp)]
    refine (ev_un_self (r := .ctr)).trans ((or_congr e₁ e₂).trans ?_)
    simp only [if_true]

lemma twin_out (n : ¬ x <:+ z) : ev v (Raw.twin s x A ρ ρ' h) z ↔
    (ev v ρ z ∨ ev v ρ' z ∨ ev v h z) := by
  have ne (l : Addr) : z ≠ l ++ x := by rintro rfl; exact n (List.suffix_append l x)
  have n0 : z ≠ x := ne []
  have n1 (i : ℕ) : z ≠ i :: x := ne [i]
  have n2 (i j : ℕ) : z ≠ i :: j :: x := ne [i, j]
  have i : z ∉ Inputs .ctr x := by
    intro i; obtain ⟨d,-,e⟩ := mem_inputs.mp i; exact n1 d e
  cases s
  · refine (ev_un_of n0 i).trans ?_
    refine (ev_and_of (n1 _) (n2 _ _) (n2 _ _)).trans ?_
    refine (or_congr (ev_and_of (n1 _) (n2 _ _) (n2 _ _)) (ev_wk_of (n2 _ _))).trans ?_
    rw [ev_wk_of (n2 _ _)]; tauto
  · refine (ev_un_of n0 i).trans ?_
    refine (ev_and_of (n1 _) (n2 _ _) (n2 _ _)).trans ?_
    refine (or_congr (ev_wk_of (n2 _ _)) (ev_and_of (n1 _) (n2 _ _) (n2 _ _))).trans ?_
    rw [ev_wk_of (n2 _ _)]

theorem ev_swap (g : FGood (Raw.twin s x A ρ ρ' h))
    (g' : FGood (Raw.twin s x A ρ ρ' (h.readdress (Raw.swap a b))))
    (l2 : h.concl (Raw.live s :: 2 :: x) ≠ none)
    (ha : Raw.live s :: 2 :: x <:+ a) (hb : Raw.live s :: 3 :: x <:+ b)
    (k : Loose v ∨ (v.both = true ∧ ¬ v.w A)) :
    ev v (Raw.twin s x A ρ ρ' h) = ev v (Raw.twin s x A ρ ρ' (h.readdress (Raw.swap a b))) := by
  let S : Set Addr := {w | Raw.live s :: 2 :: x <:+ w ∨ Raw.live s :: 3 :: x <:+ w}
  obtain ⟨gh,l3,-⟩ := Raw.FGood.dead_parts (Raw.FGood.dead_parts g.un).1
  have m₁ := Raw.FGood.dead_parts g'.un
  obtain ⟨gh',l3',-⟩ := Raw.FGood.dead_parts m₁.1
  have up : ∀ y ∈ S, ∀ d : ℕ, d :: y ∈ S := fun y m d =>
    m.imp (fun k => k.trans (List.suffix_cons _ _)) (fun k => k.trans (List.suffix_cons _ _))
  have into : ∀ y ∈ S, Raw.swap a b y ∈ S := by
    intro y m
    unfold Raw.swap
    split_ifs
    · exact .inr hb
    · exact .inl ha
    · exact m
  have fix : ∀ y, y ∉ S → Raw.swap a b y = y := fun y n =>
    Raw.swap_of_ne (by rintro rfl; exact n (.inl ha)) (by rintro rfl; exact n (.inr hb))
  have base (e : ℕ) (l : h.concl (Raw.live s :: e :: x) ≠ none) : ¬ h.Principals (e :: x) := by
    intro p
    have := gh.eq_of_occurs l (FPT.occurs_of_principals p) (List.suffix_cons _ _)
    simp at this
  have out : ∀ y, h.Principals y → y ∉ S → ∀ d : ℕ, d :: y ∉ S := by
    rintro y p n d (k | k)
    · rcases List.suffix_cons_iff.mp k with e | e
      · obtain ⟨-,rfl⟩ := List.cons.inj e; exact base 2 l2 p
      · exact n (.inl e)
    · rcases List.suffix_cons_iff.mp k with e | e
      · obtain ⟨-,rfl⟩ := List.cons.inj e; exact base 3 l3 p
      · exact n (.inr e)
  funext z; apply propext
  by_cases n : z = x
  · subst n
    rw [twin_self,twin_self]
    rcases k with k | ⟨k,na⟩
    · have R3 : ∀ t : FPT, FGood t → t.concl (Raw.live s::3::z) ≠ none →
          (ev v t (Raw.live s::3::z) ↔ ∃ l, ends v t l ∧ Raw.live s::3::z <:+ l) :=
        fun t g n => ev_iff_ends k g n
      -- the second copy also is a root after the exchange, or its value was not used
      have l2' : (h.readdress (Raw.swap a b)).concl (Raw.live s::2::z) ≠ none ∨
          ρ'.concl (Raw.live s::2::z) ≠ none := by
        have := m₁.2.1
        cases s
        · change (FPT.and (3::z) _ (.wk (1::3::z) A ρ')).concl (0::2::z) ≠ none at this
          rw [and_concl_of_ne (by simp) (by simp) (by simp)] at this
          simp only [FPT.concl,addRoot] at this
          by_contra c; push Not at c
          exact this (by simp only [Raw.live,Bool.false_eq_true,if_false,if_true] at c; simp [c.1,c.2])
        · change (FPT.and (3::z) (.wk (0::3::z) A ρ') _).concl (1::2::z) ≠ none at this
          rw [and_concl_of_ne (by simp) (by simp) (by simp)] at this
          simp only [FPT.concl,addRoot] at this
          by_contra c; push Not at c
          exact this (by simp only [Raw.live,Bool.false_eq_true,if_false,if_true] at c; simp [c.1,c.2])
      have r2 : ρ'.concl (Raw.live s::2::z) = none := by
        have w := (Raw.FGood.dead_parts g.un).1.1
        cases s
        · have := (w.2.2.2.2.2.2 (0::2::z)).resolve_left l2
          simpa [FPT.concl,addRoot,Raw.live] using this
        · have := (w.2.2.2.2.2.2 (1::2::z)).resolve_right l2
          simpa [FPT.concl,addRoot,Raw.live] using this
      have l2'' := l2'.resolve_right (by simp [r2])
      have U : (ev v h (Raw.live s::2::z) ∨ ev v h (Raw.live s::3::z)) ↔
          (ev v (h.readdress (Raw.swap a b)) (Raw.live s::2::z) ∨
            ev v (h.readdress (Raw.swap a b)) (Raw.live s::3::z)) := by
        rw [ev_iff_ends k gh l2,ev_iff_ends k gh l3,ev_iff_ends k gh' l2'',ev_iff_ends k gh' l3']
        have join (t : FPT) : ((∃ l, ends v t l ∧ Raw.live s::2::z <:+ l) ∨
            (∃ l, ends v t l ∧ Raw.live s::3::z <:+ l)) ↔ ∃ l, ends v t l ∧ l ∈ S := by
          constructor
          · rintro (⟨l,e,m⟩ | ⟨l,e,m⟩)
            exacts [⟨l,e,.inl m⟩,⟨l,e,.inr m⟩]
          · rintro ⟨l,e,m | m⟩
            exacts [.inl ⟨l,e,m⟩,.inr ⟨l,e,m⟩]
        rw [join,join]
        constructor
        · rintro ⟨l,e,m⟩
          exact ⟨_,ends_readdress.mpr ⟨l,rfl,e⟩,into l m⟩
        · rintro ⟨l,e,m⟩
          obtain ⟨m',rfl,e'⟩ := ends_readdress.mp e
          refine ⟨m',e',?_⟩
          have := into _ m
          rwa [Raw.swap_swap] at this
      cases s <;> simp only [Bool.false_eq_true,if_false,if_true,k.op,k.w A,Raw.live] at U ⊢ <;>
        tauto
    · cases s <;> simp [Vl.op,k,na]
  by_cases c : x <:+ z
  · by_cases i : z ∈ Inputs .ctr x
    · exact iff_of_false (ev_un_input i) (ev_un_input i)
    · exact iff_of_false (fun e => ev_cone g c n i ((ev_un_of n i).mp e))
        fun e => ev_cone g' c n i ((ev_un_of n i).mp e)
  · rw [twin_out c,twin_out c,ev_moved up into fix h out z]
    rintro (e | e) <;> exact c ((List.suffix_append [Raw.live s, _] x).trans e)

open PWS.LKStar.Units.Structural.Syn

/-- The exchange scheme keeps the values for the formulas in `G`. -/
def SwapOK (v : Vl) (G : Formula → Prop) (s : Bool) : Prop :=
  Loose v ∨ (v.both = true ∧ ∀ A B, G (Raw.conjOf s A B) → ¬ v.w A)

lemma twin_in {A : Formula} (g : FGood (Raw.twin s x A ρ ρ' h))
    (i : In G (Raw.twin s x A ρ ρ' h).concl) : ∃ B, G (Raw.conjOf s A B) := by
  have w := g.1
  obtain ⟨F,h₂,h₃⟩ := fctr_seq_ne_none w.2.1
  have e : (Raw.twin s x A ρ ρ' h).concl x = some F := by
    simp only [Raw.twin,FPT.concl,unOp_self]; exact fctr_seq_eq h₂ h₃
  have o := i x F e
  cases s
  · obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp w.1.2.2.1
    refine ⟨B,?_⟩
    change (FPT.and (2::x) _ (.wk (1::2::x) A ρ)).concl (2::x) = some F at h₂
    simp only [FPT.concl,andOp_self,andSeq,andV] at h₂ hB
    rw [hB] at h₂
    simp [addRoot] at h₂
    subst h₂; exact o
  · obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp w.1.2.2.2.1
    refine ⟨B,?_⟩
    change (FPT.and (2::x) (.wk (0::2::x) A ρ) _).concl (2::x) = some F at h₂
    simp only [FPT.concl,andOp_self,andSeq,andV] at h₂ hB
    rw [hB] at h₂
    simp [addRoot] at h₂
    subst h₂; exact o

theorem keep_exchT (k : SwapOK v G true) : Keep v G r_exchT := by
  intro V θ hc f g g' i
  have m2 := (f 2 (by decide)).2
  have l : (θ 2).concl (1::2::V.addr 0) ≠ none := by
    have := m2.1 (⟨[1,2],0⟩,.var 2) (by simp [r_exchT])
    change (θ 2).concl (1::2::V.addr 0) = _ at this
    rw [this]; simp
  change FGood (Raw.twin true (V.addr 0) (V.form 0) (θ 0) (θ 1) (θ 2)) at g
  change FGood (Raw.twin true (V.addr 0) (V.form 0) (θ 0) (θ 1)
    ((θ 2).readdress (Raw.swap (V.addr 1) (V.addr 2)))) at g'
  obtain ⟨B,o⟩ := twin_in (s := true) g i
  exact ev_swap (s := true) g g' l (hc _ (.head _)) (hc _ (.tail _ (.head _)))
    (k.imp_right fun k => ⟨k.1,k.2 _ _ o⟩)

theorem keep_exchF (k : SwapOK v G false) : Keep v G r_exchF := by
  intro V θ hc f g g' i
  have m2 := (f 2 (by decide)).2
  have l : (θ 2).concl (0::2::V.addr 0) ≠ none := by
    have := m2.1 (⟨[0,2],0⟩,.var 2) (by simp [r_exchF])
    change (θ 2).concl (0::2::V.addr 0) = _ at this
    rw [this]; simp
  change FGood (Raw.twin false (V.addr 0) (V.form 0) (θ 0) (θ 1) (θ 2)) at g
  change FGood (Raw.twin false (V.addr 0) (V.form 0) (θ 0) (θ 1)
    ((θ 2).readdress (Raw.swap (V.addr 1) (V.addr 2)))) at g'
  obtain ⟨B,o⟩ := twin_in (s := false) g i
  exact ev_swap (s := false) g g' l (hc _ (.head _)) (hc _ (.tail _ (.head _)))
    (k.imp_right fun k => ⟨k.1,k.2 _ _ o⟩)

end Val

end PWS.LKStar.Units.Structural.Weak.Full
