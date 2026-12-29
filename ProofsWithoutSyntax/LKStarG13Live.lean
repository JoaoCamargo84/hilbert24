import ProofsWithoutSyntax.LKStarMIso

/-! # Roots that are live together

`Live t s` says that the links of the marked proof `t` have an admissible set whose ends lie on
exactly the roots in `s`. It is a recursion over the rules, defined for every proof, with marks
and with the empty proof. `live_iff` ties it to the accepted link sets that define the
combinatorial proof, and `Iso.live` shows that isomorphic proofs have the same live sets of
roots. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Size

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Graph

variable {ι : Type} {Γ : ASeq} {N : Drawing ι} {K J : Set ι} {t p q : MPT} {x y z : Addr}
  {A B : Formula} {r : URule} {f : t.Wire → ι} {g k : Graph ι} {s u v : Set Addr}

/-- The live roots after a rule with one premise. -/
def up (r : URule) (x : Addr) (u : Set Addr) : Set Addr :=
  {z | (z = x ∧ ∃ y ∈ Inputs r x, y ∈ u) ∨ (z ≠ x ∧ z ∉ Inputs r x ∧ z ∈ u)}

/-- The live roots after a conjunction rule. -/
def join (x : Addr) (u v : Set Addr) : Set Addr :=
  {z | (z = x ∧ 0::x ∈ u) ∨ (z ≠ x ∧ ((z ∈ u ∧ z ≠ 0::x) ∨ (z ∈ v ∧ z ≠ 1::x)))}

def Live : MPT → Set Addr → Prop
  | .ax a b _, s => s = ∅ ∨ s = {a,b}
  | .star, s => s = ∅
  | .mix p q, s => ∃ u v, Live p u ∧ Live q v ∧ s = u ∪ v
  | .wk _ _ p, s => Live p s
  | .mark x p, s => Live p s ∧ x ∉ s
  | .un r x p, s => ∃ u, Live p u ∧ s = up r x u
  | .and x p q, s => ∃ u v, Live p u ∧ Live q v ∧ (0::x ∈ u ↔ 1::x ∈ v) ∧ s = join x u v

/-- The roots at which the links in `K` end. -/
def act (N : Drawing ι) (K : Set ι) : Set Addr := {z | ∃ g, N z = some g ∧ (keep K g).Active}

lemma act_at (e : N z = some g) : z ∈ act N K ↔ (keep K g).Active :=
  ⟨fun ⟨_,a,b⟩ => Option.some.inj (e.symm.trans a) ▸ b,fun a => ⟨g,e,a⟩⟩

lemma act_none (e : N z = none) : z ∉ act N K := by
  rintro ⟨g,a,-⟩; simp [e] at a

lemma act_root (w : t.WF) (m : z ∈ act (lax t f) K) : t.concl z ≠ none := by
  intro e
  exact act_none ((lax_none w).mpr e) m

lemma act_un (h : MGood (.un r x t)) :
    act (lax (.un r x t) f) K = up r x (act (lax t f) K) := by
  ext z
  simp only [up,Set.mem_ofPred_eq]
  by_cases n : z = x
  · subst n
    simp only [true_and,ne_eq,not_true_eq_false,false_and,or_false]
    cases r with
    | or₀ B =>
      obtain ⟨_,_,b⟩ := input_slot h f 0 (by simp [URule.digits])
      rw [act_at (or0_slot B b).2]
      simp [Inputs,URule.digits,act_at b.2]
    | or₁ A =>
      obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
      rw [act_at (or1_slot A b).2]
      simp [Inputs,URule.digits,act_at b.2]
    | or₂ =>
      obtain ⟨_,_,b⟩ := input_slot h f 0 (by simp [URule.digits])
      obtain ⟨_,_,c⟩ := input_slot h f 1 (by simp [URule.digits])
      rw [act_at (or2_slot b c).2]
      simp [Inputs,URule.digits,act_at b.2,act_at c.2]
    | ctr =>
      obtain ⟨_,_,_,b,c,w⟩ := split_ctr h f
      rw [act_at (ctr_slot b c w).2]
      simp [Inputs,URule.digits,act_at b.2,act_at c.2]
  simp only [n,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  by_cases m : z ∈ Inputs r x
  · simp only [m,not_true_eq_false,false_and,iff_false]
    exact act_none (by simp only [lax]; exact unOp_input _ _ m)
  · simp only [m,not_false_eq_true,true_and]
    simp only [act,lax,Set.mem_ofPred_eq,unOp_of_ne _ _ n m]

lemma act_and {i : (MPT.and x p q).Wire → ι} (h : MGood (.and x p q))
    (e : 0::x ∈ act (lax p (i ∘ Sum.inl)) K ↔ 1::x ∈ act (lax q (i ∘ Sum.inr)) K) :
    act (lax (.and x p q) i) K =
      join x (act (lax p (i ∘ Sum.inl)) K) (act (lax q (i ∘ Sum.inr)) K) := by
  obtain ⟨_,_,a⟩ := slot_of h.and.1.1 (i ∘ Sum.inl) h.1.2.2.1
  obtain ⟨_,_,b⟩ := slot_of h.and.2.1 (i ∘ Sum.inr) h.1.2.2.2.1
  have c := and_main (i := i) a b
  have d := h.1.2.2.2.2.2.2
  ext z
  simp only [join,Set.mem_ofPred_eq]
  by_cases n : z = x
  · subst n
    rw [act_at a.2,act_at b.2] at e
    rw [act_at c.2,act_at a.2]
    simp [e]
  simp only [n,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  constructor
  · intro m
    obtain ⟨C,j,w⟩ := slot_of h.1 i (act_root h.1 m)
    have l := (act_at w.2).mp m
    rcases (and_side h n).mp w with ⟨w,k⟩ | ⟨w,k⟩
    · exact .inl ⟨(act_at w.2).mpr l,k⟩
    · exact .inr ⟨(act_at w.2).mpr l,k⟩
  · rintro (⟨m,k⟩ | ⟨m,k⟩)
    · obtain ⟨C,j,w⟩ := slot_of h.and.1.1 (i ∘ Sum.inl) (act_root h.and.1.1 m)
      exact (act_at ((and_side h n).mpr (.inl ⟨w,k⟩)).2).mpr ((act_at w.2).mp m)
    · obtain ⟨C,j,w⟩ := slot_of h.and.2.1 (i ∘ Sum.inr) (act_root h.and.2.1 m)
      exact (act_at ((and_side h n).mpr (.inr ⟨w,k⟩)).2).mpr ((act_at w.2).mp m)

lemma act_mix {i : (MPT.mix p q).Wire → ι} (h : MGood (.mix p q)) :
    act (lax (.mix p q) i) K =
      act (lax p (i ∘ Sum.inl)) K ∪ act (lax q (i ∘ Sum.inr)) K := by
  ext z
  constructor
  · intro m
    obtain ⟨C,j,w⟩ := slot_of h.1 i (act_root h.1 m)
    have l := (act_at w.2).mp m
    exact ((mix_slot h).mp w).imp (fun w => (act_at w.2).mpr l) (fun w => (act_at w.2).mpr l)
  · rintro (m | m)
    · obtain ⟨C,j,w⟩ := slot_of h.mix.1.1 (i ∘ Sum.inl) (act_root h.mix.1.1 m)
      exact (act_at ((mix_slot h).mpr (.inl w)).2).mpr ((act_at w.2).mp m)
    · obtain ⟨C,j,w⟩ := slot_of h.mix.2.1 (i ∘ Sum.inr) (act_root h.mix.2.1 m)
      exact (act_at ((mix_slot h).mpr (.inr w)).2).mpr ((act_at w.2).mp m)

lemma act_wk (h : MGood (.wk x A t)) : act (lax (.wk x A t) f) K = act (lax t f) K := by
  ext z
  by_cases n : z = x
  · subst n
    have a : z ∉ act (lax t f) K := fun m => act_root h.1.1 m h.1.2
    have b : z ∉ act (lax (.wk z A t) f) K := by
      rw [act_at (g := empty) (by simp [lax,addRoot])]
      simp
    exact iff_of_false b a
  · simp [act,lax,addRoot,n]

lemma act_congr (h : MGood t) (hf : Function.Injective f) (e : ∀ i, f i ∈ K ↔ f i ∈ J) :
    act (lax t f) K = act (lax t f) J := by
  ext z
  by_cases n : t.concl z = none
  · exact iff_of_false (fun m => act_root h.1 m n) (fun m => act_root h.1 m n)
  obtain ⟨A,g,a⟩ := slot_of h.1 f n
  rw [act_at a.2,act_at a.2,keep_of_range h hf e a]

lemma accept_congr (h : MGood t) (hf : Function.Injective f) (e : ∀ i, f i ∈ K ↔ f i ∈ J)
    (a : Accept t f K) : Accept t f J := by
  refine ⟨valid_congr h hf e a.1,fun c m n => a.2 m ?_⟩
  obtain ⟨i,l⟩ := forced_range h hf m
  rw [← l] at n ⊢
  exact (e i).mpr n

lemma pull_empty : pull (∅ : Set Addr) r x = ∅ := by
  ext z; simp [pull]

lemma accept_un (h : MGood (.un r x t)) (hf : Function.Injective f) :
    Accept (.un r x t) f K ↔ Accept t f K := by
  refine and_congr ?_ Iff.rfl
  exact (valid_un h hf).trans (by rw [pull_empty])

lemma accept_wk (h : MGood (.wk x A t)) : Accept (.wk x A t) f K ↔ Accept t f K :=
  and_congr (valid_wk h) Iff.rfl

lemma accept_mark (h : MGood (.mark x t)) :
    Accept (.mark x t) f K ↔ Accept t f K ∧ x ∉ act (lax t f) K := by
  obtain ⟨A,g,a⟩ := slot_of h.1.1 f h.1.2
  rw [act_at a.2]
  constructor
  · rintro ⟨v,c⟩
    refine ⟨⟨v,fun _ m => c (.inl m)⟩,?_⟩
    rintro ⟨w,m⟩
    obtain ⟨m,n⟩ := keep_token.mp m
    exact c (u := w) (.inr (by simpa [endsAt,a.2] using m)) n
  · rintro ⟨⟨v,c⟩,n⟩
    refine ⟨v,?_⟩
    rintro w (m | m) j
    · exact c m j
    · exact n ⟨w,keep_token.mpr ⟨by simpa [endsAt,a.2] using m,j⟩⟩

lemma force_empty : force (∅ : Set Addr) y (x ∈ (∅ : Set Addr)) = ∅ := by
  ext z; simp [force]

lemma accept_and_iff {i : (MPT.and x p q).Wire → ι} (h : MGood (.and x p q))
    (hi : Function.Injective i) : Accept (.and x p q) i K ↔
      Accept p (i ∘ Sum.inl) K ∧ Accept q (i ∘ Sum.inr) K ∧
        (0::x ∈ act (lax p (i ∘ Sum.inl)) K ↔ 1::x ∈ act (lax q (i ∘ Sum.inr)) K) := by
  obtain ⟨_,_,a⟩ := slot_of h.and.1.1 (i ∘ Sum.inl) h.1.2.2.1
  obtain ⟨_,_,b⟩ := slot_of h.and.2.1 (i ∘ Sum.inr) h.1.2.2.2.1
  rw [act_at a.2,act_at b.2]
  have c := valid_and (S := ∅) (K := K) h hi a b
  rw [force_empty,force_empty] at c
  constructor
  · intro v
    have m := accept_and h hi v
    exact ⟨m.1,m.2,(c.mp v.1).2.2⟩
  · rintro ⟨v,w,e⟩
    refine ⟨c.mpr ⟨v.1,w.1,e⟩,?_⟩
    rintro o (m | m)
    · exact v.2 m
    · exact w.2 m

lemma accept_mix_iff {i : (MPT.mix p q).Wire → ι} (h : MGood (.mix p q)) :
    Accept (.mix p q) i K ↔ Accept p (i ∘ Sum.inl) K ∧ Accept q (i ∘ Sum.inr) K := by
  refine ⟨accept_mix h,fun ⟨v,w⟩ => ⟨(valid_mix h).mpr ⟨v.1,w.1⟩,?_⟩⟩
  rintro o (m | m)
  · exact v.2 m
  · exact w.2 m

lemma ax_slot {n : ℕ} {i : (MPT.ax x y n).Wire → ι} (h : x ≠ y) :
    act (lax (.ax x y n) i) K = if i () ∈ K then {x,y} else ∅ := by
  ext z
  by_cases a : z = x
  · subst a
    rw [act_at (g := point (i ()) false) (by simp [lax,axOp]),keep_point]
    split_ifs <;> simp [Active,point,support,empty]
  by_cases b : z = y
  · subst b
    rw [act_at (g := point (i ()) true) (by simp [lax,axOp,a]),keep_point]
    split_ifs <;> simp [Active,point,support,empty]
  · refine iff_of_false (act_none (by simp [lax,axOp,a,b])) ?_
    split_ifs <;> simp [a,b]

lemma accept_ax {n : ℕ} {i : (MPT.ax x y n).Wire → ι} : Accept (.ax x y n) i K := by
  refine ⟨?_,fun _ m => m.elim⟩
  rintro z A g ⟨a,b⟩
  refine ⟨?_,fun _ => id⟩
  have : ∃ β, A = .lit n β := by
    simp only [MPT.concl,axOp] at a
    split_ifs at a
    · exact ⟨_,(Option.some.inj a).symm⟩
    · exact ⟨_,(Option.some.inj a).symm⟩
  obtain ⟨β,rfl⟩ := this
  exact skew_lit _ _ _

/-- Two accepted sets on the premises, put together. -/
def glue {P Q : Type} (i : P ⊕ Q → ι) (K J : Set ι) : Set ι :=
  {o | (∃ w, i (.inl w) = o ∧ o ∈ K) ∨ (∃ w, i (.inr w) = o ∧ o ∈ J)}

lemma glue_left {P Q : Type} {i : P ⊕ Q → ι} (hi : Function.Injective i) (w : P) :
    (i ∘ Sum.inl) w ∈ K ↔ (i ∘ Sum.inl) w ∈ glue i K J := by
  refine ⟨fun m => .inl ⟨w,rfl,m⟩,?_⟩
  rintro (⟨_,_,m⟩ | ⟨w',e,-⟩)
  · exact m
  · cases hi e

lemma glue_right {P Q : Type} {i : P ⊕ Q → ι} (hi : Function.Injective i) (w : Q) :
    (i ∘ Sum.inr) w ∈ J ↔ (i ∘ Sum.inr) w ∈ glue i K J := by
  refine ⟨fun m => .inr ⟨w,rfl,m⟩,?_⟩
  rintro (⟨w',e,-⟩ | ⟨_,_,m⟩)
  · cases hi e
  · exact m

/-- `Live` describes the accepted link sets. -/
theorem live_iff (h : MGood t) (hf : Function.Injective f) :
    Live t s ↔ ∃ K, Accept t f K ∧ s = act (lax t f) K := by
  induction t generalizing s with
  | star =>
    constructor
    · rintro rfl
      refine ⟨∅,⟨fun _ _ _ e => (by cases e.1),fun _ m => m.elim⟩,?_⟩
      ext z; exact iff_of_false id (act_none rfl)
    · rintro ⟨K,-,rfl⟩
      ext z; exact iff_of_false (act_none rfl) id
  | ax a b n =>
    have d : a ≠ b := h.1
    constructor
    · rintro (rfl | rfl)
      · exact ⟨∅,accept_ax,by rw [ax_slot d]; simp⟩
      · exact ⟨Set.univ,accept_ax,by rw [ax_slot d]; simp⟩
    · rintro ⟨K,-,rfl⟩
      rw [ax_slot d]
      split_ifs
      · exact .inr rfl
      · exact .inl rfl
  | wk x A p i =>
    change p.Wire → ι at f
    refine (i h.wk hf).trans (exists_congr fun K => and_congr (accept_wk h).symm ?_)
    rw [act_wk h]
  | mark x p i =>
    change p.Wire → ι at f
    constructor
    · rintro ⟨a,n⟩
      obtain ⟨K,a',rfl⟩ := (i h.mark hf).mp a
      exact ⟨K,(accept_mark h).mpr ⟨a',n⟩,rfl⟩
    · rintro ⟨K,a,rfl⟩
      obtain ⟨a,n⟩ := (accept_mark h).mp a
      exact ⟨(i h.mark hf).mpr ⟨K,a,rfl⟩,n⟩
  | un r x p i =>
    change p.Wire → ι at f
    constructor
    · rintro ⟨u,a,rfl⟩
      obtain ⟨K,a',rfl⟩ := (i h.un hf).mp a
      exact ⟨K,(accept_un h hf).mpr a',(act_un h).symm⟩
    · rintro ⟨K,a,rfl⟩
      exact ⟨_,(i h.un hf).mpr ⟨K,(accept_un h hf).mp a,rfl⟩,act_un h⟩
  | mix p q i j =>
    have l := hf.comp Sum.inl_injective
    have m := hf.comp Sum.inr_injective
    constructor
    · rintro ⟨u,v,a,b,rfl⟩
      obtain ⟨K,a',rfl⟩ := (i h.mix.1 l).mp a
      obtain ⟨J,b',rfl⟩ := (j h.mix.2 m).mp b
      refine ⟨glue f K J,(accept_mix_iff h).mpr
        ⟨accept_congr h.mix.1 l (glue_left hf) a',accept_congr h.mix.2 m (glue_right hf) b'⟩,?_⟩
      rw [act_mix h,act_congr h.mix.1 l (glue_left (J := J) hf),
        act_congr h.mix.2 m (glue_right (K := K) hf)]
    · rintro ⟨K,a,rfl⟩
      obtain ⟨a,b⟩ := (accept_mix_iff h).mp a
      exact ⟨_,_,(i h.mix.1 l).mpr ⟨K,a,rfl⟩,(j h.mix.2 m).mpr ⟨K,b,rfl⟩,act_mix h⟩
  | and x p q i j =>
    have l := hf.comp Sum.inl_injective
    have m := hf.comp Sum.inr_injective
    constructor
    · rintro ⟨u,v,a,b,e,rfl⟩
      obtain ⟨K,a',rfl⟩ := (i h.and.1 l).mp a
      obtain ⟨J,b',rfl⟩ := (j h.and.2 m).mp b
      have c := act_congr h.and.1 l (glue_left (K := K) (J := J) hf)
      have d := act_congr h.and.2 m (glue_right (K := K) (J := J) hf)
      rw [c,d] at e
      refine ⟨glue f K J,(accept_and_iff h hf).mpr ⟨accept_congr h.and.1 l (glue_left hf) a',
        accept_congr h.and.2 m (glue_right hf) b',e⟩,?_⟩
      rw [act_and h e,c,d]
    · rintro ⟨K,a,rfl⟩
      obtain ⟨a,b,e⟩ := (accept_and_iff h hf).mp a
      exact ⟨_,_,(i h.and.1 l).mpr ⟨K,a,rfl⟩,(j h.and.2 m).mpr ⟨K,b,rfl⟩,e,act_and h e⟩

lemma act_cut : act (cut N J) K = act N (J ∩ K) := by
  ext z
  simp only [act,cut,Set.mem_ofPred_eq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,⟨g,e,rfl⟩,a⟩
    exact ⟨g,e,by rwa [← keep_keep]⟩
  · rintro ⟨g,e,a⟩
    exact ⟨_,⟨g,e,rfl⟩,by rwa [keep_keep]⟩

private lemma transfer {i : p.Wire → ι} {j : q.Wire → ι} (e : sem p i = sem q j)
    (c : p.concl = q.concl) (a : Accept p i K) :
    ∃ J, Accept q j J ∧ act (lax p i) K = act (lax q j) J := by
  have b : pool p.concl (lax p i) (forced p i) ∩ K = K := Set.inter_eq_right.mpr a.subset_pool
  refine ⟨pool q.concl (lax q j) (forced q j) ∩ K,⟨?_,?_⟩,?_⟩
  · refine allowed_cut.mp ?_
    change Allowed q.concl (sem q j) ∅ K
    rw [← e,← c]
    exact allowed_cut.mpr (by rw [b]; exact a.1)
  · exact fun o m n => (pool_valid q.concl (lax q j) (forced q j)).2 m n.1
  · rw [← act_cut]
    change _ = act (sem q j) K
    rw [← e]
    change _ = act (cut _ _) K
    rw [act_cut,b]

/-- **Isomorphic marked proofs have the same live sets of roots.** -/
theorem live_of_iso (gp : MGood p) (gq : MGood q) (c : p.concl = q.concl) (h : Iso p q) :
    Live p s ↔ Live q s := by
  obtain ⟨ι,i,j,hi,hj,e⟩ := h
  rw [live_iff gp hi,live_iff gq hj]
  constructor
  · rintro ⟨K,a,rfl⟩; exact transfer e c a
  · rintro ⟨K,a,rfl⟩
    exact transfer e.symm c.symm a

lemma live_empty : ∀ t, Live t ∅
  | .ax .. => .inl rfl
  | .star => rfl
  | .mix p q => ⟨∅,∅,live_empty p,live_empty q,by simp⟩
  | .wk _ _ p => live_empty p
  | .mark _ p => ⟨live_empty p,by simp⟩
  | .un _ _ p => ⟨∅,live_empty p,by ext; simp [up]⟩
  | .and _ p q => ⟨∅,∅,live_empty p,live_empty q,by simp,by ext; simp [join]⟩

/-- Live roots are roots. -/
lemma live_root (w : t.WF) (a : Live t s) : ∀ z ∈ s, t.concl z ≠ none := by
  induction t generalizing s with
  | ax a b n =>
    rcases a with rfl | rfl
    · simp
    · rintro z (rfl | rfl) <;> simp [MPT.concl,axOp]
      split_ifs <;> simp
  | star => subst a; simp
  | wk x A p i =>
    intro z m
    simp only [MPT.concl,addRoot]
    split_ifs
    · simp
    · exact i w.1 a z m
  | mark x p i => exact i w.1 a.1
  | mix p q i j =>
    obtain ⟨u,v,a,b,rfl⟩ := a
    rintro z (m | m)
    · exact or_ne_none_left (i w.1 a z m)
    · have := j w.2.1 b z m
      simp only [MPT.concl,mixOp]
      cases p.concl z <;> simp_all
  | un r x p i =>
    obtain ⟨u,a,rfl⟩ := a
    rintro z (⟨rfl,-⟩ | ⟨n,l,m⟩)
    · simpa only [MPT.concl,unOp_self] using w.2.1
    · simp only [MPT.concl]
      rw [unOp_of_ne _ _ n l]
      exact i w.1 a z m
  | and x p q i j =>
    obtain ⟨u,v,a,b,-,rfl⟩ := a
    rintro z (⟨rfl,-⟩ | ⟨n,m⟩)
    · simpa only [MPT.concl,andOp_self] using andSeq_live w.2.2.1 w.2.2.2.1
    have d := w.2.2.2.2.2.2
    rcases m with ⟨m,l⟩ | ⟨m,l⟩
    · have e := i w.1 a z m
      have k : z ≠ 1::x := by rintro rfl; exact e ((d _).resolve_right w.2.2.2.1)
      simp only [MPT.concl]
      rw [andOp_of_ne _ _ _ n l k]
      exact or_ne_none_left e
    · have e := j w.2.1 b z m
      have k : z ≠ 0::x := by rintro rfl; exact e ((d _).resolve_left w.2.2.1)
      simp only [MPT.concl]
      rw [andOp_of_ne _ _ _ n k l]
      cases p.concl z <;> simp_all

end PWS.LKStar.Weak.Marked.Size
