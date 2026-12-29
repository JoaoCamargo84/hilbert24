import ProofsWithoutSyntax.LKStarUnitSchemes
import ProofsWithoutSyntax.LKStarUnitDWAnnals

/-! # Raw address exchange with units: soundness

The statements of `LKStarG9RawSound` with ⊤ and ⊥. A truth axiom has one end, so a wire may be
missing one of its two tokens. Two proofs that agree away from a dead root must therefore also
agree on the names of the wires. `excise_single` deletes a dead conjunct of width one, which
without units has no derivation with axioms.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Graph
open PWS.LKStar.Units.Structural.Weak.Marked (Clear Eligible pool pool_valid pool_greatest harvest
  passing)

namespace Raw

variable {ι κ : Type} {t p q h ρ : FPT} {x y z a b : Addr} {A B : Formula} {r : URule}
  {K J : Set ι} {S : Set Addr} {f : t.Wire → ι} {name : ι → Option ℕ}

/-! ## Ends of the wires -/

lemma forced_markFree {t : FPT} (mf : t.MarkFree) (f : t.Wire → ι) : forced t f = ∅ := by
  induction t with
  | one | ax | ident | star => rfl
  | mark => exact mf.elim
  | wk _ _ _ ih | un _ _ _ ih => exact ih mf f
  | and _ _ _ i j | mix _ _ i j =>
    change forced _ (f ∘ Sum.inl) ∪ forced _ (f ∘ Sum.inr) = ∅
    rw [i mf.1, j mf.2, Set.empty_union]

lemma pos_mem {A : Formula} {f : Leaf A → ι} (w : Leaf A)
    (h : ¬ (leafAtom A w = none ∧ leafSign A w = true)) :
    (f w, leafSign A w) ∈ (idPos A f).support := by
  induction A with
  | top => cases w; simp [idPos, support, point, leafSign]
  | bot => exact (h ⟨rfl, rfl⟩).elim
  | lit a b => cases w; simp [idPos, support, point, leafSign]
  | conj A B l r | disj A B l r =>
    simp only [idPos, support_fork, Multiset.mem_add]
    rcases w with w | w
    · exact .inl (l (f := f ∘ Sum.inl) w h)
    · exact .inr (r (f := f ∘ Sum.inr) w h)

lemma neg_mem {A : Formula} {f : Leaf A → ι} (w : Leaf A)
    (h : ¬ (leafAtom A w = none ∧ leafSign A w = false)) :
    (f w, !leafSign A w) ∈ (idNeg A f).support := by
  induction A with
  | bot => cases w; simp [idNeg, support, point, leafSign]
  | top => exact (h ⟨rfl, rfl⟩).elim
  | lit a b => cases w; simp [idNeg, support, point, leafSign]
  | conj A B l r | disj A B l r =>
    simp only [idNeg, support_fork, Multiset.mem_add]
    rcases w with w | w
    · exact .inl (l (f := f ∘ Sum.inl) w h)
    · exact .inr (r (f := f ∘ Sum.inr) w h)

lemma live_idPos {name : ι → Option ℕ} {A : Formula} {f : Leaf A → ι}
    (hn : ∀ w, name (f w) = leafAtom A w) : Live name (idPos A f) := by
  induction A with
  | top => exact live_point name _ false (by simp [hasEnd])
  | bot => exact live_empty
  | lit a b => exact live_point name _ _ (by rw [hn ()]; simp [leafAtom, hasEnd])
  | conj A B l r | disj A B l r =>
    exact live_fork _ (l (fun w => hn (.inl w))) (r (fun w => hn (.inr w)))

lemma live_idNeg {name : ι → Option ℕ} {A : Formula} {f : Leaf A → ι}
    (hn : ∀ w, name (f w) = leafAtom A w) : Live name (idNeg A f) := by
  induction A with
  | bot => exact live_point name _ false (by simp [hasEnd])
  | top => exact live_empty
  | lit a b => exact live_point name _ _ (by rw [hn ()]; simp [leafAtom, hasEnd])
  | conj A B l r | disj A B l r =>
    exact live_fork _ (l (fun w => hn (.inl w))) (r (fun w => hn (.inr w)))

/-- No live axiom end can disappear during lax tracing. -/
theorem end_exists (h : t.WF) (f : t.Wire → ι) (i : t.Wire) (b : Bool)
    (live : hasEnd (t.atom i) b) :
    ∃ z, (f i,b) ∈ endsAt (lax t f) z := by
  induction t with
  | one p =>
    change Unit at i
    cases i; cases b
    · exact ⟨p,by simp [lax,oneOp,endsAt,Graph.point,Graph.support]⟩
    · contradiction
  | ax p q a =>
    have ne : q ≠ p := Ne.symm h
    change Unit at i
    cases i; cases b
    · exact ⟨p,by simp [lax,axOp,endsAt,Graph.point,Graph.support]⟩
    · exact ⟨q,by simp [lax,axOp,ne,endsAt,Graph.point,Graph.support]⟩
  | ident p q A =>
    change Leaf A at i
    change Leaf A → ι at f
    have ne : q ≠ p := Ne.symm h.2
    by_cases s : b = leafSign A i ∧ ¬ (leafAtom A i = none ∧ leafSign A i = true)
    · refine ⟨p, ?_⟩
      simp only [lax, axOp, endsAt, ite_true, Option.map_some, Option.getD_some]
      rw [s.1]; exact pos_mem i s.2
    · refine ⟨q, ?_⟩
      simp only [lax, axOp, endsAt, ne, ite_false, ite_true, Option.map_some, Option.getD_some]
      change hasEnd (leafAtom A i) b at live
      have k : b = !leafSign A i ∧ ¬ (leafAtom A i = none ∧ leafSign A i = false) := by
        cases b <;> cases e : leafSign A i <;> cases e' : leafAtom A i <;>
          simp_all [hasEnd]
      rw [k.1]; exact neg_mem i k.2
  | star => exact Empty.elim i
  | mark _ _ ih => exact ih h.1 f i live
  | wk x A t ih =>
    obtain ⟨z,hz⟩ := ih h.1 f i live
    have ne : z ≠ x := by rintro rfl; exact has_end_here h.1 hz h.2
    exact ⟨z,by simpa only [lax,addRoot,endsAt,ite_eq_right ne] using! hz⟩
  | un r x t ih =>
    obtain ⟨z,hz⟩ := ih h.1 f i live
    by_cases hi : z ∈ Inputs r x
    · obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp
        (graph_inputs h.2.1 (N := lax t f) (fun z => lax_none h.1))
      refine ⟨x,?_⟩
      have hx : lax (.un r x t) f x = some v := (unOp_self _ _).trans hv
      rw [endsAt_of_some hx,support_rule r hv]
      obtain ⟨d,hd,rfl⟩ := mem_inputs.mp hi
      cases r <;> simp [URule.digits] at hd ⊢ <;> rcases hd with rfl | rfl <;> simp [hz]
    have ne : z ≠ x := by rintro rfl; exact has_end_here h.1 hz h.2.2
    exact ⟨z,by simpa only [lax,endsAt,unOp_of_ne _ _ ne hi] using! hz⟩
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire at i
    cases i with
    | inl i =>
      obtain ⟨z,hz⟩ := ip h.1 (f ∘ Sum.inl) i live
      exact ⟨z,by simpa only [endsAt,lax_mix_left h (has_end_here h.1 hz)] using! hz⟩
    | inr i =>
      obtain ⟨z,hz⟩ := iq h.2.1 (f ∘ Sum.inr) i live
      exact ⟨z,by simpa only [endsAt,lax_mix_right h (has_end_here h.2.1 hz)] using! hz⟩
  | and x p q ip iq =>
    obtain ⟨hp,hq,h0,h1,_⟩ := id h
    have h₀ : lax p (f ∘ Sum.inl) (0 :: x) ≠ none := fun e => h0 ((lax_none hp).mp e)
    have h₁ : lax q (f ∘ Sum.inr) (1 :: x) ≠ none := fun e => h1 ((lax_none hq).mp e)
    obtain ⟨_,l⟩ := Option.ne_none_iff_exists'.mp h₀
    obtain ⟨_,r⟩ := Option.ne_none_iff_exists'.mp h₁
    have e : endsAt (lax (.and x p q) f) x = endsAt (lax p (f ∘ Sum.inl)) (0 :: x) +
        endsAt (lax q (f ∘ Sum.inr)) (1 :: x) := by simp [endsAt,lax,andV,l,r]
    change p.Wire ⊕ q.Wire at i
    cases i with
    | inl i =>
      obtain ⟨z,hz⟩ := ip hp (f ∘ Sum.inl) i live
      by_cases n : z = 0 :: x
      · subst z; exact ⟨x,by rw [e]; exact Multiset.mem_add.mpr (.inl hz)⟩
      exact ⟨z,by simpa only [endsAt,lax_and_left h (has_end_here hp hz) n] using! hz⟩
    | inr i =>
      obtain ⟨z,hz⟩ := iq hq (f ∘ Sum.inr) i live
      by_cases n : z = 1 :: x
      · subst z; exact ⟨x,by rw [e]; exact Multiset.mem_add.mpr (.inr hz)⟩
      exact ⟨z,by simpa only [endsAt,lax_and_right h (has_end_here hq hz) n] using! hz⟩

theorem live_lax (h : FGood t) (hn : ∀ w, name (f w) = t.atom w) :
    Each t.concl (lax t f) (fun _ _ => Live name) := by
  induction t with
  | one p =>
    intro z A g e
    simp only [Slot,lax,FPT.concl,oneOp] at e
    split_ifs at e <;> simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact live_point name _ false (by simp [hasEnd])
  | ax p q a =>
    intro z A g e
    simp only [Slot,lax,FPT.concl,axOp] at e
    split_ifs at e <;> try simp only [Option.some.injEq] at e
    · obtain ⟨rfl,rfl⟩ := e; exact live_point name _ _ (by rw [hn ()]; simp [FPT.atom,hasEnd])
    · obtain ⟨rfl,rfl⟩ := e; exact live_point name _ _ (by rw [hn ()]; simp [FPT.atom,hasEnd])
    · simp at e
  | star => intro z A g e; simp [Slot,FPT.concl] at e
  | mark _ _ ih => exact ih h.mark hn
  | ident p q A =>
    change Leaf A → ι at f
    intro z B g e
    simp only [Slot,lax,FPT.concl,axOp] at e
    split_ifs at e <;> try simp only [Option.some.injEq] at e
    · obtain ⟨rfl,rfl⟩ := e; exact live_idPos hn
    · obtain ⟨rfl,rfl⟩ := e; exact live_idNeg hn
    · simp at e
  | wk x A t ih =>
    intro z B g e
    rcases (wk_slot h).mp e with ⟨_,rfl,rfl⟩ | e
    · exact live_empty
    exact ih h.wk hn e
  | mix p q ip iq =>
    intro z A g e
    rcases (mix_slot h).mp e with a | b
    · exact ip h.mix.1 (fun w => hn (.inl w)) a
    · exact iq h.mix.2 (fun w => hn (.inr w)) b
  | and x p q ip iq =>
    intro z A g e
    have l := ip h.and.1 (fun w => hn (.inl w))
    have r := iq h.and.2 (fun w => hn (.inr w))
    by_cases n : z = x
    · subst z
      obtain ⟨_,_,a⟩ := slot_of h.and.1.1 (f ∘ Sum.inl) h.1.2.2.1
      obtain ⟨_,_,b⟩ := slot_of h.and.2.1 (f ∘ Sum.inr) h.1.2.2.2.1
      obtain ⟨rfl,rfl⟩ := e.unique (and_main (i := f) a b)
      exact live_fork _ (l a) (r b)
    exact ((and_side h n).mp e).elim (fun a => l a.1) (fun a => r a.1)
  | un r x t ih =>
    intro z A g e
    change t.Wire → ι at f
    have l := ih h.un hn
    by_cases n : z = x
    · subst z
      cases r with
      | or₀ B =>
        obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or0_slot B a)
        exact live_fork _ (l a) live_empty
      | or₁ A =>
        obtain ⟨_,_,a⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or1_slot A a)
        exact live_fork _ live_empty (l a)
      | or₂ =>
        obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
        obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
        obtain ⟨rfl,rfl⟩ := e.unique (or2_slot a b)
        exact live_fork _ (l a) (l b)
      | ctr =>
        obtain ⟨_,_,_,a,b⟩ := split_ctr h f
        obtain ⟨rfl,rfl⟩ := e.unique (ctr_slot a b)
        exact live_merge (l a) (l b)
    exact l ((un_side n).mp e).1

/-- A token of the drawing is an end of its wire. -/
lemma live_end (h : FGood t) (hf : Function.Injective f) {w : t.Wire} {b : Bool}
    (m : (f w, b) ∈ endsAt (lax t f) z) : hasEnd (t.atom w) b := by
  obtain ⟨A, g, a⟩ := slot_of h.1 f (has_end_here h.1 m)
  rw [endsAt_of_some a.2] at m
  have := live_lax (name := Function.extend f t.atom (fun _ => none)) h
    (fun _ => hf.extend_apply _ _ _) a m
  rwa [hf.extend_apply] at this

lemma atom_readdress (σ : Addr → Addr) : ∀ (t : FPT) (w : (t.readdress σ).Wire),
    (t.readdress σ).atom w = t.atom (FPT.readdressWire σ t w)
  | .one _, _ | .ax .., _ | .ident .., _ => rfl
  | .un _ _ t, w | .wk _ _ t, w | .mark _ t, w => atom_readdress σ t w
  | .and _ t u, w | .mix t u, w => by
    rcases w with w | w
    · exact atom_readdress σ t w
    · exact atom_readdress σ u w
  | .star, w => Empty.elim w

/-! ## Addresses -/

/-- The transposition of two addresses. Children are not moved with their parents. -/
def swap (a b : Addr) (w : Addr) : Addr := if w = a then b else if w = b then a else w

@[simp] lemma swap_left (a b : Addr) : swap a b a = b := by simp [swap]
@[simp] lemma swap_right (a b : Addr) : swap a b b = a := by
  by_cases h : b = a <;> simp [swap, h]
lemma swap_of_ne {w : Addr} (h : w ≠ a) (k : w ≠ b) : swap a b w = w := by simp [swap, h, k]
@[simp] lemma swap_swap (a b w : Addr) : swap a b (swap a b w) = w := by
  unfold swap; split_ifs <;> simp_all
lemma swap_injective (a b : Addr) : Function.Injective (swap a b) :=
  Function.LeftInverse.injective (swap_swap a b)

/-! ## A drawing does not see addresses moved above a dead root -/

/-- Readdressing inside an upward closed set `S` changes the drawing only at roots
in `S`, when no rule outside `S` has an input in `S`. -/
theorem lax_moved {σ : Addr → Addr} (up : ∀ y ∈ S, ∀ d : ℕ, d :: y ∈ S)
    (into : ∀ y ∈ S, σ y ∈ S) (fix : ∀ y, y ∉ S → σ y = y) (t : FPT)
    (out : ∀ y, t.Principals y → y ∉ S → ∀ d : ℕ, d :: y ∉ S) (f : t.Wire → ι) :
    ∀ z, z ∉ S → lax (t.readdress σ) (f ∘ FPT.readdressWire σ t) z = lax t f z := by
  have key (y z : Addr) (hz : z ∉ S) : z = σ y ↔ z = y := by
    by_cases m : y ∈ S
    · exact ⟨fun e => (hz (e ▸ into y m)).elim, fun e => (hz (e ▸ m)).elim⟩
    · rw [fix y m]
  induction t with
  | star => intro z _; rfl
  | mark _ t ih => exact ih out f
  | one a =>
    intro z hz
    simp only [FPT.readdress, lax, oneOp, key _ z hz]
    rfl
  | ax a b n =>
    intro z hz
    simp only [FPT.readdress, lax, axOp, key _ z hz]
    rfl
  | ident a b A =>
    intro z hz
    simp only [FPT.readdress, lax, axOp, key _ z hz]
    rfl
  | wk y A t ih =>
    intro z hz
    simp only [FPT.readdress, lax, addRoot, key _ z hz]
    split
    · rfl
    · exact ih out f z hz
  | mix t u it iu =>
    intro z hz
    have e₁ := it (fun y m => out y (.inl m)) (f ∘ Sum.inl) z hz
    have e₂ := iu (fun y m => out y (.inr m)) (f ∘ Sum.inr) z hz
    exact congrArg₂ Option.or e₁ e₂
  | un r y t ih =>
    intro z hz
    change t.Wire → ι at f
    have I := ih (fun y m => out y (.inr m)) f
    by_cases m : y ∈ S
    · have n : z ≠ σ y := fun e => hz (e ▸ into y m)
      have n' : z ≠ y := fun e => hz (e ▸ m)
      have i : z ∉ r.digits.map (· :: σ y) := fun i => by
        obtain ⟨d, _, rfl⟩ := mem_inputs.mp i; exact hz (up _ (into y m) d)
      have i' : z ∉ r.digits.map (· :: y) := fun i => by
        obtain ⟨d, _, rfl⟩ := mem_inputs.mp i; exact hz (up _ m d)
      change unOp r (σ y) _ (lax (t.readdress σ) _) z = unOp r y _ (lax t f) z
      rw [unOp_of_ne _ _ n i, unOp_of_ne _ _ n' i']
      exact I z hz
    · have c := out y (.inl rfl) m
      change unOp r (σ y) (r.graph (σ y) (lax (t.readdress σ) _)) (lax (t.readdress σ) _) z =
        unOp r y (r.graph y (lax t f)) (lax t f) z
      rw [fix y m]
      have g : r.graph y (lax (t.readdress σ) (f ∘ FPT.readdressWire σ t)) =
          r.graph y (lax t f) := by
        cases r <;> simp only [URule.graph, I _ (c 0), I _ (c 1), I _ (c 2), I _ (c 3)]
      by_cases n : z = y
      · subst n; rw [unOp_self, unOp_self]; exact g
      by_cases i : z ∈ r.digits.map (· :: y)
      · rw [unOp_input _ _ i, unOp_input _ _ i]
      · rw [unOp_of_ne _ _ n i, unOp_of_ne _ _ n i]; exact I z hz
  | and y t u it iu =>
    intro z hz
    have I := it (fun y m => out y (.inr (.inl m))) (f ∘ Sum.inl)
    have J := iu (fun y m => out y (.inr (.inr m))) (f ∘ Sum.inr)
    change andOp (σ y) (andV _ (σ y) (lax (t.readdress σ) ((f ∘ Sum.inl) ∘ _))
      (lax (u.readdress σ) ((f ∘ Sum.inr) ∘ _))) (lax (t.readdress σ) ((f ∘ Sum.inl) ∘ _))
      (lax (u.readdress σ) ((f ∘ Sum.inr) ∘ _)) z =
      andOp y (andV _ y (lax t (f ∘ Sum.inl)) (lax u (f ∘ Sum.inr))) (lax t (f ∘ Sum.inl))
        (lax u (f ∘ Sum.inr)) z
    by_cases m : y ∈ S
    · have c := up _ (into y m)
      have c' := up _ m
      have ne (w : Addr) (hw : w ∈ S) : z ≠ w := fun e => hz (e ▸ hw)
      rw [andOp_of_ne _ _ _ (ne _ (into y m)) (ne _ (c 0)) (ne _ (c 1)),
        andOp_of_ne _ _ _ (ne _ m) (ne _ (c' 0)) (ne _ (c' 1))]
      exact congrArg₂ Option.or (I z hz) (J z hz)
    · have c := out y (.inl rfl) m
      rw [fix y m]
      by_cases n : z = y
      · subst n
        simp only [andOp_self, andV, I _ (c 0), J _ (c 1)]
      by_cases n0 : z = 0 :: y
      · subst n0; simp
      by_cases n1 : z = 1 :: y
      · subst n1; simp
      rw [andOp_of_ne _ _ _ n n0 n1, andOp_of_ne _ _ _ n n0 n1]
      exact congrArg₂ Option.or (I z hz) (J z hz)

/-! ## A root without surviving tokens -/

/-- No eligible set of wires has a token at `x`. -/
def DeadAt (t : FPT) (f : t.Wire → ι) (x : Addr) : Prop :=
  ∀ K, Valid t f ∅ K → ∀ u ∈ endsAt (lax t f) x, u.1 ∉ K

lemma ends_at_iff (h : FGood t) {f : t.Wire → ι} (hf : Function.Injective f) (w : t.Wire)
    (b : Bool) : (f w, b) ∈ endsAt (lax t f) x ↔
      hasEnd (t.atom w) b ∧ ∀ z, z ≠ x → (f w, b) ∉ endsAt (lax t f) z := by
  have D := distinct_lax h.1 hf
  constructor
  · intro m
    refine ⟨live_end h hf m, fun z n k => ?_⟩
    exact Multiset.disjoint_left.mp (D.disj z x n) k m
  · rintro ⟨e, k⟩
    obtain ⟨z, m⟩ := end_exists h.1 f w b e
    by_cases n : z = x
    · exact n ▸ m
    · exact (k z n m).elim

/-- **Two proofs whose drawings agree away from a dead root are isomorphic.** -/
theorem iso_dead {l : p.Wire → ι} {j : q.Wire → ι} (hp : FGood p) (hq : FGood q)
    (mp : p.MarkFree) (mq : q.MarkFree) (c : p.concl = q.concl)
    (hl : Function.Injective l) (hj : Function.Injective j)
    (r : Set.range l = Set.range j) (at' : ∀ w w', l w = j w' → p.atom w = q.atom w')
    (v : ∀ z, z ≠ x → lax p l z = lax q j z) (dp : DeadAt p l x) (dq : DeadAt q j x) :
    Iso p q := by
  have ends (u : Token ι) : u ∈ endsAt (lax p l) x ↔ u ∈ endsAt (lax q j) x := by
    obtain ⟨i, b⟩ := u
    by_cases m : i ∈ Set.range l
    · obtain ⟨w, rfl⟩ := m
      obtain ⟨w', e⟩ := r ▸ Set.mem_range_self (f := l) w
      rw [ends_at_iff hp hl, ← e, ends_at_iff hq hj]
      rw [at' w w' e.symm]
      refine and_congr_right fun _ => ?_
      refine forall_congr' fun z => forall_congr' fun n => ?_
      rw [endsAt, endsAt, v z n]
    · exact iff_of_false (fun k => m ((distinct_lax hp.1 hl).range x _ k))
        (fun k => m (r ▸ (distinct_lax hq.1 hj).range x _ k))
  have dead {t : FPT} {f : t.Wire → ι} {K : Set ι} (h : FGood t) (hf : Function.Injective f)
      (d : ∀ u ∈ endsAt (lax t f) x, u.1 ∉ K) {A g} (a : At t f x A g) : keep K g = empty := by
    have s := (typed_any h hf a)
    have n : ¬ (keep K g).Active := by
      rintro ⟨u, k⟩
      obtain ⟨k, i⟩ := keep_token.mp k
      exact d u (by rw [endsAt_of_some a.2]; exact k) i
    have v0 : (keep K g).vertices = 0 := by
      by_contra hv
      obtain ⟨⟨u, s⟩, hu⟩ := Multiset.exists_mem_of_ne_zero hv
      exact n ⟨u, mem_support.mpr ⟨s, hu⟩⟩
    have e0 : (keep K g).edges = 0 := by
      by_contra he
      obtain ⟨⟨u, w⟩, hu⟩ := Multiset.exists_mem_of_ne_zero he
      obtain ⟨m, k, _⟩ := keep_edge.mp hu
      exact n ⟨u, keep_token.mpr ⟨(s.closed m).1, k⟩⟩
    exact (Graph.mk.injEq _ _ _ _).mpr ⟨v0, e0⟩
  have go {t u : FPT} {f : t.Wire → ι} {k : u.Wire → ι} (ht : FGood t) (hu : FGood u)
      (hf : Function.Injective f) (hk : Function.Injective k) (c : t.concl = u.concl)
      (v : ∀ z, z ≠ x → lax t f z = lax u k z) (dt : DeadAt t f x)
      (e : ∀ w, w ∈ endsAt (lax t f) x ↔ w ∈ endsAt (lax u k) x) (K : Set ι)
      (a : Valid t f ∅ K) : Valid u k ∅ K := by
    intro z A g s
    by_cases n : z = x
    · subst n
      rw [dead hu hk (fun w m => dt K a w ((e w).mpr m)) s]
      exact ⟨empty_lifts, fun m => (inactive_empty m).elim⟩
    · exact a ⟨c ▸ s.1, (v z n).trans s.2⟩
  have fp : forced p l = ∅ := forced_markFree mp l
  have fq : forced q j = ∅ := forced_markFree mq j
  have acc (K : Set ι) : Accept p l K ↔ Accept q j K := by
    constructor
    · exact fun a => ⟨go hp hq hl hj c v dp ends K a.1, by rw [fq]; rintro u ⟨⟩⟩
    · exact fun a => ⟨go hq hp hj hl c.symm (fun z n => (v z n).symm) dq
        (fun w => (ends w).symm) K a.1, by rw [fp]; rintro u ⟨⟩⟩
  have e : pool p.concl (lax p l) (forced p l) = pool q.concl (lax q j) (forced q j) := by
    ext u
    exact exists_congr fun K => and_congr_left fun _ => acc K
  refine ⟨_, l, j, hl, hj, ?_⟩
  unfold sem harvest
  rw [← e]
  funext z
  have P := (pool_valid p.concl (lax p l) (forced p l)).1
  by_cases n : z = x
  · subst n
    by_cases m : p.concl z = none
    · simp only [cut, (lax_none hp.1).mpr m, (lax_none hq.1).mpr (c ▸ m)]
    obtain ⟨A, g, a⟩ := slot_of hp.1 l m
    obtain ⟨B, k, b⟩ := slot_of hq.1 j (c ▸ m)
    simp only [cut, a.2, b.2, Option.map_some]
    rw [dead hp hl (dp _ P) a,
      dead hq hj (fun w i => dp _ P w ((ends w).mpr i)) b]
  · simp only [cut, v z n]

/-! ## The two moves -/

/-- A conjunction at `x` whose conjunct `A` is weakened over `ρ`. For `s = true` the
weakened conjunct is the first one. -/
def dead (s : Bool) (x : Addr) (A : Formula) (ρ h : FPT) : FPT :=
  if s then .and x (.wk (0::x) A ρ) h else .and x h (.wk (1::x) A ρ)

/-- The digit of the other conjunct. -/
def live (s : Bool) : ℕ := if s then 1 else 0

/-- The conjunction with weakened conjunct `A`. -/
def conjOf (s : Bool) (A B : Formula) : Formula := if s then .conj A B else .conj B A

lemma FGood.dead_parts {s : Bool} (g : FGood (dead s x A ρ h)) :
    FGood h ∧ h.concl (live s :: x) ≠ none ∧ FGood ρ := by
  cases s
  · exact ⟨g.and.1, g.1.2.2.1, g.and.2.wk⟩
  · exact ⟨g.and.2, g.1.2.2.2.1, g.and.1.wk⟩

/-- The conjunct beside a weakened one is dead. -/
lemma dead_valid {s : Bool} (g : FGood (dead s x A ρ h)) :
    ∀ {f : (dead s x A ρ h).Wire → ι}, Function.Injective f → Valid (dead s x A ρ h) f S K →
      (∀ u ∈ endsAt (lax (dead s x A ρ h) f) x, u.1 ∉ K) ∧
      ∃ k : h.Wire → ι, Function.Injective k ∧ (IsEmpty ρ.Wire → Set.range f ⊆ Set.range k) ∧
        (∀ {u}, u ∈ endsAt (lax h k) (live s :: x) → u ∈ endsAt (lax (dead s x A ρ h) f) x) ∧ ∃ T, Valid h k T K ∧
        ∀ z, h.concl z ≠ none → z ≠ live s :: x → lax (dead s x A ρ h) f z = lax h k z := by
  cases s
  · intro f hf v
    change FGood (.and x h (.wk (1::x) A ρ)) at g
    change (h.Wire ⊕ ρ.Wire) → ι at f
    change Valid (.and x h (.wk (1::x) A ρ)) f S K at v
    obtain ⟨B, k, b⟩ := slot_of g.and.1.1 (f ∘ Sum.inl) g.1.2.2.1
    have a : At (.wk (1::x) A ρ) (f ∘ Sum.inr : ρ.Wire → ι) (1::x) A empty :=
      (wk_slot g.and.2).mpr (.inl ⟨rfl, rfl, rfl⟩)
    have i := (lemmaK g hf v b a).2 inactive_empty
    refine ⟨fun u m n => i ⟨u, keep_token.mpr ⟨?_, n⟩⟩, f ∘ Sum.inl, hf.comp Sum.inl_injective,
      ?_, fun {u} m => ?_, _, ((valid_and g hf b a).mp v).1,
      fun z m n => lax_and_left g.1 m n⟩
    · change u ∈ endsAt (lax (.and x h (.wk (1::x) A ρ)) f) x at m
      rw [endsAt_of_some (and_main (q := .wk (1::x) A ρ) b a).2, support_fork] at m
      simpa [empty, support] using m
    · rintro em _ ⟨w | w, rfl⟩
      · exact ⟨w, rfl⟩
      · exact (em.false w).elim
    · change u ∈ endsAt (lax h (f ∘ Sum.inl)) (0::x) at m
      rw [endsAt_of_some b.2] at m
      change u ∈ endsAt (lax (.and x h (.wk (1::x) A ρ)) f) x
      rw [endsAt_of_some (and_main (q := .wk (1::x) A ρ) b a).2, support_fork]
      exact Multiset.mem_add.mpr (.inl m)
  · intro f hf v
    change FGood (.and x (.wk (0::x) A ρ) h) at g
    change (ρ.Wire ⊕ h.Wire) → ι at f
    change Valid (.and x (.wk (0::x) A ρ) h) f S K at v
    obtain ⟨B, k, b⟩ := slot_of g.and.2.1 (f ∘ Sum.inr) g.1.2.2.2.1
    have a : At (.wk (0::x) A ρ) (f ∘ Sum.inl : ρ.Wire → ι) (0::x) A empty :=
      (wk_slot g.and.1).mpr (.inl ⟨rfl, rfl, rfl⟩)
    have i := (lemmaK g hf v a b).1 inactive_empty
    refine ⟨fun u m n => i ⟨u, keep_token.mpr ⟨?_, n⟩⟩, f ∘ Sum.inr, hf.comp Sum.inr_injective,
      ?_, fun {u} m => ?_, _, ((valid_and g hf a b).mp v).2.1,
      fun z m n => lax_and_right g.1 m n⟩
    · change u ∈ endsAt (lax (.and x (.wk (0::x) A ρ) h) f) x at m
      rw [endsAt_of_some (and_main (p := .wk (0::x) A ρ) a b).2, support_fork] at m
      simpa [empty, support] using m
    · rintro em _ ⟨w | w, rfl⟩
      · exact (em.false w).elim
      · exact ⟨w, rfl⟩
    · change u ∈ endsAt (lax h (f ∘ Sum.inr)) (1::x) at m
      rw [endsAt_of_some b.2] at m
      change u ∈ endsAt (lax (.and x (.wk (0::x) A ρ) h) f) x
      rw [endsAt_of_some (and_main (p := .wk (0::x) A ρ) a b).2, support_fork]
      exact Multiset.mem_add.mpr (.inr m)

/-- The frame of the exchange. -/
def twin (s : Bool) (x : Addr) (A : Formula) (ρ ρ' h : FPT) : FPT :=
  .un .ctr x (dead s (2::x) A ρ (dead s (3::x) A ρ' h))

lemma twin_dead {s : Bool} {ρ' : FPT} (g : FGood (twin s x A ρ ρ' h))
    {f : (twin s x A ρ ρ' h).Wire → ι} (hf : Function.Injective f) :
    DeadAt (twin s x A ρ ρ' h) f x := by
  intro K v u m n
  have v₁ := (valid_un g hf).mp v
  obtain ⟨d₁, k, hk, _, _, T, w, e⟩ := dead_valid g.un hf v₁
  have g₂ := (FGood.dead_parts g.un).1
  obtain ⟨d₂, _⟩ := dead_valid g₂ hk w
  have a3 : (dead s (3::x) A ρ' h).concl (3::x) ≠ none := by
    cases s
    · exact FGood.and_self (t₁ := h) (t₂ := .wk (1::3::x) A ρ') g₂
    · exact FGood.and_self (t₁ := .wk (0::3::x) A ρ') (t₂ := h) g₂
  have e3 := e (3::x) a3 (by simp)
  obtain ⟨g', k', hv⟩ : ∃ G, (URule.ctr.graph x (lax (dead s (2::x) A ρ (dead s (3::x) A ρ' h)) f)
      = some G) ∧ G.support = endsAt (lax (dead s (2::x) A ρ (dead s (3::x) A ρ' h)) f) (2::x) +
        endsAt (lax (dead s (2::x) A ρ (dead s (3::x) A ρ' h)) f) (3::x) := by
    obtain ⟨G, hG⟩ := Option.ne_none_iff_exists'.mp
      (graph_inputs g.1.2.1 (N := lax (dead s (2::x) A ρ (dead s (3::x) A ρ' h)) f)
        (fun z => lax_none g.1.1))
    exact ⟨G, hG, by rw [support_rule _ hG]; simp [URule.digits]⟩
  have m' : u ∈ g'.support := by
    have : lax (twin s x A ρ ρ' h) f x = some g' := (unOp_self _ _).trans k'
    rwa [endsAt_of_some this] at m
  rw [hv] at m'
  rcases Multiset.mem_add.mp m' with m' | m'
  · exact d₁ u m' n
  · refine d₂ u ?_ n
    rw [endsAt, ← e3]; exact m'

lemma live_ne (s : Bool) (x : Addr) : (live s :: 2 :: x : Addr) ≠ live s :: 3 :: x := by simp

def twinWire (s : Bool) (σ : Addr → Addr) (x : Addr) (A : Formula) (ρ ρ' h : FPT) :
    (twin s x A ρ ρ' (h.readdress σ)).Wire ≃ (twin s x A ρ ρ' h).Wire :=
  match s with
  | true => Equiv.sumCongr (Equiv.refl ρ.Wire)
      (Equiv.sumCongr (Equiv.refl ρ'.Wire) (FPT.readdressWire σ h))
  | false => Equiv.sumCongr (Equiv.sumCongr (FPT.readdressWire σ h) (Equiv.refl ρ'.Wire))
      (Equiv.refl ρ.Wire)

/-- Away from `x` the frame only adds the drawings of its three holes. -/
lemma twin_lax {s : Bool} {ρ' : FPT} (hz : ¬ x <:+ z) (f : (twin s x A ρ ρ' h).Wire → ι) :
    lax (twin s x A ρ ρ' h) f z = match s, f with
      | true, f => (lax ρ (f ∘ Sum.inl) z).or
          ((lax ρ' (f ∘ Sum.inr ∘ Sum.inl) z).or (lax h (f ∘ Sum.inr ∘ Sum.inr) z))
      | false, f => ((lax h (f ∘ Sum.inl ∘ Sum.inl) z).or
          (lax ρ' (f ∘ Sum.inl ∘ Sum.inr) z)).or (lax ρ (f ∘ Sum.inr) z) := by
  have ne (l : Addr) : z ≠ l ++ x := by rintro rfl; exact hz (List.suffix_append l x)
  have n0 : z ≠ x := ne []
  have n1 (i : ℕ) : z ≠ i :: x := ne [i]
  have n2 (i j : ℕ) : z ≠ i :: j :: x := ne [i, j]
  cases s <;>
    simp [twin, dead, lax, unOp, andOp, addRoot, URule.digits, n0, n1, n2] <;> rfl

/-- **The exchange is sound** for every filling, whenever both sides are well formed and
prove the same sequent. -/
theorem swap_sound {s : Bool} {ρ' : FPT} (g : FGood (twin s x A ρ ρ' h))
    (g' : FGood (twin s x A ρ ρ' (h.readdress (swap a b))))
    (m : (twin s x A ρ ρ' h).MarkFree) (m' : (twin s x A ρ ρ' (h.readdress (swap a b))).MarkFree)
    (c : (twin s x A ρ ρ' h).concl = (twin s x A ρ ρ' (h.readdress (swap a b))).concl)
    (l2 : h.concl (live s :: 2 :: x) ≠ none)
    (ha : live s :: 2 :: x <:+ a) (hb : live s :: 3 :: x <:+ b) :
    Iso (twin s x A ρ ρ' h) (twin s x A ρ ρ' (h.readdress (swap a b))) := by
  let S : Set Addr := {w | live s :: 2 :: x <:+ w ∨ live s :: 3 :: x <:+ w}
  obtain ⟨gh, l3, -⟩ := FGood.dead_parts (FGood.dead_parts g.un).1
  have up : ∀ y ∈ S, ∀ d : ℕ, d :: y ∈ S := fun y m d =>
    m.imp (fun k => k.trans (List.suffix_cons _ _)) (fun k => k.trans (List.suffix_cons _ _))
  have into : ∀ y ∈ S, swap a b y ∈ S := by
    intro y m
    unfold swap
    split_ifs
    · exact .inr hb
    · exact .inl ha
    · exact m
  have fix : ∀ y, y ∉ S → swap a b y = y := fun y n =>
    swap_of_ne (by rintro rfl; exact n (.inl ha)) (by rintro rfl; exact n (.inr hb))
  have base (e : ℕ) (l : h.concl (live s :: e :: x) ≠ none) : ¬ h.Principals (e :: x) := by
    intro p
    have := gh.eq_of_occurs l (FPT.occurs_of_principals p) (List.suffix_cons _ _)
    simp at this
  have out : ∀ y, h.Principals y → y ∉ S → ∀ d : ℕ, d :: y ∉ S := by
    rintro y p n d (k | k)
    · rcases List.suffix_cons_iff.mp k with e | e
      · obtain ⟨-, rfl⟩ := List.cons.inj e; exact base 2 l2 p
      · exact n (.inl e)
    · rcases List.suffix_cons_iff.mp k with e | e
      · obtain ⟨-, rfl⟩ := List.cons.inj e; exact base 3 l3 p
      · exact n (.inr e)
  have hj := (twinWire s (swap a b) x A ρ ρ' h).injective
  refine iso_dead (x := x) (l := id) (j := twinWire s (swap a b) x A ρ ρ' h) g g' m m' c
    Function.injective_id hj ?_ ?_ ?_ (twin_dead g Function.injective_id) (twin_dead g' hj)
  · rw [Set.range_id, (twinWire s (swap a b) x A ρ ρ' h).surjective.range_eq]
  · rintro _ w rfl
    cases s
    · rcases w with (w | w) | w
      · exact (atom_readdress _ h w).symm
      · rfl
      · rfl
    · rcases w with w | w | w
      · rfl
      · rfl
      · exact (atom_readdress _ h w).symm
  intro z n
  by_cases k : (twin s x A ρ ρ' h).concl z = none
  · rw [(lax_none g.1).mpr k, (lax_none g'.1).mpr (c ▸ k)]
  have sfx : ¬ x <:+ z := fun e => n (g.2 x z g.un_seq k e).symm
  have hz : z ∉ S := by
    rintro (e | e) <;> exact sfx (((List.suffix_append [live s, _] x)).trans e)
  rw [twin_lax sfx, twin_lax sfx]
  cases s
  · have := lax_moved up into fix h out (id ∘ Sum.inl ∘ Sum.inl :
      h.Wire → (twin false x A ρ ρ' h).Wire) z hz
    exact congrArg₂ Option.or (congrArg₂ Option.or this.symm rfl) rfl
  · have := lax_moved up into fix h out (id ∘ Sum.inr ∘ Sum.inr :
      h.Wire → (twin true x A ρ ρ' h).Wire) z hz
    exact congrArg₂ Option.or rfl (congrArg₂ Option.or rfl this.symm)

/-- A wire with a token on a literal is a literal axiom, and its token has the sign of the
literal. -/
lemma literal_end (g : FGood h) {f : h.Wire → ι} (hf : Function.Injective f) {n : ℕ} {β : Bool}
    (hz : h.concl z = some (.lit n β)) {w : h.Wire} {b : Bool}
    (m : (f w, b) ∈ endsAt (lax h f) z) : b = β ∧ h.atom w ≠ none := by
  obtain ⟨B, k, a⟩ := slot_of g.1 f (x := z) (by simp [hz])
  obtain rfl : B = .lit n β := Option.some.inj (a.1.symm.trans hz)
  rw [endsAt_of_some a.2] at m
  obtain ⟨s, m⟩ := mem_support.mp m
  obtain ⟨v, -, e⟩ := (typed_any g hf a).typed m
  simp only [unitLabel, hf.extend_apply] at e
  cases k : h.atom w <;> cases β <;> cases b <;> simp_all <;> exact absurd e (by rintro ⟨⟩)

/-- A dead conjunct all of whose wires have an end on the conjunct itself is deleted. The rest of
its conclusion becomes weak. -/
theorem excise_general {s : Bool} {r : FPT} (g : FGood (dead s y A .star h))
    (g' : FGood r) (er : IsEmpty r.Wire) (c : (dead s y A .star h).concl = r.concl)
    (e : ∀ E : r.Wire → (dead s y A .star h).Wire, ∀ w, r.concl w ≠ none → lax r E w = some empty)
    (one : ∀ (k : h.Wire → (dead s y A .star h).Wire), Function.Injective k → ∀ w',
      ∃ β', (k w', β') ∈ endsAt (lax h k) (live s :: y)) :
    Iso (dead s y A .star h) r := by
  have empties (K : Set (dead s y A .star h).Wire) (v : Valid (dead s y A .star h) id ∅ K) (w) :
      w ∉ K := by
    intro i
    obtain ⟨d, k, hk, sur, mem, T, vT, e⟩ := dead_valid g Function.injective_id v
    obtain ⟨w', rfl⟩ := sur (inferInstanceAs (IsEmpty Empty)) ⟨w, rfl⟩
    obtain ⟨β', o⟩ := one k hk w'
    exact d (k w', β') (mem o) i
  let E : r.Wire → (dead s y A .star h).Wire := fun u => (er.false u).elim
  refine ⟨_, id, E, Function.injective_id, fun u => (er.false u).elim, ?_⟩
  have P := (pool_valid (dead s y A .star h).concl (lax (dead s y A .star h) id)
    (forced (dead s y A .star h) id)).1
  funext w
  have cw := congrFun c w
  unfold sem harvest cut
  by_cases o : (dead s y A .star h).concl w = none
  · rw [(lax_none g.1).mpr o, (lax_none g'.1).mpr (cw ▸ o)]; rfl
  obtain ⟨F, G, a⟩ := slot_of g.1 id o
  have e := e E w (cw ▸ o)
  change (lax (dead s y A .star h) id w).map _ = (lax r E w).map _
  rw [a.2, e, Option.map_some, Option.map_some, keep_empty]
  congr 1
  have v0 : (keep (pool (dead s y A .star h).concl (lax (dead s y A .star h) id)
      (forced (dead s y A .star h) id)) G).vertices = 0 := by
    by_contra hv
    obtain ⟨⟨u, t⟩, hu⟩ := Multiset.exists_mem_of_ne_zero hv
    exact empties _ P u.1 (keep_record.mp hu).2
  have e0 : (keep (pool (dead s y A .star h).concl (lax (dead s y A .star h) id)
      (forced (dead s y A .star h) id)) G).edges = 0 := by
    by_contra he
    obtain ⟨⟨u, w⟩, hu⟩ := Multiset.exists_mem_of_ne_zero he
    exact empties _ P u.1 (keep_edge.mp hu).2.1
  exact (Graph.mk.injEq _ _ _ _).mpr ⟨v0, e0⟩

/-- **A dead conjunct of width two is deleted** when its other occurrence is a literal. -/
theorem excise_sound {s : Bool} {n : ℕ} {β : Bool} (g : FGood (dead s y A .star h))
    (g' : FGood (.wk y (conjOf s A B) (.wk z (.lit n β) .star)))
    (c : (dead s y A .star h).concl = (FPT.wk y (conjOf s A B) (.wk z (.lit n β) .star)).concl)
    (hc : ∀ w, h.concl w ≠ none → w = live s :: y ∨ w = z) (hz : h.concl z = some (.lit n β)) :
    Iso (dead s y A .star h) (.wk y (conjOf s A B) (.wk z (.lit n β) .star)) := by
  obtain ⟨gh, l, -⟩ := FGood.dead_parts g
  refine excise_general g g' (inferInstanceAs (IsEmpty Empty)) c (fun E w o' => ?_)
    fun k hk w' => ?_
  · by_cases w1 : w = y
    · simp [lax, addRoot, w1]
    · by_cases w2 : w = z
      · simp [lax, addRoot, w2]
      · exact (o' (by simp [FPT.concl, addRoot, w1, w2])).elim
  · by_cases a : h.atom w' = none
    · obtain ⟨z₁, h₁⟩ := end_exists gh.1 k w' false (by simp [hasEnd])
      rcases hc z₁ (has_end_here gh.1 h₁) with rfl | rfl
      · exact ⟨_, h₁⟩
      · exact ((literal_end gh hk hz h₁).2 a).elim
    · obtain ⟨z₁, h₁⟩ := end_exists gh.1 k w' (!β) (by
        obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.mp a
        simp [hasEnd, e])
      rcases hc z₁ (has_end_here gh.1 h₁) with rfl | rfl
      · exact ⟨_, h₁⟩
      · have := (literal_end gh hk hz h₁).1
        cases β <;> simp at this

/-- **A dead conjunct of width one is deleted.** With units it may contain truth axioms. -/
theorem excise_single {s : Bool} (g : FGood (dead s y A .star h))
    (g' : FGood (.wk y (conjOf s A B) .star))
    (c : (dead s y A .star h).concl = (FPT.wk y (conjOf s A B) .star).concl)
    (hc : ∀ w, h.concl w ≠ none → w = live s :: y) :
    Iso (dead s y A .star h) (.wk y (conjOf s A B) .star) := by
  obtain ⟨gh, l, -⟩ := FGood.dead_parts g
  refine excise_general g g' (inferInstanceAs (IsEmpty Empty)) c (fun E w o' => ?_)
    fun k hk w' => ?_
  · by_cases w1 : w = y
    · simp [lax, addRoot, w1]
    · exact (o' (by simp [FPT.concl, addRoot, w1])).elim
  · obtain ⟨z₁, h₁⟩ := end_exists gh.1 k w' false (by simp [hasEnd])
    obtain rfl := hc z₁ (has_end_here gh.1 h₁)
    exact ⟨_, h₁⟩

/-- A conjunction with one dead and one weakened premise is a weakening. -/
lemma law_wipe {s : Bool} : Law (dead s x A .star (.wk (live s :: x) B t))
    (.wk x (conjOf s A B) t) := by
  cases s
  · exact law_o4.trans law_m5R.wk
  · exact law_o4.trans law_m5L.wk

end Raw

end PWS.LKStar.Units.Structural.Weak.Full
