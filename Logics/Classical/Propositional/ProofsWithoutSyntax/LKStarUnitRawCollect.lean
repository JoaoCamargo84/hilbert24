import ProofsWithoutSyntax.LKStarUnitRawKill

/-! # Raw moves with units: marked paths

`kill` erases the marks of a marked derivation and replaces every axiom that they reach by
weakenings over `∗`. It maps every edge of a marked path to raw moves. `kill_path` keeps paths
Mix-free and `kill_steps` applies to all marked paths. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked.Raw

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Full.Raw (swap live conjOf swap_swap swap_of_ne swap_left
  swap_right swap_injective)

variable {t t₀ p q u v w ρ ρ' h : MPT} {x y z a b c : Addr} {A B F L : Formula} {r : URule}
  {s b' : Bool} {K : Context} {n m N : ℕ} {β : Bool}

open PWS.LKStar.Units.Structural.MixFree (wMixes)

variable {P Q : Set Addr} {l : List Addr}

/-- The addresses at or above `x`. -/
def above (x : Addr) : Set Addr := {w | x <:+ w}

lemma mem_above {x w : Addr} : w ∈ above x ↔ x <:+ w := Iff.rfl

/-- Erase marks and the axioms with an end in `P` or above a mark. -/
def kill : Set Addr → MPT → MPT
  | P, .one x => if x ∈ P then .wk x .top .star else .one x
  | P, .ax x y n => if x ∈ P ∨ y ∈ P then axPad x y n else .ax x y n
  | P, .un r x t => .un r x (kill P t)
  | P, .and x t u => .and x (kill P t) (kill P u)
  | P, .mix t u => .mix (kill P t) (kill P u)
  | P, .wk x A t => .wk x A (kill P t)
  | _, .star => .star
  | P, .mark x t => kill (P ∪ above x) t

lemma kill_markFree : ∀ (t : MPT) (P : Set Addr), (kill P t).MarkFree
  | .one x, P => by simp only [kill]; split <;> trivial
  | .ax x y n, P => by simp only [kill]; split <;> trivial
  | .un _ _ t, P | .wk _ _ t, P => kill_markFree t P
  | .and _ t u, P | .mix t u, P => ⟨kill_markFree t P, kill_markFree u P⟩
  | .star, _ => trivial
  | .mark x t, P => kill_markFree t _

lemma axPad_concl (e : x ≠ y) : (axPad x y n).concl = (MPT.ax x y n).concl :=
  (axAt_concl (β := false) e).symm

lemma kill_spec : ∀ (t : MPT) (P : Set Addr), t.WF → (kill P t).WF ∧ (kill P t).concl = t.concl
  | .one x, P, _ => by
    simp only [kill]; split
    · exact ⟨⟨trivial, rfl⟩, rfl⟩
    · exact ⟨trivial, rfl⟩
  | .ax x y n, P, h => by
    simp only [kill]; split
    · exact ⟨pad_wf (β := false).mpr h, axPad_concl h⟩
    · exact ⟨h, rfl⟩
  | .un r x t, P, h => by
    obtain ⟨w, c⟩ := kill_spec t P h.1
    simp only [kill, MPT.WF, MPT.concl, c]; exact ⟨⟨w, h.2⟩, trivial⟩
  | .wk x A t, P, h => by
    obtain ⟨w, c⟩ := kill_spec t P h.1
    simp only [kill, MPT.WF, MPT.concl, c]; exact ⟨⟨w, h.2⟩, trivial⟩
  | .and x t u, P, h => by
    obtain ⟨w, c⟩ := kill_spec t P h.1
    obtain ⟨w', c'⟩ := kill_spec u P h.2.1
    simp only [kill, MPT.WF, MPT.concl, c, c']; exact ⟨⟨w, w', h.2.2⟩, trivial⟩
  | .mix t u, P, h => by
    obtain ⟨w, c⟩ := kill_spec t P h.1
    obtain ⟨w', c'⟩ := kill_spec u P h.2.1
    simp only [kill, MPT.WF, MPT.concl, c, c']; exact ⟨⟨w, w', h.2.2⟩, trivial⟩
  | .star, _, _ => ⟨trivial, rfl⟩
  | .mark x t, P, h => kill_spec t _ h.1

lemma kill_good (h : MGood t) : MGood (kill P t) :=
  ⟨(kill_spec t P h.1).1, by rw [(kill_spec t P h.1).2]; exact h.2⟩

lemma kill_congr : ∀ (t : MPT) (P Q : Set Addr), (∀ w, t.Occurs w → (w ∈ P ↔ w ∈ Q)) →
    kill P t = kill Q t
  | .one x, P, Q, h => by simp only [kill, h x rfl]
  | .ax x y n, P, Q, h => by
    simp only [kill, h x (.inl rfl), h y (.inr rfl)]
  | .un _ _ t, P, Q, h | .wk _ _ t, P, Q, h => by
    simp only [kill, kill_congr t P Q fun w m => h w (.inr m)]
  | .and _ t u, P, Q, h => by
    simp only [kill, kill_congr t P Q fun w m => h w (.inr (.inl m)),
      kill_congr u P Q fun w m => h w (.inr (.inr m))]
  | .mix t u, P, Q, h => by
    simp only [kill, kill_congr t P Q fun w m => h w (.inl m),
      kill_congr u P Q fun w m => h w (.inr m)]
  | .star, _, _, _ => rfl
  | .mark x t, P, Q, h => kill_congr t _ _ fun w m => or_congr (h w m) Iff.rfl

lemma kill_empty (w : WPT) : kill ∅ (embed w) = embed w := by
  induction w <;> simp [embed, kill, *]

lemma kill_marks : ∀ (l : List Addr) (P : Set Addr) (t : MPT),
    kill P (marks l t) = kill (P ∪ {w | ∃ z ∈ l, z <:+ w}) t
  | [], P, t => by simp [marks]
  | x::l, P, t => by
    change kill (P ∪ above x) (marks l t) = _
    rw [kill_marks l]
    congr 1
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, mem_above, or_assoc]

/-! ## M1 -/

theorem kill_all (kρ : ρ.MarkFree) : ∀ (t : MPT) (K : Context) (P : Set Addr), K.MarkFree →
    MGood (dead s x A ρ (K.plug (kill P t))) →
    RE b' (dead s x A ρ (K.plug (kill P t)))
      (dead s x A ρ (K.plug (kill (P ∪ above (live s :: x)) t)))
  | .star, K, P, _, _ => RE.refl _
  | .mark y t, K, P, k, g => by
    have e := kill_all kρ t K (P ∪ above y) k g
    simp only [kill]
    rwa [Set.union_right_comm] at e
  | .un r y t, K, P, k, g => by
    have e := kill_all kρ t (comp K (.un r y .hole)) P (comp_markFree.mpr ⟨k, trivial⟩)
      (by simpa only [plug_comp, Context.plug, kill] using g)
    simpa only [plug_comp, Context.plug, kill] using e
  | .wk y F t, K, P, k, g => by
    have e := kill_all kρ t (comp K (.wk y F .hole)) P (comp_markFree.mpr ⟨k, trivial⟩)
      (by simpa only [plug_comp, Context.plug, kill] using g)
    simpa only [plug_comp, Context.plug, kill] using e
  | .and y t u, K, P, k, g => by
    have e := kill_all kρ t (comp K (.andL y .hole (kill P u))) P
      (comp_markFree.mpr ⟨k, trivial, kill_markFree u P⟩) (by simpa only [plug_comp, Context.plug, kill] using g)
    have d := kill_all kρ u (comp K (.andR y (kill (P ∪ above (live s :: x)) t) .hole)) P
      (comp_markFree.mpr ⟨k, kill_markFree t _, trivial⟩)
      (by have := e.good (by simpa only [plug_comp, Context.plug, kill] using g); simpa only [plug_comp, Context.plug, kill] using this)
    simp only [plug_comp, Context.plug] at e d
    simp only [kill]
    exact e.trans d
  | .mix t u, K, P, k, g => by
    have e := kill_all kρ t (comp K (.mixL .hole (kill P u))) P
      (comp_markFree.mpr ⟨k, trivial, kill_markFree u P⟩) (by simpa only [plug_comp, Context.plug, kill] using g)
    have d := kill_all kρ u (comp K (.mixR (kill (P ∪ above (live s :: x)) t) .hole)) P
      (comp_markFree.mpr ⟨k, kill_markFree t _, trivial⟩)
      (by have := e.good (by simpa only [plug_comp, Context.plug, kill] using g); simpa only [plug_comp, Context.plug, kill] using this)
    simp only [plug_comp, Context.plug] at e d
    simp only [kill]
    exact e.trans d
  | .one a, K, P, k, g => by
    by_cases m : a ∈ P
    · have m' : a ∈ P ∪ above (live s :: x) := .inl m
      simp only [kill, ite_eq_left m, ite_eq_left m']
      exact RE.refl _
    simp only [kill, ite_eq_right m] at g ⊢
    by_cases ha : live s :: x <:+ a
    · rw [ite_eq_left (.inr ha)]
      exact kill_truth kρ k g ha
    · have m' : a ∉ P ∪ above (live s :: x) := fun e => e.elim m ha
      rw [ite_eq_right m']; exact RE.refl _
  | .ax a b n, K, P, k, g => by
    by_cases m : a ∈ P ∨ b ∈ P
    · have m' : a ∈ P ∪ above (live s :: x) ∨ b ∈ P ∪ above (live s :: x) :=
        m.imp Or.inl Or.inl
      simp only [kill, ite_eq_left m, ite_eq_left m']
      exact RE.refl _
    simp only [kill, ite_eq_right m] at g ⊢
    by_cases ha : live s :: x <:+ a
    · rw [ite_eq_left (.inl (.inr ha))]
      exact kill_one (β := false) kρ k g ha
    by_cases hb : live s :: x <:+ b
    · rw [ite_eq_left (.inr (.inr hb))]
      have e := kill_one (b' := b') (a := b) (b := a) (β := true) kρ k g hb
      refine e.trans ?_
      have g' := e.good g
      exact ((RE.single .ww (Context.good (dead_parts g').1)).ctx K).dead
    · have m' : ¬ (a ∈ P ∪ above (live s :: x) ∨ b ∈ P ∪ above (live s :: x)) := by
        rintro ((h | h) | (h | h))
        · exact m (.inl h)
        · exact ha h
        · exact m (.inr h)
        · exact hb h
      rw [ite_eq_right m']; exact RE.refl _

/-! ## The other rules -/

/-- `P` does not separate the addresses above one root. -/
def Fine (P : Set Addr) (Γ : ASeq) : Prop :=
  ∀ z, Γ z ≠ none → ∀ w, z <:+ w → (w ∈ P ↔ z ∈ P)

lemma Fine.sub {Γ Δ : ASeq} (f : Fine P Γ)
    (h : ∀ z, Δ z ≠ none → ∃ c, Γ c ≠ none ∧ c <:+ z) : Fine P Δ := by
  intro z m w sf
  obtain ⟨c, hc, cz⟩ := h z m
  rw [f c hc w (cz.trans sf), f c hc z cz]

lemma Fine.un (h : MGood (.un r x t)) (f : Fine P (MPT.un r x t).concl) : Fine P t.concl :=
  f.sub fun z m => by
    by_cases i : z ∈ Inputs r x
    · obtain ⟨d, -, rfl⟩ := List.mem_map.mp i
      exact ⟨x, h.un_seq, List.suffix_cons _ _⟩
    · have n : z ≠ x := by rintro rfl; exact m h.1.2.2
      exact ⟨z, by simpa only [MPT.concl, unOp_of_ne _ _ n i] using m, List.suffix_refl _⟩

lemma Fine.wk (h : MGood (.wk x A t)) (f : Fine P (MPT.wk x A t).concl) : Fine P t.concl :=
  f.sub fun z m => by
    have n : z ≠ x := by rintro rfl; exact m h.1.2
    exact ⟨z, by simpa [MPT.concl, addRoot, n] using m, List.suffix_refl _⟩

lemma Fine.mix (f : Fine P (MPT.mix p q).concl) : Fine P p.concl ∧ Fine P q.concl :=
  ⟨f.sub fun z m => ⟨z, mix_ne_none_left m, List.suffix_refl _⟩,
    f.sub fun z m => ⟨z, mix_ne_none_right m, List.suffix_refl _⟩⟩

lemma Fine.and (h : MGood (.and x p q)) (f : Fine P (MPT.and x p q).concl) :
    Fine P p.concl ∧ Fine P q.concl :=
  ⟨f.sub fun z m => by
    by_cases i : z = 0::x
    · subst i; exact ⟨x, h.and_self, List.suffix_cons _ _⟩
    · exact ⟨z, (and_live_left h m i).1, List.suffix_refl _⟩,
   f.sub fun z m => by
    by_cases i : z = 1::x
    · subst i; exact ⟨x, h.and_self, List.suffix_cons _ _⟩
    · exact ⟨z, (and_live_right h m i).1, List.suffix_refl _⟩⟩

lemma Fine.mark (h : MGood (.mark x t)) (f : Fine P t.concl) : Fine (P ∪ above x) t.concl := by
  intro z m w sf
  refine or_congr (f z m w sf) ⟨fun k => ?_, fun k => List.IsSuffix.trans k sf⟩
  change x <:+ w at k
  rcases List.suffix_or_suffix_of_suffix k sf with e | e
  · exact e
  · rw [mem_above, h.2 z x m h.1.2 e]

lemma kill_readdress {σ : Addr → Addr} : ∀ (t : MPT) (P Q : Set Addr), t.WF →
    (∀ w, t.Occurs w → (σ w ∈ P ↔ w ∈ Q)) →
    (∀ y w, t.Occurs y → t.Occurs w → (σ y <:+ σ w ↔ y <:+ w)) →
    kill P (t.readdress σ) = (kill Q t).readdress σ
  | .one x, P, Q, _, h, _ => by
    simp only [MPT.readdress, kill, h x rfl]
    split <;> rfl
  | .ax x y n, P, Q, _, h, _ => by
    simp only [MPT.readdress, kill, h x (.inl rfl), h y (.inr rfl)]
    split <;> rfl
  | .un _ _ t, P, Q, g, h, k => by
    simp only [MPT.readdress, kill, kill_readdress t P Q g.1 (fun w m => h w (.inr m))
      (fun y w m m' => k y w (.inr m) (.inr m'))]
  | .wk _ _ t, P, Q, g, h, k => by
    simp only [MPT.readdress, kill, kill_readdress t P Q g.1 (fun w m => h w (.inr m))
      (fun y w m m' => k y w (.inr m) (.inr m'))]
  | .and _ t u, P, Q, g, h, k => by
    simp only [MPT.readdress, kill, kill_readdress t P Q g.1 (fun w m => h w (.inr (.inl m)))
      (fun y w m m' => k y w (.inr (.inl m)) (.inr (.inl m'))),
      kill_readdress u P Q g.2.1 (fun w m => h w (.inr (.inr m)))
      (fun y w m m' => k y w (.inr (.inr m)) (.inr (.inr m')))]
  | .mix t u, P, Q, g, h, k => by
    simp only [MPT.readdress, kill, kill_readdress t P Q g.1 (fun w m => h w (.inl m))
      (fun y w m m' => k y w (.inl m) (.inl m')),
      kill_readdress u P Q g.2.1 (fun w m => h w (.inr m))
      (fun y w m m' => k y w (.inr m) (.inr m'))]
  | .star, _, _, _, _, _ => rfl
  | .mark x t, P, Q, g, h, k => by
    simp only [MPT.readdress, kill]
    exact kill_readdress t (P ∪ above (σ x)) (Q ∪ above x) g.1
      (fun w m => or_congr (h w m) (k x w (MPT.occurs_of_concl g.2) m)) k

lemma kill_drop {d c : ℕ} (b : Copies d c) (h : MGood (.un .ctr x (.wk (d::x) A p)))
    (f : Fine P (MPT.un .ctr x (.wk (d::x) A p)).concl) :
    kill P (p.readdress (dropCopy x c)) = (kill P p).readdress (dropCopy x c) := by
  obtain ⟨S, -, -⟩ := only_copy b h
  have hp := h.un.wk
  have cone (w) (o : p.Occurs w) (k : x <:+ w) : c :: x <:+ w := by
    obtain ⟨z, hz, zw⟩ := MPT.exists_root hp.1 o
    rcases List.suffix_or_suffix_of_suffix k zw with e | e
    · rw [← S.only z hz e]; exact zw
    · exact absurd (e.trans (List.suffix_cons c x)) (fun e' => by
        have := hp.2 _ _ hz S.main e'
        subst this; exact not_cons_suffix_self c x e)
  refine kill_readdress p P P hp.1 (fun w o => ?_) (fun y w oy ow => ?_)
  · by_cases k : x <:+ w
    · obtain ⟨l, rfl⟩ := cone w o k
      rw [drop_append, f x h.un_seq _ (List.suffix_append _ _), f x h.un_seq _ k]
    · rw [drop_out k]
  · by_cases ky : x <:+ y <;> by_cases kw : x <:+ w
    · obtain ⟨l, rfl⟩ := cone y oy ky
      obtain ⟨m, rfl⟩ := cone w ow kw
      rw [drop_append, drop_append, List.suffix_append_self_iff, List.suffix_append_self_iff]
    · obtain ⟨l, rfl⟩ := cone y oy ky
      rw [drop_append, drop_out kw]
      exact iff_of_false (fun e => kw ((List.suffix_append l x).trans e)) (fun e => kw (ky.trans e))
    · obtain ⟨m, rfl⟩ := cone w ow kw
      rw [drop_append, drop_out ky]
      constructor
      · intro e
        rcases List.suffix_or_suffix_of_suffix e (List.suffix_append m x) with e' | e'
        · exact (e'.trans (List.suffix_cons c x)).trans (List.suffix_append _ _)
        · exact (ky e').elim
      · intro e
        rcases List.suffix_or_suffix_of_suffix e (List.suffix_append m (c::x)) with e' | e'
        · rcases List.suffix_cons_iff.mp e' with rfl | e'
          · exact (ky (List.suffix_cons _ _)).elim
          · exact e'.trans (List.suffix_append _ _)
        · exact (ky ((List.suffix_cons c x).trans e')).elim
    · rw [drop_out ky, drop_out kw]

/-- An address of a premise above a conclusion root is above the matching premise root. -/
lemma not_above (h : MGood t) {w : Addr} (o : t.Occurs w)
    (sep : ∀ c, t.concl c ≠ none → ¬ y <:+ c ∧ ¬ c <:+ y) : ¬ y <:+ w := by
  intro k
  obtain ⟨c, hc, cw⟩ := MPT.exists_root h.1 o
  exact (List.suffix_or_suffix_of_suffix k cw).elim (sep c hc).1 (sep c hc).2

lemma absorb_mark (h : ∀ w, t.Occurs w → ¬ y <:+ w) : kill (P ∪ above y) t = kill P t :=
  kill_congr t _ _ fun w o => ⟨fun m => m.resolve_right (h w o), .inl⟩

lemma inputs_above (h : MGood (.un r x t)) {w : Addr} (o : t.Occurs w) :
    x <:+ w ↔ ∃ z ∈ Inputs r x, z <:+ w := by
  constructor
  · intro k
    obtain ⟨c, hc, cw⟩ := MPT.exists_root h.1.1 o
    by_cases i : c ∈ Inputs r x
    · exact ⟨c, i, cw⟩
    have n : c ≠ x := by rintro rfl; exact hc h.1.2.2
    have hc' : (MPT.un r x t).concl c ≠ none := by
      simpa only [MPT.concl, unOp_of_ne _ _ n i] using hc
    rcases List.suffix_or_suffix_of_suffix k cw with e | e
    · exact (n (h.2 _ _ h.un_seq hc' e).symm).elim
    · exact (n (h.2 _ _ hc' h.un_seq e)).elim
  · rintro ⟨z, i, k⟩
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp i
    exact (List.suffix_cons _ _).trans k

lemma left_above (h : MGood (.and x p q)) {w : Addr} (o : p.Occurs w) :
    x <:+ w ↔ 0::x <:+ w := by
  refine ⟨fun k => ?_, fun k => (List.suffix_cons _ _).trans k⟩
  obtain ⟨c, hc, cw⟩ := MPT.exists_root h.and.1.1 o
  by_cases i : c = 0::x
  · exact i ▸ cw
  obtain ⟨hc', n⟩ := and_live_left h hc i
  rcases List.suffix_or_suffix_of_suffix k cw with e | e
  · exact (n (h.2 _ _ h.and_self hc' e).symm).elim
  · exact (n (h.2 _ _ hc' h.and_self e)).elim

lemma right_above (h : MGood (.and x p q)) {w : Addr} (o : q.Occurs w) :
    x <:+ w ↔ 1::x <:+ w := by
  refine ⟨fun k => ?_, fun k => (List.suffix_cons _ _).trans k⟩
  obtain ⟨c, hc, cw⟩ := MPT.exists_root h.and.2.1 o
  by_cases i : c = 1::x
  · exact i ▸ cw
  obtain ⟨hc', n⟩ := and_live_right h hc i
  rcases List.suffix_or_suffix_of_suffix k cw with e | e
  · exact (n (h.2 _ _ h.and_self hc' e).symm).elim
  · exact (n (h.2 _ _ hc' h.and_self e)).elim

lemma sep_of_live {Γ : ASeq} (i : Incomp Γ) (hy : Γ y ≠ none) (hc : Γ c ≠ none) (n : c ≠ y) :
    ¬ y <:+ c ∧ ¬ c <:+ y :=
  ⟨fun e => n (i _ _ hy hc e).symm, fun e => n (i _ _ hc hy e)⟩

/-- **Every local rule of Theorem L becomes a chain of moves without marks.** -/
theorem kill_rule (m : Rule p q) (h : MGood p) (f : Fine P p.concl)
    (e : b' = true → mMixes p = mMixes q) :
    RE b' (kill P p) (kill P q) := by
  have g := kill_good (P := P) h
  cases m with
  | o2 b =>
    rw [kill_drop b h f]
    exact RE.single (.o2 b) g
  | ww => exact RE.single .ww g
  | wun b => exact RE.single (.wun b) g
  | wmixL => exact RE.single .wmixL g
  | wmixR => exact RE.single .wmixR g
  | wandL b => exact RE.single (.wandL b) g
  | wandR b => exact RE.single (.wandR b) g
  | o4 => exact RE.single (.o4 (by
      cases b' with
      | false => rfl
      | true => have := e rfl; simp [mMixes] at this)) g
  | o3a => exact RE.single .o3a g
  | o3b => exact RE.single .o3b g
  | o3c => exact RE.single .o3c g
  | o3d => exact RE.single .o3d g
  | m5L => exact RE.single (.m5L (by
      cases b' with
      | false => rfl
      | true => have := e rfl; simp [mMixes] at this)) g
  | m5R => exact RE.single (.m5R (by
      cases b' with
      | false => rfl
      | true => have := e rfl; simp [mMixes] at this)) g
  | m2un =>
    simp only [kill, kill_marks]
    rw [kill_congr _ (P ∪ above _) (P ∪ {w | ∃ z ∈ Inputs _ _, z <:+ w}) fun w o =>
      or_congr Iff.rfl (inputs_above h.mark o)]
    exact RE.refl _
  | m2side => exact RE.refl _
  | m2wk => exact RE.refl _
  | @m2and x p q =>
    simp only [kill]
    rw [kill_congr p (P ∪ above x) (P ∪ above (0::x)) fun w o =>
        or_congr Iff.rfl (left_above h.mark o),
      kill_congr q (P ∪ above x) (P ∪ above (1::x)) fun w o =>
        or_congr Iff.rfl (right_above h.mark o)]
    exact RE.refl _
  | @m2mixL y p q a =>
    simp only [kill]
    rw [absorb_mark (t := q) fun w o => not_above h.mark.mix.2 o fun c hc =>
      sep_of_live h.2 h.1.2 (mix_ne_none_right hc) (by
        rintro rfl; exact (h.1.1.2.2 c).elim a hc)]
    exact RE.refl _
  | @m2mixR y p q a =>
    simp only [kill]
    rw [absorb_mark (t := p) fun w o => not_above h.mark.mix.1 o fun c hc =>
      sep_of_live h.2 h.1.2 (mix_ne_none_left hc) (by
        rintro rfl; exact (h.1.1.2.2 c).elim hc a)]
    exact RE.refl _
  | @m2andL x y p q a n =>
    simp only [kill]
    have nx := (and_live_left h.mark a n).2
    rw [absorb_mark (t := q) fun w o k => ?_]
    · exact RE.refl _
    obtain ⟨c, hc, cw⟩ := MPT.exists_root h.mark.and.2.1 o
    obtain ⟨-, -, -, -, d, -, -⟩ := h.mark.and_facts
    by_cases i : c = 1::x
    · subst i
      have xw := (List.suffix_cons 1 x).trans cw
      rcases List.suffix_or_suffix_of_suffix xw k with e | e
      · exact nx (h.2 _ _ h.mark.and_self h.1.2 e).symm
      · exact nx (h.2 _ _ h.1.2 h.mark.and_self e)
    · have := sep_of_live (y := y) h.2 h.1.2 (and_live_right h.mark hc i).1 (by
        rintro rfl; exact (d c).elim a hc)
      exact (List.suffix_or_suffix_of_suffix k cw).elim this.1 this.2
  | @m2andR x y p q a n =>
    simp only [kill]
    have nx := (and_live_right h.mark a n).2
    rw [absorb_mark (t := p) fun w o k => ?_]
    · exact RE.refl _
    obtain ⟨c, hc, cw⟩ := MPT.exists_root h.mark.and.1.1 o
    obtain ⟨-, -, -, -, d, -, -⟩ := h.mark.and_facts
    by_cases i : c = 0::x
    · subst i
      have xw := (List.suffix_cons 0 x).trans cw
      rcases List.suffix_or_suffix_of_suffix xw k with e | e
      · exact nx (h.2 _ _ h.mark.and_self h.1.2 e).symm
      · exact nx (h.2 _ _ h.1.2 h.mark.and_self e)
    · have := sep_of_live (y := y) h.2 h.1.2 (and_live_left h.mark hc i).1 (by
        rintro rfl; exact (d c).elim hc a)
      exact (List.suffix_or_suffix_of_suffix k cw).elim this.1 this.2
  | m2comm => simp only [kill]; rw [Set.union_right_comm]; exact RE.refl _
  | m2idem => simp only [kill]; rw [Set.union_assoc, Set.union_self]; exact RE.refl _
  | @m3 x A p =>
    simp only [kill]
    rw [absorb_mark (t := p) fun w o => not_above h.mark.wk o fun c hc =>
      have n : c ≠ x := by rintro rfl; exact hc h.mark.1.2
      sep_of_live h.2 h.1.2 (by simpa [MPT.concl, addRoot, n] using hc) n]
    exact RE.refl _
  | @m1R x A p q =>
    exact kill_all (s := true) (kill_markFree p P) q .hole P trivial g
  | @m1L x B p q =>
    exact kill_all (s := false) (kill_markFree q P) p .hole P trivial g
  | @mTruth x =>
    have : x ∈ P ∪ above x := .inr (List.suffix_refl _)
    simp only [kill, ite_eq_left this]
    exact RE.refl _
  | @m4 x y z n b =>
    have : x ∈ P ∪ above z ∨ y ∈ P ∪ above z := by
      rcases b with rfl | rfl
      · exact .inl (.inr (List.suffix_refl _))
      · exact .inr (.inr (List.suffix_refl _))
    simp only [kill, ite_eq_left this, axPad]
    exact RE.refl _

lemma kill_ctx (e : ∀ P, Fine P p.concl → RE b' (kill P p) (kill P q)) :
    ∀ (C : Context) (P : Set Addr), MGood (C.plug p) → Fine P (C.plug p).concl →
      RE b' (kill P (C.plug p)) (kill P (C.plug q))
  | .hole, _, _, f => e _ f
  | .wk _ _ C, P, g, f => (kill_ctx e C P g.wk (f.wk g)).wk
  | .un _ _ C, P, g, f => (kill_ctx e C P g.un (f.un g)).un
  | .andL _ C _, P, g, f => (kill_ctx e C P g.and.1 (f.and g).1).andL
  | .andR _ _ C, P, g, f => (kill_ctx e C P g.and.2 (f.and g).2).andR
  | .mixL C _, P, g, f => (kill_ctx e C P g.mix.1 f.mix.1).mixL
  | .mixR _ C, P, g, f => (kill_ctx e C P g.mix.2 f.mix.2).mixR
  | .mark _ C, P, g, f => kill_ctx e C _ g.mark (f.mark g)

/-! ## Rotations -/

/-- `σ` moves the whole cone above each root of `t`. -/
def Cones (σ : Addr → Addr) (t : MPT) : Prop :=
  ∀ z, t.concl z ≠ none → ∀ l : List ℕ, σ (l ++ z) = l ++ σ z

lemma kill_moved {σ : Addr ≃ Addr} (h : MGood t) (h' : MGood (t.readdress σ)) (m : Cones σ t)
    (f : ∀ z, t.concl z ≠ none → ∀ l : List ℕ, σ (l ++ z) ∈ P ↔ l ++ z ∈ P) :
    kill P (t.readdress σ) = (kill P t).readdress σ := by
  have hσ : ∀ y, t.Principals y → ∀ d, σ (d :: y) = d :: σ y := by
    intro y hy d
    obtain ⟨z, hz, l, rfl⟩ := MPT.exists_root h.1 (MPT.occurs_of_principals hy)
    rw [m z hz l]; exact m z hz (d :: l)
  have live' (z) (hz : t.concl z ≠ none) : (t.readdress σ).concl (σ z) ≠ none := by
    rw [concl_readdress σ t hσ, Equiv.symm_apply_apply]; exact hz
  refine kill_readdress t P P h.1 (fun w o => ?_) (fun y w oy ow => ?_)
  · obtain ⟨z, hz, l, rfl⟩ := MPT.exists_root h.1 o
    exact f z hz l
  · obtain ⟨z, hz, l, rfl⟩ := MPT.exists_root h.1 oy
    obtain ⟨z', hz', l', rfl⟩ := MPT.exists_root h.1 ow
    rw [m z hz, m z' hz']
    constructor
    · intro e
      have zz : z = z' := by
        apply σ.injective
        rcases List.suffix_or_suffix_of_suffix ((List.suffix_append l (σ z)).trans e)
          (List.suffix_append l' (σ z')) with k | k
        · exact h'.2 _ _ (live' z hz) (live' z' hz') k
        · exact (h'.2 _ _ (live' z' hz') (live' z hz) k).symm
      subst zz
      exact (List.suffix_append_self_iff).mpr ((List.suffix_append_self_iff).mp e)
    · intro e
      have zz : z = z' := by
        rcases List.suffix_or_suffix_of_suffix ((List.suffix_append l z).trans e)
          (List.suffix_append l' z') with k | k
        · exact h.2 _ _ hz hz' k
        · exact (h.2 _ _ hz' hz k).symm
      subst zz
      exact (List.suffix_append_self_iff).mpr ((List.suffix_append_self_iff).mp e)

lemma input_or_apart (h : MGood (.un r x t)) (hz : t.concl z ≠ none) :
    z ∈ Inputs r x ∨ ¬ x <:+ z ∧ ¬ z <:+ x := by
  by_cases i : z ∈ Inputs r x
  · exact .inl i
  have n : z ≠ x := by rintro rfl; exact hz h.1.2.2
  exact .inr (sep_of_live h.2 h.un_seq
    (by simpa only [MPT.concl, unOp_of_ne _ _ n i] using hz) n)

lemma out_append (k : ¬ x <:+ z ∧ ¬ z <:+ x) (l : List ℕ) : ¬ x <:+ l ++ z := fun e =>
  (List.suffix_or_suffix_of_suffix e (List.suffix_append l z)).elim k.1 k.2

lemma comm_two (l : List ℕ) : commMap x (l ++ 2 :: x) = l ++ 3 :: x := by
  have := stemMap_append x (l ++ [2]) commR
  change stemMap x commR _ = _
  simpa [commR] using this

lemma comm_three (l : List ℕ) : commMap x (l ++ 3 :: x) = l ++ 2 :: x := by
  have := stemMap_append x (l ++ [3]) commR
  change stemMap x commR _ = _
  simpa [commR] using this

lemma comm_cones (h : MGood (.un .ctr x t)) : Cones (commMap x) t := by
  intro z hz l
  rcases input_or_apart h hz with i | k
  · simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at i
    rcases i with rfl | rfl
    · rw [comm_two]; exact congrArg (l ++ ·) (comm_two (x := x) []).symm
    · rw [comm_three]; exact congrArg (l ++ ·) (comm_three (x := x) []).symm
  · have e (l : List ℕ) : commMap x (l ++ z) = l ++ z := stemMap_of_not _ (out_append k l)
    rw [e]; exact congrArg (l ++ ·) (e []).symm

lemma assoc_22 (l : List ℕ) : assocMap x (l ++ 2 :: 2 :: x) = l ++ 2 :: x := by
  have := stemMap_append x (l ++ [2, 2]) assocR
  change stemMap x assocR _ = _
  simpa [assocR] using this

lemma assoc_32 (l : List ℕ) : assocMap x (l ++ 3 :: 2 :: x) = l ++ 2 :: 3 :: x := by
  have := stemMap_append x (l ++ [3, 2]) assocR
  change stemMap x assocR _ = _
  simpa [assocR] using this

lemma assoc_3 (l : List ℕ) : assocMap x (l ++ 3 :: x) = l ++ 3 :: 3 :: x := by
  have := stemMap_append x (l ++ [3]) assocR
  have k : assocR (3 :: l.reverse) = 3 :: 3 :: l.reverse := by
    cases l.reverse <;> simp [assocR]
  change stemMap x assocR _ = _
  simpa [k] using this

lemma assoc_roots (h : MGood (.un .ctr x (.un .ctr (2 :: x) t))) (hz : t.concl z ≠ none) :
    z = 2 :: 2 :: x ∨ z = 3 :: 2 :: x ∨ z = 3 :: x ∨ ¬ x <:+ z ∧ ¬ z <:+ x := by
  by_cases i : z ∈ Inputs .ctr (2 :: x)
  · simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at i
    exact i.imp_right .inl
  have n : z ≠ 2 :: x := by rintro rfl; exact hz h.un.1.2.2
  have hz' : (MPT.un .ctr (2 :: x) t).concl z ≠ none := by
    simpa only [MPT.concl, unOp_of_ne _ _ n i] using hz
  rcases input_or_apart h hz' with i | k
  · simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at i
    exact .inr (.inr (.inl (i.resolve_left n)))
  · exact .inr (.inr (.inr k))

lemma assoc_cones (h : MGood (.un .ctr x (.un .ctr (2 :: x) t))) : Cones (assocMap x) t := by
  intro z hz l
  rcases assoc_roots h hz with rfl | rfl | rfl | k
  · rw [assoc_22]; exact congrArg (l ++ ·) (assoc_22 (x := x) []).symm
  · rw [assoc_32]; exact congrArg (l ++ ·) (assoc_32 (x := x) []).symm
  · rw [assoc_3]; exact congrArg (l ++ ·) (assoc_3 (x := x) []).symm
  · have e (l : List ℕ) : assocMap x (l ++ z) = l ++ z := stemMap_of_not _ (out_append k l)
    rw [e]; exact congrArg (l ++ ·) (e []).symm

lemma fine_shift {Γ : ASeq} (f : Fine P Γ) (hx : Γ x ≠ none) {v w : Addr} (a : x <:+ v)
    (b : x <:+ w) : v ∈ P ↔ w ∈ P := (f x hx v a).trans (f x hx w b).symm

lemma kill_comm (h : MGood (.un .ctr x t)) (f : Fine P (MPT.un .ctr x t).concl) :
    kill P (t.readdress (commMap x)) = (kill P t).readdress (commMap x) := by
  refine kill_moved h.un (Rotation.good (.ctrComm h)).un (comm_cones h) fun z hz l => ?_
  have s (d : ℕ) : x <:+ l ++ d :: x := (List.suffix_cons _ _).trans (List.suffix_append _ _)
  rcases input_or_apart h hz with i | k
  · simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at i
    rcases i with rfl | rfl
    · rw [comm_two]; exact fine_shift f h.un_seq (s 3) (s 2)
    · rw [comm_three]; exact fine_shift f h.un_seq (s 2) (s 3)
  · rw [show commMap x (l ++ z) = l ++ z from stemMap_of_not _ (out_append k l)]

lemma kill_assoc (h : MGood (.un .ctr x (.un .ctr (2 :: x) t)))
    (f : Fine P (MPT.un .ctr x (.un .ctr (2 :: x) t)).concl) :
    kill P (t.readdress (assocMap x)) = (kill P t).readdress (assocMap x) := by
  refine kill_moved h.un.un (Rotation.good (.ctrAssoc h)).un.un (assoc_cones h) fun z hz l => ?_
  have s (d : ℕ) : x <:+ l ++ d :: x := (List.suffix_cons _ _).trans (List.suffix_append _ _)
  have s' (d e : ℕ) : x <:+ l ++ d :: e :: x :=
    ((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans (List.suffix_append _ _)
  rcases assoc_roots h hz with rfl | rfl | rfl | k
  · rw [assoc_22]; exact fine_shift f h.un_seq (s 2) (s' 2 2)
  · rw [assoc_32]; exact fine_shift f h.un_seq (s' 2 3) (s' 3 2)
  · rw [assoc_3]; exact fine_shift f h.un_seq (s' 3 3) (s 3)
  · rw [show assocMap x (l ++ z) = l ++ z from stemMap_of_not _ (out_append k l)]

/-- `kill` commutes with every rotation. -/
theorem kill_rotation (m : Rotation p q) (h : MGood p) (f : Fine P p.concl) :
    Rotation (kill P p) (kill P q) := by
  have g := kill_good (P := P) h
  cases m with
  | uu i _ => exact .uu i g
  | mixL _ => exact .mixL g
  | mixR _ => exact .mixR g
  | andL i _ => exact .andL i g
  | andR i _ => exact .andR i g
  | aa00 i l _ => exact .aa00 i (by rwa [(kill_spec _ P h.and.1.and.1.1).2]) g
  | aa01 i l _ => exact .aa01 i (by rwa [(kill_spec _ P h.and.1.and.2.1).2]) g
  | aa10 i l _ => exact .aa10 i (by rwa [(kill_spec _ P h.and.2.and.1.1).2]) g
  | aa11 i l _ => exact .aa11 i (by rwa [(kill_spec _ P h.and.2.and.2.1).2]) g
  | ma00 _ => exact .ma00 g
  | ma01 _ => exact .ma01 g
  | ma10 _ => exact .ma10 g
  | ma11 _ => exact .ma11 g
  | mixComm _ => exact .mixComm g
  | mixAssoc _ => exact .mixAssoc g
  | ctrComm _ => simp only [kill] at g ⊢; rw [kill_comm h f]; exact .ctrComm g
  | ctrAssoc _ => simp only [kill] at g ⊢; rw [kill_assoc h f]; exact .ctrAssoc g

/-! ## Marked paths -/

lemma kill_step {b : Bool} (m : Step b p q) : MGood p → ∀ P : Set Addr, Fine P p.concl →
    (b' = true → mMixes p = mMixes q) → RE b' (kill P p) (kill P q) := by
  induction m with
  | localRule m _ => exact fun h P f e => kill_rule m h f e
  | perm m => exact fun h P f _ => RE.rot (kill_rotation m h f)
  | @ctx b p q C _ ih =>
    intro h P f e
    have e' : b' = true → mMixes p = mMixes q := fun k => by
      have := e k; rw [(C.counts (p := p)).1, (C.counts (p := q)).1] at this; omega
    exact kill_ctx (fun P f => ih (Context.good h) P f e') C P h f

lemma kill_mfStep (m : MFStep p q) : MGood p → ∀ P : Set Addr, Fine P p.concl →
    (b' = true → mMixes p = mMixes q) → RE b' (kill P p) (kill P q) := by
  induction m with
  | old m => exact kill_step m
  | @left x A B p _ =>
    exact fun h P _ _ => RE.single (.wipe (s := true)) (kill_good (P := P) h)
  | @right x A B p _ =>
    exact fun h P _ _ => RE.single (.wipe (s := false)) (kill_good (P := P) h)
  | @ctx p q C _ ih =>
    intro h P f e
    have e' : b' = true → mMixes p = mMixes q := fun k => by
      have := e k; rw [(C.counts (p := p)).1, (C.counts (p := q)).1] at this; omega
    exact kill_ctx (fun P f => ih (Context.good h) P f e') C P h f

/-- **A Mix-free marked path becomes a chain of moves without marks and without Mix.** -/
theorem kill_path {p q : WPT} {Γ : ASeq} (e : MFPath Γ (embed p) (embed q)) :
    RE true (embed p) (embed q) := by
  obtain ⟨_, _, e⟩ := e
  have k : ∀ x y : {a // MProves a Γ ∧ mMixes a = 0},
      Relation.EqvGen (fun a b : {a // MProves a Γ ∧ mMixes a = 0} => MFStep a.val b.val) x y →
      RE true (kill ∅ x.val) (kill ∅ y.val) := by
    intro x y e
    induction e with
    | rel a b m =>
      exact kill_mfStep m a.2.1.good ∅ (by intro z _ w _; simp) fun _ => a.2.2.trans b.2.2.symm
    | refl => exact RE.refl _
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  simpa only [kill_empty] using k _ _ e

/-- With Mix every marked chain has such an image, for `b' = false`. -/
theorem kill_steps {b : Bool} (e : Steps b p q) : MGood p → ∀ P, Fine P p.concl →
    RE false (kill P p) (kill P q) := by
  induction e with
  | rel _ _ m => exact fun h P f => kill_step m h P f (fun k => nomatch k)
  | refl => exact fun _ _ _ => RE.refl _
  | symm _ _ e i =>
    intro h P f
    have h' := (Steps.symm e).good h
    exact (i h' P (by rwa [Steps.structural e |>.2])).symm
  | trans _ _ _ e _ i j =>
    intro h P f
    exact (i h P f).trans (j (Steps.good e h) P (by rwa [← (Steps.structural e).2]))


end PWS.LKStar.Units.Structural.Weak.Marked.Raw
