import ProofsWithoutSyntax.LKStarG9RawKill

/-! # G9c, part 4: collection by moves without marks

`kill P t` erases the marks of a marked derivation and replaces every axiom that they
reach by two weakenings over `∗`. Every local rule of Theorem L becomes a sequence of
moves without marks (`kill_rule`). M1 becomes `kill_all`, by one use of `kill_one` for
each axiom. The result is `collect`: every ordinary LK*W proof is joined to its collected
proof by `RStep`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Raw

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Full.Raw (swap live conjOf)
open PWS.LKStar.Weak.Marked.Free (and_live_left and_live_right mark_good)

variable {t p q u v w ρ : MPT} {x y z a b c : Addr} {A B F : Formula} {r : URule}
  {s : Bool} {K : Context} {n : ℕ} {P Q : Set Addr} {l : List Addr}

/-- The addresses at or above `x`. -/
def above (x : Addr) : Set Addr := {w | x <:+ w}

lemma mem_above {x w : Addr} : w ∈ above x ↔ x <:+ w := Iff.rfl

/-- Erase marks and the axioms with an end in `P` or above a mark. -/
def kill : Set Addr → MPT → MPT
  | P, .ax x y n => if x ∈ P ∨ y ∈ P then axPad x y n else .ax x y n
  | P, .un r x t => .un r x (kill P t)
  | P, .and x t u => .and x (kill P t) (kill P u)
  | P, .mix t u => .mix (kill P t) (kill P u)
  | P, .wk x A t => .wk x A (kill P t)
  | _, .star => .star
  | P, .mark x t => kill (P ∪ above x) t

lemma kill_markFree : ∀ (t : MPT) (P : Set Addr), (kill P t).MarkFree
  | .ax x y n, P => by simp only [kill]; split <;> trivial
  | .un _ _ t, P | .wk _ _ t, P => kill_markFree t P
  | .and _ t u, P | .mix t u, P => ⟨kill_markFree t P, kill_markFree u P⟩
  | .star, _ => trivial
  | .mark x t, P => kill_markFree t _

lemma axPad_concl (e : x ≠ y) : (axPad x y n).concl = (MPT.ax x y n).concl :=
  (axAt_concl (β := false) e).symm

lemma kill_spec : ∀ (t : MPT) (P : Set Addr), t.WF → (kill P t).WF ∧ (kill P t).concl = t.concl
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
    REq (dead s x A ρ (K.plug (kill P t)))
      (dead s x A ρ (K.plug (kill (P ∪ above (live s :: x)) t)))
  | .star, K, P, _, _ => REq.refl _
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
  | .ax a b n, K, P, k, g => by
    by_cases m : a ∈ P ∨ b ∈ P
    · have m' : a ∈ P ∪ above (live s :: x) ∨ b ∈ P ∪ above (live s :: x) :=
        m.imp Or.inl Or.inl
      simp only [kill, ite_eq_left m, ite_eq_left m']
      exact REq.refl _
    simp only [kill, ite_eq_right m] at g ⊢
    by_cases ha : live s :: x <:+ a
    · rw [ite_eq_left (.inl (.inr ha))]
      exact kill_one (β := false) kρ k g ha
    by_cases hb : live s :: x <:+ b
    · rw [ite_eq_left (.inr (.inr hb))]
      have e := kill_one (a := b) (b := a) (β := true) kρ k g hb
      refine e.trans ?_
      have g' := e.good g
      exact ((REq.single .ww (Context.good (dead_parts g').1)).ctx K).dead
    · have m' : ¬ (a ∈ P ∪ above (live s :: x) ∨ b ∈ P ∪ above (live s :: x)) := by
        rintro ((h | h) | (h | h))
        · exact m (.inl h)
        · exact ha h
        · exact m (.inr h)
        · exact hb h
      rw [ite_eq_right m']; exact REq.refl _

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
theorem kill_rule (m : Rule p q) (h : MGood p) (f : Fine P p.concl) :
    REq (kill P p) (kill P q) := by
  have g := kill_good (P := P) h
  cases m with
  | o2 b =>
    rw [kill_drop b h f]
    exact REq.single (.o2 b) g
  | ww => exact REq.single .ww g
  | wun b => exact REq.single (.wun b) g
  | wmixL => exact REq.single .wmixL g
  | wmixR => exact REq.single .wmixR g
  | wandL b => exact REq.single (.wandL b) g
  | wandR b => exact REq.single (.wandR b) g
  | o4 => exact REq.single .o4 g
  | o3a => exact REq.single .o3a g
  | o3b => exact REq.single .o3b g
  | o3c => exact REq.single .o3c g
  | o3d => exact REq.single .o3d g
  | m5L => exact REq.single .m5L g
  | m5R => exact REq.single .m5R g
  | m2un =>
    simp only [kill, kill_marks]
    rw [kill_congr _ (P ∪ above _) (P ∪ {w | ∃ z ∈ Inputs _ _, z <:+ w}) fun w o =>
      or_congr Iff.rfl (inputs_above h.mark o)]
    exact REq.refl _
  | m2side => exact REq.refl _
  | m2wk => exact REq.refl _
  | @m2and x p q =>
    simp only [kill]
    rw [kill_congr p (P ∪ above x) (P ∪ above (0::x)) fun w o =>
        or_congr Iff.rfl (left_above h.mark o),
      kill_congr q (P ∪ above x) (P ∪ above (1::x)) fun w o =>
        or_congr Iff.rfl (right_above h.mark o)]
    exact REq.refl _
  | @m2mixL y p q a =>
    simp only [kill]
    rw [absorb_mark (t := q) fun w o => not_above h.mark.mix.2 o fun c hc =>
      sep_of_live h.2 h.1.2 (mix_ne_none_right hc) (by
        rintro rfl; exact (h.1.1.2.2 c).elim a hc)]
    exact REq.refl _
  | @m2mixR y p q a =>
    simp only [kill]
    rw [absorb_mark (t := p) fun w o => not_above h.mark.mix.1 o fun c hc =>
      sep_of_live h.2 h.1.2 (mix_ne_none_left hc) (by
        rintro rfl; exact (h.1.1.2.2 c).elim hc a)]
    exact REq.refl _
  | @m2andL x y p q a n =>
    simp only [kill]
    have nx := (and_live_left h.mark a n).2
    rw [absorb_mark (t := q) fun w o k => ?_]
    · exact REq.refl _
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
    · exact REq.refl _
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
  | m2comm => simp only [kill]; rw [Set.union_right_comm]; exact REq.refl _
  | m2idem => simp only [kill]; rw [Set.union_assoc, Set.union_self]; exact REq.refl _
  | @m3 x A p =>
    simp only [kill]
    rw [absorb_mark (t := p) fun w o => not_above h.mark.wk o fun c hc =>
      have n : c ≠ x := by rintro rfl; exact hc h.mark.1.2
      sep_of_live h.2 h.1.2 (by simpa [MPT.concl, addRoot, n] using hc) n]
    exact REq.refl _
  | @m1R x A p q =>
    exact kill_all (s := true) (kill_markFree p P) q .hole P trivial g
  | @m1L x B p q =>
    exact kill_all (s := false) (kill_markFree q P) p .hole P trivial g
  | @m4 x y z n b =>
    have : x ∈ P ∪ above z ∨ y ∈ P ∪ above z := by
      rcases b with rfl | rfl
      · exact .inl (.inr (List.suffix_refl _))
      · exact .inr (.inr (List.suffix_refl _))
    simp only [kill, ite_eq_left this, axPad]
    exact REq.refl _

lemma kill_ctx (e : ∀ P, Fine P p.concl → REq (kill P p) (kill P q)) :
    ∀ (C : Context) (P : Set Addr), MGood (C.plug p) → Fine P (C.plug p).concl →
      REq (kill P (C.plug p)) (kill P (C.plug q))
  | .hole, _, _, f => e _ f
  | .wk _ _ C, P, g, f => (kill_ctx e C P g.wk (f.wk g)).wk
  | .un _ _ C, P, g, f => (kill_ctx e C P g.un (f.un g)).un
  | .andL _ C _, P, g, f => (kill_ctx e C P g.and.1 (f.and g).1).andL
  | .andR _ _ C, P, g, f => (kill_ctx e C P g.and.2 (f.and g).2).andR
  | .mixL C _, P, g, f => (kill_ctx e C P g.mix.1 f.mix.1).mixL
  | .mixR _ C, P, g, f => (kill_ctx e C P g.mix.2 f.mix.2).mixR
  | .mark _ C, P, g, f => kill_ctx e C _ g.mark (f.mark g)

lemma kill_step (m : Step false p q) : MGood p → ∀ P : Set Addr, Fine P p.concl →
    REq (kill P p) (kill P q) := by
  generalize hb : false = b at m
  induction m with
  | localRule m _ => exact fun h P f => kill_rule m h f
  | perm => cases hb
  | ctx C _ ih => exact fun h P f => kill_ctx (fun P f => ih hb (Context.good h) P f) C P h f

lemma kill_steps (e : LocalEq p q) : MGood p → ∀ P, Fine P p.concl →
    REq (kill P p) (kill P q) := by
  induction e with
  | rel _ _ m => exact kill_step m
  | refl => exact fun _ _ _ => REq.refl _
  | symm _ _ e i =>
    intro h P f
    have h' := (Steps.symm e).good h
    exact (i h' P (by rwa [Steps.structural e |>.2])).symm
  | trans _ _ _ e _ i j =>
    intro h P f
    exact (i h P f).trans (j (Steps.good e h) P (by rwa [← (Steps.structural e).2]))

/-- **Collection without marks.** -/
theorem collect {u : WPT} (h : WGood u) : REq (embed u) (embed (gc u)) := by
  have := kill_steps (theoremL h) ((embed_good u).mpr h) ∅ (by intro z _ w _; simp)
  rwa [kill_empty, kill_empty] at this

variable {p' q' : WPT} {Γ : ASeq}

lemma embed_move (m : Weak.Move p' q') : REq (embed p') (embed q') := by
  induction m with
  | root r => exact REq.rot (embed_rotation r)
  | gc h => exact collect h
  | wk _ ih => exact ih.wk
  | un _ ih => exact ih.un
  | andL _ ih => exact ih.andL
  | andR _ ih => exact ih.andR
  | mixL _ ih => exact ih.mixL
  | mixR _ ih => exact ih.mixR

theorem embed_excEq (m : ExcEq p' q') : REq (embed p') (embed q') := by
  induction m with
  | rel _ _ e => exact embed_move e
  | refl => exact REq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end PWS.LKStar.Weak.Marked.Raw
