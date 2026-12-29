import ProofsWithoutSyntax.LKStarUnitRawStep

/-! # Raw moves with units: one dead axiom

`kill_one` removes a literal axiom above the live conjunct of a dead conjunction, and `kill_truth`
a truth axiom. In the second case the weakened copy is opened at an occurrence of ⊤, and after the
exchange the truth axiom lies over a dead conjunct of width one. -/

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

/-! ## Copies of a conjunction -/

lemma undo (h : MGood p) (m : p.concl x = some (conjOf s A B)) (b : bound p < N) :
    MGood (.un .ctr x (.wk (2::x) (conjOf s A B) (p.readdress (pushCopy x N)))) ∧
      RE b' (.un .ctr x (.wk (2::x) (conjOf s A B) (p.readdress (pushCopy x N)))) p := by
  obtain ⟨A', B', e⟩ : ∃ A' B', conjOf s A B = .conj A' B' := by
    cases s
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  rw [e] at m ⊢
  have w := pushed_good h m b
  refine ⟨w, ?_⟩
  have E := RE.single (b' := b') (.o2 (c := 3) (.inl ⟨rfl, rfl⟩)) w
  have d := (only_copy (c := 3) (.inl ⟨rfl, rfl⟩) w).1
  have a := drop_children w.un.wk d
  have k : p.concl x ≠ none := by simp [m]
  have child := respects_push h k b
  have pri (y) (o : p.Principals y) :
      (p.readdress (pushCopy x N)).Principals (pushCopy x N y) := by
    clear h w E d a m k b child
    induction p <;> simp only [MPT.readdress, MPT.Principals, Equiv.apply_eq_iff_eq] at * <;> tauto
  have i : p.readdress id = p := by
    clear h w E d a m k b child pri
    induction p <;> simp [MPT.readdress, *]
  have eq : (p.readdress (pushCopy x N)).readdress (dropCopy x 3) = p := by
    rw [readdress_twice]
    refine Eq.trans ?_ i
    apply readdress_congr h.1 _ (fun _ _ _ => rfl)
    · intro y v
      change dropCopy x 3 (pushCopy x N y) = y
      by_cases f : x <:+ y
      · rw [← h.2 x y k v f, push_main]
        exact drop_append x 3 []
      rw [push_out N f, drop_out f]
    intro y o j
    simp only [Function.comp_apply, child y o j, a _ (pri y o)]
  rw [eq] at E
  exact E

lemma dead_readdress {σ : Addr → Addr} (k : ∀ d : ℕ, σ (d::x) = d :: σ x) :
    (dead s x A ρ h).readdress σ = dead s (σ x) A (ρ.readdress σ) (h.readdress σ) := by
  cases s <;> simp [dead, MPT.readdress, k]

lemma dead_concl (m : h.concl (live s :: x) = some B) :
    (dead s x A ρ h).concl x = some (conjOf s A B) := by
  cases s
  · have m' : h.concl (0::x) = some B := m
    simp [dead, conjOf, MPT.concl, andSeq, andV, addRoot, m']
  · have m' : h.concl (1::x) = some B := m
    simp [dead, conjOf, MPT.concl, andSeq, andV, addRoot, m']

@[simp] lemma axAt_readdress (σ : Addr → Addr) :
    (axAt a b n β).readdress σ = axAt (σ a) (σ b) n β := by cases β <;> rfl

@[simp] lemma axAt_markFree : (axAt a b n β).MarkFree := by cases β <;> trivial

lemma axAt_wf : (axAt a b n β).WF ↔ a ≠ b := by
  cases β
  · rfl
  · exact ne_comm

lemma axAt_concl (e : a ≠ b) : (axAt a b n β).concl =
    (MPT.wk a (.lit n β) (.wk b (.lit n (!β)) .star)).concl := by
  cases β <;> funext z <;> by_cases h : z = a <;> by_cases k : z = b <;>
    simp_all [axAt, MPT.concl, axOp, addRoot]

/-- Two weakenings over `∗` in place of an axiom. -/
def pad (a b : Addr) (n : ℕ) (β : Bool) : MPT :=
  .wk a (.lit n β) (.wk b (.lit n (!β)) .star)

lemma pad_wf : (pad a b n β).WF ↔ a ≠ b := by
  simp only [pad, MPT.WF, MPT.concl, addRoot, true_and]
  by_cases e : a = b <;> simp [e]

lemma pad_plug (e : a ≠ b) :
    (K.plug (axAt a b n β)).concl = (K.plug (pad a b n β)).concl ∧
      (MGood (K.plug (axAt a b n β)) ↔ MGood (K.plug (pad a b n β))) := by
  have c := axAt_concl (n := n) (β := β) e
  exact ⟨plug_concl K c, plug_good K c (iff_of_true (axAt_wf.mpr e) (pad_wf.mpr e))⟩

/-- A leaf formula of the hole is a leaf of the conclusion formula below it. -/
theorem leafy_root (k : K.MarkFree) (g : MGood (K.plug t)) (l : t.concl a = some L)
    (hL : Leafy L L) : ∃ z B, (K.plug t).concl z = some B ∧ z <:+ a ∧ Leafy L B := by
  induction K with
  | hole => exact ⟨a, _, l, List.suffix_refl _, hL⟩
  | mark => exact k.elim
  | wk x F C ih =>
    obtain ⟨z, B, e, sf, lf⟩ := ih k g.wk
    have n : z ≠ x := by rintro rfl; rw [show (C.plug t).concl z = none from g.1.2] at e; cases e
    exact ⟨z, B, by simpa [Context.plug, MPT.concl, addRoot, n] using e, sf, lf⟩
  | mixL C q ih =>
    obtain ⟨z, B, e, sf, lf⟩ := ih k.1 g.mix.1
    exact ⟨z, B, by simp [Context.plug, MPT.concl, mixOp, e], sf, lf⟩
  | mixR p C ih =>
    obtain ⟨z, B, e, sf, lf⟩ := ih k.2 g.mix.2
    have : p.concl z = none := (g.1.2.2 z).resolve_right (by simp [e])
    exact ⟨z, B, by simp [Context.plug, MPT.concl, mixOp, e, this], sf, lf⟩
  | andL x C q ih =>
    obtain ⟨z, B, e, sf, lf⟩ := ih k.1 g.and.1
    obtain ⟨_, h1, px, _, d, p1, _⟩ := g.and_facts
    by_cases i : z = 0::x
    · subst i
      obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.mp h1
      exact ⟨x, .conj B D, by simp [Context.plug, MPT.concl, andSeq, andV, e, hD],
        (List.suffix_cons _ _).trans sf, .inl lf⟩
    · have nx : z ≠ x := by rintro rfl; rw [px] at e; cases e
      have n1 : z ≠ 1::x := by rintro rfl; rw [p1] at e; cases e
      exact ⟨z, B, by simp [Context.plug, MPT.concl, andOp, nx, i, n1, e], sf, lf⟩
  | andR x p C ih =>
    obtain ⟨z, B, e, sf, lf⟩ := ih k.2 g.and.2
    obtain ⟨h0, _, _, qx, d, _, q0⟩ := g.and_facts
    by_cases i : z = 1::x
    · subst i
      obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.mp h0
      exact ⟨x, .conj D B, by simp [Context.plug, MPT.concl, andSeq, andV, e, hD],
        (List.suffix_cons _ _).trans sf, .inr lf⟩
    · have nx : z ≠ x := by rintro rfl; rw [qx] at e; cases e
      have n0 : z ≠ 0::x := by rintro rfl; rw [q0] at e; cases e
      have : p.concl z = none := (d z).resolve_right (by simp [e])
      exact ⟨z, B, by simp [Context.plug, MPT.concl, andOp, nx, i, n0, e, this], sf, lf⟩
  | un r x C ih =>
    obtain ⟨z, B, e, sf, lf⟩ := ih k g.un
    by_cases i : z ∈ Inputs r x
    · obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp g.1.2.1
      have sz : x <:+ z := by
        obtain ⟨d, -, rfl⟩ := List.mem_map.mp i; exact List.suffix_cons _ _
      refine ⟨x, F, by simpa [Context.plug, MPT.concl] using hF, sz.trans sf, ?_⟩
      cases r with
      | or₀ D =>
        obtain rfl : z = 0::x := by simpa [Inputs, URule.digits] using i
        simp only [URule.seq, e, Option.map_some, Option.some.injEq] at hF
        subst hF; exact .inl lf
      | or₁ D =>
        obtain rfl : z = 1::x := by simpa [Inputs, URule.digits] using i
        simp only [URule.seq, e, Option.map_some, Option.some.injEq] at hF
        subst hF; exact .inr lf
      | or₂ =>
        have i' : z = 0::x ∨ z = 1::x := by simpa [Inputs, URule.digits] using i
        rcases i' with rfl | rfl
        · rcases hD : (C.plug t).concl (1::x) with _ | D
          · simp [URule.seq, e, hD] at hF
          · simp only [URule.seq, e, hD, Option.some.injEq] at hF
            subst hF; exact .inl lf
        · rcases hD : (C.plug t).concl (0::x) with _ | D
          · simp [URule.seq, e, hD] at hF
          · simp only [URule.seq, e, hD, Option.some.injEq] at hF
            subst hF; exact .inr lf
      | ctr =>
        obtain ⟨D, e2, e3, _⟩ := ctr_seq_ne_none g.1.2.1
        have i' : z = 2::x ∨ z = 3::x := by simpa [Inputs, URule.digits] using i
        have hD : D = B := by
          rcases i' with rfl | rfl
          · exact Option.some.inj (e2.symm.trans e)
          · exact Option.some.inj (e3.symm.trans e)
        subst hD
        have : F = D := by
          simp only [URule.seq, e2, e3] at hF
          split_ifs at hF
          · exact (Option.some.inj hF).symm
        rw [this]; exact lf
    · have nx : z ≠ x := by
        rintro rfl; rw [show (C.plug t).concl z = none from g.1.2.2] at e; cases e
      exact ⟨z, B, by simpa only [Context.plug, MPT.concl, unOp_of_ne _ _ nx i] using e, sf, lf⟩

def comp : Context → Context → Context
  | .hole, D => D
  | .wk x A C, D => .wk x A (comp C D)
  | .un r x C, D => .un r x (comp C D)
  | .andL x C q, D => .andL x (comp C D) q
  | .andR x p C, D => .andR x p (comp C D)
  | .mixL C q, D => .mixL (comp C D) q
  | .mixR p C, D => .mixR p (comp C D)
  | .mark x C, D => .mark x (comp C D)

lemma plug_comp (C D : Context) (t : MPT) : (comp C D).plug t = C.plug (D.plug t) := by
  induction C <;> simp_all [comp, Context.plug]

lemma comp_markFree {C D : Context} : (comp C D).MarkFree ↔ C.MarkFree ∧ D.MarkFree := by
  induction C <;> simp_all [comp, Context.MarkFree] <;> tauto

lemma deadC_markFree : (deadC s x A ρ K).MarkFree ↔ ρ.MarkFree ∧ K.MarkFree := by
  cases s <;> simp [deadC, Context.MarkFree, MPT.MarkFree, and_comm]

/-! ## One axiom -/

/-- The part of the argument between the two uses of O2. -/
theorem kill_copy (kρ : ρ.MarkFree) (kK : K.MarkFree)
    (g : MGood (.un .ctr x (.wk (2::x) (conjOf s A B)
      (dead s (3::x) A ρ (K.plug (axAt a b n β))))))
    (sf : live s :: 3 :: x <:+ a) (lf : Leafy (.lit n β) B) :
    RE b' (.un .ctr x (.wk (2::x) (conjOf s A B) (dead s (3::x) A ρ (K.plug (axAt a b n β)))))
      (.un .ctr x (.wk (2::x) (conjOf s A B) (dead s (3::x) A ρ (K.plug (pad a b n β))))) := by
  let z : Addr := live s :: 2 :: x
  let ℓ : Formula := .lit n β
  let ℓ' : Formula := .lit n (!β)
  have ab : a ≠ b := axAt_wf.mp (Context.good (dead_parts g.un.wk).1).1
  -- open the weakened copy and bring its live conjunct to the axiom
  have e₁ := open_dead (b' := b') (s := s) (A := A) (B := B) g.un
  have g₁ : MGood (.wk z B (dead s (3::x) A ρ (K.plug (axAt a b n β)))) :=
    (dead_parts (e₁.good g.un)).1
  have e₂ : RE b' (.wk z B (dead s (3::x) A ρ (K.plug (axAt a b n β))))
      (dead s (3::x) A ρ (.wk z B (K.plug (axAt a b n β)))) := by
    have := wk_into (b' := b') (K := deadC s (3::x) A ρ .hole) (z := z) (F := B)
      (t := K.plug (axAt a b n β)) (deadC_markFree.mpr ⟨kρ, trivial⟩)
      (by rwa [deadC_plug])
    simpa only [deadC_plug, Context.plug] using this
  have g₂ := (dead_parts (e₂.good g₁)).1
  have e₃ := wk_into (b' := b') (K := K) kK g₂
  have g₃ := Context.good (e₃.good g₂)
  obtain ⟨T, c, ⟨kT, mT⟩, zc, tw⟩ := tower b' ℓ B z lf
  have e₄ := tw _ g₃
  -- the exchanged tree
  let h : MPT := (comp K T).plug (.wk c ℓ (axAt a b n β))
  have eh : RE b' (.wk z B (K.plug (axAt a b n β))) h := by
    simp only [h, plug_comp]; exact e₃.trans (e₄.ctx K)
  have E₁ : RE b' (.un .ctr x (.wk (2::x) (conjOf s A B) (dead s (3::x) A ρ (K.plug (axAt a b n β)))))
      (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ h))) :=
    (e₁.trans ((e₂.trans eh.dead).dead)).un
  have G₁ := E₁.good g
  have gh : MGood h := eh.good g₂
  have cb : c ≠ b ∧ c ≠ a := by
    have k := (Context.good (C := comp K T) gh).1.2
    rw [axAt_concl ab] at k
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · by_cases e : c = a <;> simp [MPT.concl, addRoot, e] at k
    · simp [MPT.concl, addRoot] at k
  have kKT : (comp K T).MarkFree := comp_markFree.mpr ⟨kK, kT⟩
  have inner : (MPT.wk c ℓ (axAt a b n β)).concl = (MPT.wk a ℓ (axAt c b n β)).concl := by
    funext w
    simp only [MPT.concl, addRoot, axAt_concl ab, axAt_concl cb.1]
    by_cases i : w = c
    · subst i; simp [ℓ, cb.2]
    · by_cases j : w = a
      · subst j; simp [ℓ, i]
      · simp [i, j]
  have hs : h.readdress (swap c a) = (comp K T).plug (.wk a ℓ (axAt c b n β)) := by
    have fc := root_fresh kKT gh (z := c) (by simp [MPT.concl, addRoot])
    have fa := root_fresh kKT gh (z := a) (by
      simp only [MPT.concl, addRoot, axAt_concl ab]
      by_cases e : a = c <;> simp [e])
    simp only [h]
    rw [plug_readdress, context_fixed kKT (fun w hw => swap_of_ne
      (by rintro rfl; exact fc _ hw (List.suffix_refl _))
      (by rintro rfl; exact fa _ hw (List.suffix_refl _)))]
    simp only [MPT.readdress, axAt_readdress, swap_left, swap_right,
      swap_of_ne cb.1.symm ab.symm]
  let h' : MPT := (comp K T).plug (.wk a ℓ (axAt c b n β))
  have ch : h.concl = h'.concl := plug_concl _ inner
  have wh : MGood h ↔ MGood h' := by
    refine plug_good _ inner (iff_of_true (Context.good (C := comp K T) gh).1 ⟨axAt_wf.mpr cb.1, ?_⟩)
    rw [axAt_concl cb.1]; simp [MPT.concl, addRoot, cb.2.symm, ab]
  let D : Context := .un .ctr x (deadC s (2::x) A .star (deadC s (3::x) A ρ .hole))
  have hD (t : MPT) : D.plug t = .un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ t)) := by
    simp only [D, Context.plug, deadC_plug]
  have hz : h.concl z = some B := by
    rw [← eh.structural.2]; simp [MPT.concl, addRoot]
  have G₂ : MGood (D.plug h') := by
    refine (plug_good D ch (iff_of_true gh.1 (wh.mp gh).1)).mp ?_
    rw [hD]; exact G₁
  have E₂ : RE b' (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ h)))
      (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ h'))) := by
    have X := XRule.exch (s := s) (x := x) (a := c) (b := a) (A := A) (ρ := .star) (ρ' := ρ)
      (h := h) (by rw [show live s :: 2 :: x = z from rfl, hz]; simp) zc sf
    rw [hs] at X
    refine RE.one (.ext X G₁ (by rw [← hD]; exact G₂) ?_)
    rw [← hD, ← hD]; exact plug_concl D ch
  -- the axiom is now alone over the first copy
  let u : MPT := T.plug (axAt c b n β)
  let t₀ : MPT := .wk b ℓ' .star
  have gzp : MGood (.wk z B (pad a b n β)) := by
    have k := g₃
    have cc : (MPT.wk z B (axAt a b n β)).concl = (MPT.wk z B (pad a b n β)).concl := by
      simp only [MPT.concl]; rw [axAt_concl ab]; rfl
    refine ⟨⟨pad_wf.mpr ab, ?_⟩, by rw [← cc]; exact k.2⟩
    have := k.1.2
    rwa [axAt_concl ab] at this
  have gsw := (RE.single (b' := b') .ww gzp).good gzp
  have gz₀ : MGood (.wk z B t₀) := gsw.wk
  have tu := (tw t₀ gz₀)
  have cu₀ : (axAt c b n β).concl = (MPT.wk c ℓ t₀).concl := axAt_concl cb.1
  have cu : u.concl = (MPT.wk z B t₀).concl := by
    rw [tu.structural.2]; exact plug_concl T cu₀
  have gu : MGood u := (plug_good T cu₀ (iff_of_true (axAt_wf.mpr cb.1)
    (Context.good (tu.good gz₀)).1)).mpr (tu.good gz₀)
  have gau : MGood (.wk a ℓ u) := by
    have cc : (MPT.wk a ℓ u).concl = (MPT.wk a ℓ (.wk z B t₀)).concl := by
      simp only [MPT.concl]; rw [cu]; rfl
    exact ⟨⟨gu.1, by rw [cu]; exact gsw.1.2⟩, by rw [cc]; exact gsw.2⟩
  have E₃ : RE b' (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ h')))
      (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ (K.plug (.wk a ℓ u))))) := by
    have := ((wk_into (b' := b') kT gau).ctx K).symm.dead (s := s) (x := 3::x) (A := A) (ρ := ρ)
    refine RE.un (RE.dead ?_)
    simpa only [h', plug_comp] using this
  have G₃ := E₃.good (by rw [← hD]; exact G₂)
  let L : Context := deadC s (3::x) A ρ (comp K (.wk a ℓ .hole))
  have hL (t : MPT) : L.plug t = dead s (3::x) A ρ (K.plug (.wk a ℓ t)) := by
    simp only [L, deadC_plug, plug_comp, Context.plug]
  have kL : L.MarkFree := deadC_markFree.mpr ⟨kρ, comp_markFree.mpr ⟨kK, trivial⟩⟩
  have pc : (dead s (3::x) A ρ (K.plug (axAt a b n β))).concl = (L.plug t₀).concl ∧
      (MGood (dead s (3::x) A ρ (K.plug (axAt a b n β))) ↔ MGood (L.plug t₀)) := by
    have := pad_plug (K := deadC s (3::x) A ρ K) (a := a) (b := b) (n := n) (β := β) ab
    simpa only [deadC_plug, hL, pad] using this
  have weak {y : Addr} {F : Formula}
      (k : MGood (.wk y F (dead s (3::x) A ρ (K.plug (axAt a b n β))))) :
      MGood (.wk y F (L.plug t₀)) := by
    refine ⟨⟨(pc.2.mp k.wk).1, by rw [← pc.1]; exact k.1.2⟩, ?_⟩
    have : (MPT.wk y F (L.plug t₀)).concl =
        (MPT.wk y F (dead s (3::x) A ρ (K.plug (axAt a b n β)))).concl := by
      simp only [MPT.concl]; rw [pc.1]
    rw [this]; exact k.2
  have e₅ := dead_into (b' := b') (s := s) (y := 2::x) (A := A) (ρ := .star) (B := B) (K := L) (t := u)
    (t₀ := t₀) kL (by rw [hL]; exact G₃.un) (weak g₁) cu
  have G₅ := e₅.good (by rw [hL]; exact G₃.un)
  -- delete it
  have gF : MGood (.wk (2::x) (conjOf s A B) (L.plug t₀)) := weak g.un
  have e₆ := wk_into (b' := b') kL gF
  have gF' : MGood (.wk (2::x) (conjOf s A B) t₀) := Context.good (e₆.good gF)
  have e₇ : RE b' (dead s (2::x) A .star u) (.wk (2::x) (conjOf s A B) t₀) := by
    have o := open_dead (b' := b') gF'
    refine RE.one (.ext (XRule.excise ?_ ?_ ?_ ?_ ?_) (Context.good G₅) gF' ?_)
    · exact markFree_plug.mpr ⟨kT, axAt_markFree⟩
    · rw [(T.counts (p := axAt c b n β)).1, mT]; cases β <;> rfl
    · intro w hw
      rw [cu] at hw
      by_cases i : w = live s :: 2 :: x
      · exact .inl i
      · right
        by_contra j
        exact hw (by simp [t₀, MPT.concl, addRoot, i, j, z])
    · have : b ≠ z := by
        intro e; have := gz₀.1.2; simp [t₀, MPT.concl, addRoot, e] at this
      rw [cu]; simp [t₀, ℓ', MPT.concl, addRoot, this]
    · rw [cu]; simp [z, MPT.concl, addRoot]
    · rw [o.structural.2]
      have := plug_concl (deadC s (2::x) A .star .hole) cu
      simpa only [deadC_plug, Context.plug] using this
  have E₄ : RE b' (dead s (2::x) A .star (dead s (3::x) A ρ (K.plug (.wk a ℓ u))))
      (.wk (2::x) (conjOf s A B) (dead s (3::x) A ρ (K.plug (pad a b n β)))) := by
    have k := (e₅.trans (e₇.ctx L)).trans e₆.symm
    rw [hL, hL] at k
    exact k
  exact ((E₁.trans E₂).trans E₃).trans E₄.un

/-- **One axiom above the live conjunct of a dead conjunction is removed.** -/
theorem kill_one (kρ : ρ.MarkFree) (kK : K.MarkFree)
    (g : MGood (dead s x A ρ (K.plug (axAt a b n β)))) (sf : live s :: x <:+ a) :
    RE b' (dead s x A ρ (K.plug (axAt a b n β))) (dead s x A ρ (K.plug (pad a b n β))) := by
  have gk := (dead_parts g).1
  have ab : a ≠ b := axAt_wf.mp (Context.good gk).1
  obtain ⟨z', B, hB, za, lf⟩ := leafy_root (L := .lit n β) (a := a) kK gk (by
    rw [axAt_concl ab]; simp [MPT.concl, addRoot]) rfl
  obtain rfl : z' = live s :: x := by
    have l₁ : (K.plug (axAt a b n β)).concl z' ≠ none := by simp [hB]
    rcases List.suffix_or_suffix_of_suffix za sf with e | e
    · exact gk.2 _ _ l₁ (dead_parts g).2.1 e
    · exact (gk.2 _ _ (dead_parts g).2.1 l₁ e).symm
  have pp := pad_plug (K := deadC s x A ρ K) (a := a) (b := b) (n := n) (β := β) ab
  simp only [deadC_plug] at pp
  have g' := pp.2.mp g
  have cx := dead_concl (s := s) (A := A) (ρ := ρ) hB
  have cx' := pp.1 ▸ cx
  let N := max (max (bound (dead s x A ρ (K.plug (axAt a b n β))))
    (bound (dead s x A ρ (K.plug (pad a b n β))))) a.length + 1
  have b₁ : bound (dead s x A ρ (K.plug (axAt a b n β))) < N := by omega
  have b₂ : bound (dead s x A ρ (K.plug (pad a b n β))) < N := by omega
  obtain ⟨G₁, E₁⟩ := undo (b' := b') g cx b₁
  obtain ⟨G₂, E₂⟩ := undo (b' := b') g' cx' b₂
  have prin : (dead s x A ρ (K.plug (axAt a b n β))).Principals x := by
    cases s <;> exact .inl rfl
  have ch (d : ℕ) : pushCopy x N (d::x) = d :: pushCopy x N x :=
    respects_push g (dead_parts g).2.2.2 b₁ x prin d
  have key (t : MPT) : (dead s x A ρ (K.plug t)).readdress (pushCopy x N) =
      dead s (3::x) A (ρ.readdress (pushCopy x N))
        ((K.readdress (pushCopy x N)).plug (t.readdress (pushCopy x N))) := by
    rw [dead_readdress ch, push_main, plug_readdress]
  have sf' : live s :: 3 :: x <:+ pushCopy x N a := by
    obtain ⟨l, rfl⟩ := sf
    have := push_append (n := N) (x := x) (l ++ [live s]) (by
      have : (l ++ live s :: x).length < N := by omega
      simp at this ⊢; omega)
    rw [show l ++ live s :: x = (l ++ [live s]) ++ x by simp, this]
    exact ⟨l, by simp⟩
  rw [key, axAt_readdress] at G₁ E₁
  rw [key, show (pad a b n β).readdress (pushCopy x N) =
    pad (pushCopy x N a) (pushCopy x N b) n β from rfl] at E₂
  exact (E₁.symm.trans (kill_copy ((markFree_readdress _ _).mpr kρ)
    ((context_markFree_readdress _ _).mpr kK) G₁ sf' lf)).trans E₂

/-! ## One truth axiom -/

lemma one_plug : (K.plug (.one a)).concl = (K.plug (.wk a .top .star)).concl ∧
    (MGood (K.plug (.one a)) ↔ MGood (K.plug (.wk a .top .star))) := by
  have c : (MPT.one a).concl = (MPT.wk a .top .star).concl := rfl
  exact ⟨plug_concl K c, plug_good K c (iff_of_true trivial ⟨trivial, rfl⟩)⟩

/-- The part of the argument for ⊤ between the two uses of O2. -/
theorem kill_truth_copy (kρ : ρ.MarkFree) (kK : K.MarkFree)
    (g : MGood (.un .ctr x (.wk (2::x) (conjOf s A B) (dead s (3::x) A ρ (K.plug (.one a))))))
    (sf : live s :: 3 :: x <:+ a) (lf : Leafy .top B) :
    RE b' (.un .ctr x (.wk (2::x) (conjOf s A B) (dead s (3::x) A ρ (K.plug (.one a)))))
      (.un .ctr x (.wk (2::x) (conjOf s A B)
        (dead s (3::x) A ρ (K.plug (.wk a .top .star))))) := by
  let z : Addr := live s :: 2 :: x
  -- open the weakened copy and bring its live conjunct to the axiom
  have e₁ := open_dead (b' := b') (s := s) (A := A) (B := B) g.un
  have g₁ : MGood (.wk z B (dead s (3::x) A ρ (K.plug (.one a)))) :=
    (dead_parts (e₁.good g.un)).1
  have e₂ : RE b' (.wk z B (dead s (3::x) A ρ (K.plug (.one a))))
      (dead s (3::x) A ρ (.wk z B (K.plug (.one a)))) := by
    have := wk_into (b' := b') (K := deadC s (3::x) A ρ .hole) (z := z) (F := B)
      (t := K.plug (.one a)) (deadC_markFree.mpr ⟨kρ, trivial⟩)
      (by rwa [deadC_plug])
    simpa only [deadC_plug, Context.plug] using this
  have g₂ := (dead_parts (e₂.good g₁)).1
  have e₃ := wk_into (b' := b') (K := K) kK g₂
  have g₃ := Context.good (e₃.good g₂)
  obtain ⟨T, c, ⟨kT, mT⟩, zc, tw⟩ := tower b' .top B z lf
  have e₄ := tw _ g₃
  -- the exchanged tree
  let h : MPT := (comp K T).plug (.wk c .top (.one a))
  have eh : RE b' (.wk z B (K.plug (.one a))) h := by
    simp only [h, plug_comp]; exact e₃.trans (e₄.ctx K)
  have E₁ : RE b' (.un .ctr x (.wk (2::x) (conjOf s A B) (dead s (3::x) A ρ (K.plug (.one a)))))
      (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ h))) :=
    (e₁.trans ((e₂.trans eh.dead).dead)).un
  have G₁ := E₁.good g
  have gh : MGood h := eh.good g₂
  have ca : c ≠ a := by
    have k := (Context.good (C := comp K T) gh).1.2
    rintro rfl
    simp [MPT.concl, oneOp] at k
  have kKT : (comp K T).MarkFree := comp_markFree.mpr ⟨kK, kT⟩
  have inner : (MPT.wk c .top (.one a)).concl = (MPT.wk a .top (.one c)).concl := by
    funext w
    simp only [MPT.concl, addRoot, oneOp]
    by_cases i : w = c <;> by_cases j : w = a <;> simp [i, j]
  have hs : h.readdress (swap c a) = (comp K T).plug (.wk a .top (.one c)) := by
    have fc := root_fresh kKT gh (z := c) (by simp [MPT.concl, addRoot])
    have fa := root_fresh kKT gh (z := a) (by simp [MPT.concl, addRoot, oneOp])
    simp only [h]
    rw [plug_readdress, context_fixed kKT (fun w hw => swap_of_ne
      (by rintro rfl; exact fc _ hw (List.suffix_refl _))
      (by rintro rfl; exact fa _ hw (List.suffix_refl _)))]
    simp only [MPT.readdress, swap_left, swap_right]
  let h' : MPT := (comp K T).plug (.wk a .top (.one c))
  have ch : h.concl = h'.concl := plug_concl _ inner
  have wh : MGood h ↔ MGood h' := by
    refine plug_good _ inner (iff_of_true (Context.good (C := comp K T) gh).1 ⟨trivial, ?_⟩)
    simp [MPT.concl, oneOp, ca.symm]
  let D : Context := .un .ctr x (deadC s (2::x) A .star (deadC s (3::x) A ρ .hole))
  have hD (t : MPT) : D.plug t = .un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ t)) := by
    simp only [D, Context.plug, deadC_plug]
  have hz : h.concl z = some B := by
    rw [← eh.structural.2]; simp [MPT.concl, addRoot]
  have G₂ : MGood (D.plug h') := by
    refine (plug_good D ch (iff_of_true gh.1 (wh.mp gh).1)).mp ?_
    rw [hD]; exact G₁
  have E₂ : RE b' (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ h)))
      (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ h'))) := by
    have X := XRule.exch (s := s) (x := x) (a := c) (b := a) (A := A) (ρ := .star) (ρ' := ρ)
      (h := h) (by rw [show live s :: 2 :: x = z from rfl, hz]; simp) zc sf
    rw [hs] at X
    refine RE.one (.ext X G₁ (by rw [← hD]; exact G₂) ?_)
    rw [← hD, ← hD]; exact plug_concl D ch
  -- the axiom is now alone over the first copy
  let u : MPT := T.plug (.one c)
  have gzp : MGood (.wk z B (.wk a .top .star)) := by
    have cc : (MPT.wk z B (.one a)).concl = (MPT.wk z B (.wk a .top .star)).concl := rfl
    exact ⟨⟨⟨trivial, rfl⟩, g₃.1.2⟩, by rw [← cc]; exact g₃.2⟩
  have gsw := (RE.single (b' := b') .ww gzp).good gzp
  have gz₀ : MGood (.wk z B .star) := gsw.wk
  have tu := (tw .star gz₀)
  have cu₀ : (MPT.one c).concl = (MPT.wk c .top .star).concl := rfl
  have cu : u.concl = (MPT.wk z B .star).concl := by
    rw [tu.structural.2]; exact plug_concl T cu₀
  have gu : MGood u := (plug_good T cu₀ (iff_of_true trivial
    (Context.good (tu.good gz₀)).1)).mpr (tu.good gz₀)
  have gau : MGood (.wk a .top u) := by
    have cc : (MPT.wk a .top u).concl = (MPT.wk a .top (.wk z B .star)).concl := by
      simp only [MPT.concl]; rw [cu]; rfl
    exact ⟨⟨gu.1, by rw [cu]; exact gsw.1.2⟩, by rw [cc]; exact gsw.2⟩
  have E₃ : RE b' (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ h')))
      (.un .ctr x (dead s (2::x) A .star (dead s (3::x) A ρ (K.plug (.wk a .top u))))) := by
    have := ((wk_into (b' := b') kT gau).ctx K).symm.dead (s := s) (x := 3::x) (A := A) (ρ := ρ)
    refine RE.un (RE.dead ?_)
    simpa only [h', plug_comp] using this
  have G₃ := E₃.good (by rw [← hD]; exact G₂)
  let L : Context := deadC s (3::x) A ρ (comp K (.wk a .top .hole))
  have hL (t : MPT) : L.plug t = dead s (3::x) A ρ (K.plug (.wk a .top t)) := by
    simp only [L, deadC_plug, plug_comp, Context.plug]
  have kL : L.MarkFree := deadC_markFree.mpr ⟨kρ, comp_markFree.mpr ⟨kK, trivial⟩⟩
  have pc : (dead s (3::x) A ρ (K.plug (.one a))).concl = (L.plug .star).concl ∧
      (MGood (dead s (3::x) A ρ (K.plug (.one a))) ↔ MGood (L.plug .star)) := by
    have := one_plug (K := deadC s (3::x) A ρ K) (a := a)
    simpa only [deadC_plug, hL] using this
  have weak {y : Addr} {F : Formula}
      (k : MGood (.wk y F (dead s (3::x) A ρ (K.plug (.one a))))) :
      MGood (.wk y F (L.plug .star)) := by
    refine ⟨⟨(pc.2.mp k.wk).1, by rw [← pc.1]; exact k.1.2⟩, ?_⟩
    have : (MPT.wk y F (L.plug .star)).concl =
        (MPT.wk y F (dead s (3::x) A ρ (K.plug (.one a)))).concl := by
      simp only [MPT.concl]; rw [pc.1]
    rw [this]; exact k.2
  have e₅ := dead_into (b' := b') (s := s) (y := 2::x) (A := A) (ρ := .star) (B := B) (K := L)
    (t := u) (t₀ := .star) kL (by rw [hL]; exact G₃.un) (weak g₁) cu
  have G₅ := e₅.good (by rw [hL]; exact G₃.un)
  -- delete it
  have gF : MGood (.wk (2::x) (conjOf s A B) (L.plug .star)) := weak g.un
  have e₆ := wk_into (b' := b') kL gF
  have gF' : MGood (.wk (2::x) (conjOf s A B) .star) := Context.good (e₆.good gF)
  have e₇ : RE b' (dead s (2::x) A .star u) (.wk (2::x) (conjOf s A B) .star) := by
    have o := open_dead (b' := b') gF'
    refine RE.one (.ext (XRule.single ?_ ?_ ?_ ?_) (Context.good G₅) gF' ?_)
    · exact markFree_plug.mpr ⟨kT, trivial⟩
    · rw [(T.counts (p := .one c)).1, mT]; rfl
    · intro w hw
      rw [cu] at hw
      by_contra i
      exact hw (by simp [MPT.concl, addRoot, i, z])
    · rw [cu]; simp [z, MPT.concl, addRoot]
    · rw [o.structural.2]
      have := plug_concl (deadC s (2::x) A .star .hole) cu
      simpa only [deadC_plug, Context.plug] using this
  have E₄ : RE b' (dead s (2::x) A .star (dead s (3::x) A ρ (K.plug (.wk a .top u))))
      (.wk (2::x) (conjOf s A B) (dead s (3::x) A ρ (K.plug (.wk a .top .star)))) := by
    have k := (e₅.trans (e₇.ctx L)).trans e₆.symm
    rw [hL, hL] at k
    exact k
  exact ((E₁.trans E₂).trans E₃).trans E₄.un

/-- **One truth axiom above the live conjunct of a dead conjunction is removed.** -/
theorem kill_truth (kρ : ρ.MarkFree) (kK : K.MarkFree)
    (g : MGood (dead s x A ρ (K.plug (.one a)))) (sf : live s :: x <:+ a) :
    RE b' (dead s x A ρ (K.plug (.one a))) (dead s x A ρ (K.plug (.wk a .top .star))) := by
  have gk := (dead_parts g).1
  obtain ⟨z', B, hB, za, lf⟩ := leafy_root (L := .top) (a := a) kK gk
    (by simp [MPT.concl, oneOp]) rfl
  obtain rfl : z' = live s :: x := by
    have l₁ : (K.plug (.one a)).concl z' ≠ none := by simp [hB]
    rcases List.suffix_or_suffix_of_suffix za sf with e | e
    · exact gk.2 _ _ l₁ (dead_parts g).2.1 e
    · exact (gk.2 _ _ (dead_parts g).2.1 l₁ e).symm
  have pp := one_plug (K := deadC s x A ρ K) (a := a)
  simp only [deadC_plug] at pp
  have g' := pp.2.mp g
  have cx := dead_concl (s := s) (A := A) (ρ := ρ) hB
  have cx' := pp.1 ▸ cx
  let N := max (max (bound (dead s x A ρ (K.plug (.one a))))
    (bound (dead s x A ρ (K.plug (.wk a .top .star))))) a.length + 1
  have b₁ : bound (dead s x A ρ (K.plug (.one a))) < N := by omega
  have b₂ : bound (dead s x A ρ (K.plug (.wk a .top .star))) < N := by omega
  obtain ⟨G₁, E₁⟩ := undo (b' := b') g cx b₁
  obtain ⟨G₂, E₂⟩ := undo (b' := b') g' cx' b₂
  have prin : (dead s x A ρ (K.plug (.one a))).Principals x := by
    cases s <;> exact .inl rfl
  have ch (d : ℕ) : pushCopy x N (d::x) = d :: pushCopy x N x :=
    respects_push g (dead_parts g).2.2.2 b₁ x prin d
  have key (t : MPT) : (dead s x A ρ (K.plug t)).readdress (pushCopy x N) =
      dead s (3::x) A (ρ.readdress (pushCopy x N))
        ((K.readdress (pushCopy x N)).plug (t.readdress (pushCopy x N))) := by
    rw [dead_readdress ch, push_main, plug_readdress]
  have sf' : live s :: 3 :: x <:+ pushCopy x N a := by
    obtain ⟨l, rfl⟩ := sf
    have := push_append (n := N) (x := x) (l ++ [live s]) (by
      have : (l ++ live s :: x).length < N := by omega
      simp at this ⊢; omega)
    rw [show l ++ live s :: x = (l ++ [live s]) ++ x by simp, this]
    exact ⟨l, by simp⟩
  rw [key] at G₁ E₁ E₂
  exact (E₁.symm.trans (kill_truth_copy ((markFree_readdress _ _).mpr kρ)
    ((context_markFree_readdress _ _).mpr kK) G₁ sf' lf)).trans E₂

end PWS.LKStar.Units.Structural.Weak.Marked.Raw
