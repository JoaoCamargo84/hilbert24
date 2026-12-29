import ProofsWithoutSyntax.LKStarG9LinearDead
import ProofsWithoutSyntax.LKStarG9RawSound
import ProofsWithoutSyntax.LKStarMFRoot

/-! # G9c, part 2: moves without marks on LK*W derivations

`RStep` has O1–O4, the units of Mix with `∗`, the rotations, the exchange of two
addresses under two dead conjunctions and the deletion of a dead conjunct of width two.
This file moves weakenings and dead conjunctions through a context (`wk_into`,
`dead_into`) and opens a weakening down to one literal of its formula (`tower`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Raw

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Full.Raw (swap live conjOf swap_swap swap_of_ne swap_left swap_right
  swap_injective)
open PWS.LKStar.Weak.Marked.Free (back_wun back_wmixL back_wmixR back_wandL back_wandR
  wk_and_facts and_live_left and_live_right indep_un and_mixR_back and_mixL_back)

variable {t t₀ p q u v w ρ ρ' h : MPT} {x y z a b c : Addr} {A B F : Formula} {r : URule}
  {s : Bool} {K : Context} {n m : ℕ} {β : Bool}

/-! ## Syntax -/

def _root_.PWS.LKStar.Weak.Marked.MPT.MarkFree : MPT → Prop
  | .ax .. | .star => True
  | .un _ _ t | .wk _ _ t => t.MarkFree
  | .and _ t u | .mix t u => t.MarkFree ∧ u.MarkFree
  | .mark .. => False

def _root_.PWS.LKStar.Weak.Marked.Context.MarkFree : Context → Prop
  | .hole => True
  | .wk _ _ C | .un _ _ C => C.MarkFree
  | .andL _ C q | .mixL C q => C.MarkFree ∧ q.MarkFree
  | .andR _ p C | .mixR p C => p.MarkFree ∧ C.MarkFree
  | .mark .. => False

lemma markFree_plug : (K.plug t).MarkFree ↔ K.MarkFree ∧ t.MarkFree := by
  induction K <;> simp_all [Context.plug, MPT.MarkFree, Context.MarkFree] <;> tauto

@[simp] lemma markFree_readdress (σ : Addr → Addr) (t : MPT) :
    (t.readdress σ).MarkFree ↔ t.MarkFree := by
  induction t <;> simp_all [MPT.readdress, MPT.MarkFree]

def _root_.PWS.LKStar.Weak.Marked.Context.readdress (σ : Addr → Addr) : Context → Context
  | .hole => .hole
  | .wk x A C => .wk (σ x) A (C.readdress σ)
  | .un r x C => .un r (σ x) (C.readdress σ)
  | .andL x C q => .andL (σ x) (C.readdress σ) (q.readdress σ)
  | .andR x p C => .andR (σ x) (p.readdress σ) (C.readdress σ)
  | .mixL C q => .mixL (C.readdress σ) (q.readdress σ)
  | .mixR p C => .mixR (p.readdress σ) (C.readdress σ)
  | .mark x C => .mark (σ x) (C.readdress σ)

lemma plug_readdress (σ : Addr → Addr) (K : Context) (t : MPT) :
    (K.plug t).readdress σ = (K.readdress σ).plug (t.readdress σ) := by
  induction K <;> simp_all [Context.plug, MPT.readdress, Context.readdress]

@[simp] lemma context_markFree_readdress (σ : Addr → Addr) (K : Context) :
    (K.readdress σ).MarkFree ↔ K.MarkFree := by
  induction K <;> simp_all [Context.readdress, Context.MarkFree]

/-- The addresses stored in a context. -/
def _root_.PWS.LKStar.Weak.Marked.Context.Has : Context → Addr → Prop
  | .hole, _ => False
  | .wk x _ C, z | .un _ x C, z | .mark x C, z => z = x ∨ C.Has z
  | .andL x C q, z => z = x ∨ C.Has z ∨ q.Occurs z
  | .andR x p C, z => z = x ∨ p.Occurs z ∨ C.Has z
  | .mixL C q, z => C.Has z ∨ q.Occurs z
  | .mixR p C, z => p.Occurs z ∨ C.Has z

lemma readdress_fixed {σ : Addr → Addr} (k : t.MarkFree) (h : ∀ z, t.Occurs z → σ z = z) :
    t.readdress σ = t := by
  induction t <;> simp_all [MPT.readdress, MPT.Occurs, MPT.MarkFree]

lemma context_fixed {σ : Addr → Addr} (k : K.MarkFree) (h : ∀ z, K.Has z → σ z = z) :
    K.readdress σ = K := by
  induction K with
  | hole => rfl
  | mark => exact k.elim
  | andL x C q ih =>
    simp only [Context.Has] at h
    rw [Context.readdress, h x (.inl rfl), ih k.1 fun z m => h z (.inr (.inl m)),
      readdress_fixed k.2 fun z m => h z (.inr (.inr m))]
  | andR x p C ih =>
    simp only [Context.Has] at h
    rw [Context.readdress, h x (.inl rfl), ih k.2 fun z m => h z (.inr (.inr m)),
      readdress_fixed k.1 fun z m => h z (.inr (.inl m))]
  | mixL C q ih =>
    simp only [Context.Has] at h
    rw [Context.readdress, ih k.1 fun z m => h z (.inl m),
      readdress_fixed k.2 fun z m => h z (.inr m)]
  | mixR p C ih =>
    simp only [Context.Has] at h
    rw [Context.readdress, ih k.2 fun z m => h z (.inr m),
      readdress_fixed k.1 fun z m => h z (.inl m)]
  | wk x A C ih | un r x C ih =>
    simp only [Context.Has] at h
    rw [Context.readdress, h x (.inl rfl), ih k fun z m => h z (.inr m)]

/-- A conjunction whose conjunct `A` is weakened over `ρ`. -/
def dead (s : Bool) (x : Addr) (A : Formula) (ρ h : MPT) : MPT :=
  if s then .and x (.wk (0::x) A ρ) h else .and x h (.wk (1::x) A ρ)

def deadC (s : Bool) (x : Addr) (A : Formula) (ρ : MPT) (K : Context) : Context :=
  if s then .andR x (.wk (0::x) A ρ) K else .andL x K (.wk (1::x) A ρ)

lemma deadC_plug : (deadC s x A ρ K).plug t = dead s x A ρ (K.plug t) := by cases s <;> rfl

/-! ## Rules -/

/-- O1–O4 and the units of Mix. -/
inductive ORule : MPT → MPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : MPT} {d c : ℕ} (b : Copies d c) :
      ORule (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x y : Addr} {A B : Formula} {p : MPT} :
      ORule (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x y : Addr} {A : Formula} {r : URule} {p : MPT} (b : y ∉ Inputs r x) :
      ORule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p q : MPT} : ORule (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p q : MPT} : ORule (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x y : Addr} {A : Formula} {p q : MPT} (b : y ≠ 0::x) :
      ORule (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x y : Addr} {B : Formula} {p q : MPT} (b : y ≠ 1::x) :
      ORule (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o4 {x : Addr} {A B : Formula} {p q : MPT} :
      ORule (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o3a {x : Addr} {A : Formula} {p : MPT} :
      ORule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : MPT} :
      ORule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A B : Formula} {p : MPT} :
      ORule (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A B : Formula} {p : MPT} :
      ORule (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m5L {p : MPT} : ORule (.mix .star p) p
  | m5R {p : MPT} : ORule (.mix p .star) p

lemma ORule.rule (m : ORule p q) : Rule p q := by
  cases m with
  | o2 b => exact .o2 b
  | ww => exact .ww
  | wun b => exact .wun b
  | wmixL => exact .wmixL
  | wmixR => exact .wmixR
  | wandL b => exact .wandL b
  | wandR b => exact .wandR b
  | o4 => exact .o4
  | o3a => exact .o3a
  | o3b => exact .o3b
  | o3c => exact .o3c
  | o3d => exact .o3d
  | m5L => exact .m5L
  | m5R => exact .m5R

/-- The exchanged and deleted parts, at a root. -/
inductive XRule : MPT → MPT → Prop where
  | exch {s : Bool} {x a b : Addr} {A : Formula} {ρ ρ' h : MPT}
      (l : h.concl (live s :: 2 :: x) ≠ none)
      (ha : live s :: 2 :: x <:+ a) (hb : live s :: 3 :: x <:+ b) :
      XRule (.un .ctr x (dead s (2::x) A ρ (dead s (3::x) A ρ' h)))
        (.un .ctr x (dead s (2::x) A ρ (dead s (3::x) A ρ' (h.readdress (swap a b)))))
  | excise {s : Bool} {y z : Addr} {A B : Formula} {n : ℕ} {β : Bool} {h : MPT}
      (o : h.MarkFree) (hc : ∀ w, h.concl w ≠ none → w = live s :: y ∨ w = z)
      (hz : h.concl z = some (.lit n β)) (hB : h.concl (live s :: y) = some B) :
      XRule (dead s y A .star h) (.wk y (conjOf s A B) (.wk z (.lit n β) .star))

inductive RStep : MPT → MPT → Prop where
  | base {p q : MPT} : ORule p q → MGood p → RStep p q
  | ext {p q : MPT} : XRule p q → MGood p → MGood q → p.concl = q.concl → RStep p q
  | perm {p q : MPT} : Rotation p q → RStep p q
  | ctx {p q : MPT} (C : Context) : RStep p q → RStep (C.plug p) (C.plug q)

lemma RStep.structural (e : RStep p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | base m h => exact ⟨iff_of_true h.1 (m.rule.law h).1, (m.rule.law h).2.1.symm⟩
  | ext _ h k c => exact ⟨iff_of_true h.1 k.1, c⟩
  | perm h => exact ⟨iff_of_true h.sound.1.1 h.good.1, h.sound.2.2.concl.symm⟩
  | ctx C _ ih => exact ⟨plug_wf C ih.2 ih.1, plug_concl C ih.2⟩

lemma RStep.markFree (e : RStep p q) : p.MarkFree ↔ q.MarkFree := by
  induction e with
  | base m h => cases m <;> simp [MPT.MarkFree]
  | ext m =>
    cases m with
    | @exch s => cases s <;> simp [dead, MPT.MarkFree]
    | @excise s _ _ _ _ _ _ _ o => cases s <;> simp [dead, MPT.MarkFree, o]
  | perm m => cases m <;> simp [MPT.MarkFree] <;> tauto
  | ctx C _ ih => simp only [markFree_plug, ih]

def REq : MPT → MPT → Prop := Relation.EqvGen RStep

namespace REq

lemma one (e : RStep p q) : REq p q := .rel _ _ e
lemma refl (p : MPT) : REq p p := Relation.EqvGen.refl _
lemma symm (e : REq p q) : REq q p := Relation.EqvGen.symm _ _ e
lemma trans (e : REq p q) (d : REq q t) : REq p t := Relation.EqvGen.trans _ _ _ e d
lemma single (m : ORule p q) (h : MGood p) : REq p q := one (.base m h)
lemma rot (m : Rotation p q) : REq p q := one (.perm m)
lemma ctx (C : Context) (e : REq p q) : REq (C.plug p) (C.plug q) := by
  induction e with
  | rel _ _ s => exact one (.ctx C s)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j
lemma wk (e : REq p q) : REq (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : REq p q) : REq (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma andL (e : REq p q) : REq (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : REq p q) : REq (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : REq p q) : REq (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : REq p q) : REq (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)
lemma dead (e : REq p q) : REq (dead s x A ρ p) (dead s x A ρ q) := by
  have := e.ctx (deadC s x A ρ .hole)
  rwa [deadC_plug, deadC_plug] at this
lemma structural (e : REq p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | rel _ _ s => exact s.structural
  | refl => exact ⟨Iff.rfl, rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm, i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1, i.2.trans j.2⟩
lemma good (e : REq p q) (h : MGood p) : MGood q :=
  ⟨e.structural.1.mp h.1, by rw [← e.structural.2]; exact h.2⟩
lemma markFree (e : REq p q) : p.MarkFree ↔ q.MarkFree := by
  induction e with
  | rel _ _ s => exact s.markFree
  | refl => exact Iff.rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end REq

/-- A rule read backwards. -/
lemma back (m : ORule p q) (e : FEq q p) (h : MGood q) : REq q p :=
  (REq.single m (e.good h)).symm

lemma back' (m : ORule p q) (w : p.WF) (c : p.concl = q.concl) (h : MGood q) : REq q p :=
  (REq.single m ⟨w, by rw [c]; exact h.2⟩).symm

lemma wk_un_fresh (h : MGood (.wk y A (.un r x p))) : y ≠ x ∧ y ∉ Inputs r x := by
  have nx : y ≠ x := by rintro rfl; exact h.wk.un_seq h.1.2
  have hx : (MPT.wk y A (.un r x p)).concl x ≠ none := by
    have := h.wk.un_seq
    simpa [MPT.concl, addRoot, nx.symm] using this
  have hy : (MPT.wk y A (.un r x p)).concl y ≠ none := by simp [MPT.concl, addRoot]
  refine ⟨nx, fun i => ?_⟩
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp i
  exact nx (h.2 x (d::x) hx hy (List.suffix_cons _ _)).symm

/-! ## Fresh addresses -/

lemma _root_.PWS.LKStar.Weak.Marked.MPT.occurs_of_concl {t : MPT} {z : Addr}
    (h : t.concl z ≠ none) : t.Occurs z := by
  induction t with
  | ax a b n =>
    simp only [MPT.concl, axOp] at h
    simp only [MPT.Occurs]
    split_ifs at h <;> simp_all
  | star => exact h rfl
  | mark _ _ ih => exact ih h
  | wk x A t ih =>
    by_cases e : z = x
    · exact .inl e
    · exact .inr (ih (by simpa [MPT.concl, addRoot, e] using h))
  | un r x t ih =>
    by_cases e : z = x
    · exact .inl e
    · refine .inr (ih ?_)
      by_cases i : z ∈ Inputs r x
      · exact (h (unOp_input _ _ i)).elim
      · simpa only [MPT.concl, unOp_of_ne _ _ e i] using h
  | mix p q ip iq =>
    by_cases e : p.concl z = none
    · exact .inr (iq (by simpa [MPT.concl, mixOp, e] using h))
    · exact .inl (ip e)
  | and x p q ip iq =>
    by_cases e : z = x
    · exact .inl e
    by_cases e₀ : p.concl z = none
    · refine .inr (.inr (iq fun k => h ?_))
      simp [MPT.concl, andOp, e, e₀, k]
    · exact .inr (.inl (ip e₀))

/-- No address stored in a context lies above a root of the hole. -/
theorem root_fresh (k₀ : K.MarkFree) (g : MGood (K.plug t)) (l : t.concl z ≠ none) :
    ∀ w, K.Has w → ¬ z <:+ w := by
  -- the hole's root sits above a root of the tree
  have anchor {K : Context} (g : MGood (K.plug t)) : ∃ c, (K.plug t).concl c ≠ none ∧ c <:+ z := by
    apply MPT.exists_root g.1
    clear g
    induction K <;> simp_all [Context.plug, MPT.Occurs]
    exact MPT.occurs_of_concl l
  have side {q : MPT} {x c c' : Addr} (hc : c <:+ z) {w} (hw : z <:+ w) (hc' : c' <:+ w)
      (ne : ¬ c <:+ c') (ne' : ¬ c' <:+ c) : False :=
    (List.suffix_or_suffix_of_suffix (hc.trans hw) hc').elim ne ne'
  induction K with
  | hole => rintro w ⟨⟩
  | mark => exact k₀.elim
  | wk x A C ih =>
    rintro w (rfl | m) k
    · obtain ⟨c, hc, cz⟩ := anchor g.wk
      have n : c ≠ w := by rintro rfl; exact hc g.1.2
      exact n (g.2 c w (by simpa [Context.plug, MPT.concl, addRoot, n] using hc)
        (by simp [Context.plug, MPT.concl, addRoot]) (cz.trans k))
    · exact ih k₀ g.wk w m k
  | un r x C ih =>
    rintro w (rfl | m) k
    · obtain ⟨c, hc, cz⟩ := anchor g.un
      have n : c ≠ w := by rintro rfl; exact hc g.1.2.2
      by_cases i : c ∈ Inputs r w
      · obtain ⟨d, -, rfl⟩ := List.mem_map.mp i
        exact not_cons_suffix_self d w (cz.trans k)
      · exact n (g.2 c w (by simpa only [Context.plug, MPT.concl, unOp_of_ne _ _ n i] using hc)
          g.un_seq (cz.trans k))
    · exact ih k₀ g.un w m k
  | mixL C q ih =>
    rintro w (m | m) k
    · exact ih k₀.1 g.mix.1 w m k
    · obtain ⟨c, hc, cz⟩ := anchor g.mix.1
      obtain ⟨c', hc', cw⟩ := MPT.exists_root g.mix.2.1 m
      have e : c = c' := by
        rcases List.suffix_or_suffix_of_suffix (cz.trans k) cw with e | e
        · exact g.2 _ _ (mix_ne_none_left hc) (mix_ne_none_right hc') e
        · exact (g.2 _ _ (mix_ne_none_right hc') (mix_ne_none_left hc) e).symm
      subst e
      exact ((g.1.2.2 c).elim hc hc')
  | mixR p C ih =>
    rintro w (m | m) k
    · obtain ⟨c, hc, cz⟩ := anchor g.mix.2
      obtain ⟨c', hc', cw⟩ := MPT.exists_root g.mix.1.1 m
      have e : c = c' := by
        rcases List.suffix_or_suffix_of_suffix (cz.trans k) cw with e | e
        · exact g.2 _ _ (mix_ne_none_right hc) (mix_ne_none_left hc') e
        · exact (g.2 _ _ (mix_ne_none_left hc') (mix_ne_none_right hc) e).symm
      subst e
      exact ((g.1.2.2 c).elim hc' hc)
    · exact ih k₀.2 g.mix.2 w m k
  | andL x C q ih =>
    obtain ⟨-, -, px, qx, d, p1, q0⟩ := g.and_facts
    obtain ⟨c, hc, cz⟩ := anchor g.and.1
    have cx : c ≠ x := by rintro rfl; exact hc px
    rintro w (rfl | m | m) k
    · by_cases i : c = 0::w
      · subst i; exact not_cons_suffix_self 0 w (cz.trans k)
      · exact cx (g.2 c w (and_live_left g hc i).1 g.and_self (cz.trans k))
    · exact ih k₀.1 g.and.1 w m k
    · obtain ⟨c', hc', cw⟩ := MPT.exists_root g.and.2.1 m
      have cx' : c' ≠ x := by rintro rfl; exact hc' qx
      have cmp := List.suffix_or_suffix_of_suffix (cz.trans k) cw
      by_cases i : c = 0::x
      · subst i
        have xw : x <:+ w := (List.suffix_cons 0 x).trans (cz.trans k)
        by_cases j : c' = 1::x
        · subst j
          rcases cmp with e | e <;> simpa using e.eq_of_length (by simp)
        · rcases List.suffix_or_suffix_of_suffix xw cw with e | e
          · exact cx' (g.2 x c' g.and_self (and_live_right g hc' j).1 e).symm
          · exact cx' (g.2 c' x (and_live_right g hc' j).1 g.and_self e)
      · by_cases j : c' = 1::x
        · subst j
          have xw : x <:+ w := (List.suffix_cons 1 x).trans cw
          rcases List.suffix_or_suffix_of_suffix xw (cz.trans k) with e | e
          · exact cx (g.2 x c g.and_self (and_live_left g hc i).1 e).symm
          · exact cx (g.2 c x (and_live_left g hc i).1 g.and_self e)
        · have e : c = c' := by
            rcases cmp with e | e
            · exact g.2 _ _ (and_live_left g hc i).1 (and_live_right g hc' j).1 e
            · exact (g.2 _ _ (and_live_right g hc' j).1 (and_live_left g hc i).1 e).symm
          subst e
          exact (d c).elim hc hc'
  | andR x q C ih =>
    obtain ⟨-, -, qx, px, d, q1, p0⟩ := g.and_facts
    obtain ⟨c, hc, cz⟩ := anchor g.and.2
    have cx : c ≠ x := by rintro rfl; exact hc px
    rintro w (rfl | m | m) k
    · by_cases i : c = 1::w
      · subst i; exact not_cons_suffix_self 1 w (cz.trans k)
      · exact cx (g.2 c w (and_live_right g hc i).1 g.and_self (cz.trans k))
    · obtain ⟨c', hc', cw⟩ := MPT.exists_root g.and.1.1 m
      have cx' : c' ≠ x := by rintro rfl; exact hc' qx
      have cmp := List.suffix_or_suffix_of_suffix (cz.trans k) cw
      by_cases i : c = 1::x
      · subst i
        have xw : x <:+ w := (List.suffix_cons 1 x).trans (cz.trans k)
        by_cases j : c' = 0::x
        · subst j
          rcases cmp with e | e <;> simpa using e.eq_of_length (by simp)
        · rcases List.suffix_or_suffix_of_suffix xw cw with e | e
          · exact cx' (g.2 x c' g.and_self (and_live_left g hc' j).1 e).symm
          · exact cx' (g.2 c' x (and_live_left g hc' j).1 g.and_self e)
      · by_cases j : c' = 0::x
        · subst j
          have xw : x <:+ w := (List.suffix_cons 0 x).trans cw
          rcases List.suffix_or_suffix_of_suffix xw (cz.trans k) with e | e
          · exact cx (g.2 x c g.and_self (and_live_right g hc i).1 e).symm
          · exact cx (g.2 c x (and_live_right g hc i).1 g.and_self e)
        · have e : c = c' := by
            rcases cmp with e | e
            · exact g.2 _ _ (and_live_right g hc i).1 (and_live_left g hc' j).1 e
            · exact (g.2 _ _ (and_live_left g hc' j).1 (and_live_right g hc i).1 e).symm
          subst e
          exact (d c).elim hc' hc
    · exact ih k₀.2 g.and.2 w m k

/-! ## Moving into a context -/

theorem wk_into (k : K.MarkFree) (g : MGood (.wk z F (K.plug t))) :
    REq (.wk z F (K.plug t)) (K.plug (.wk z F t)) := by
  induction K with
  | hole => exact REq.refl _
  | mark => exact k.elim
  | wk x A C ih =>
    have e : REq (.wk z F (.wk x A (C.plug t))) _ := REq.single .ww g
    exact e.trans (ih k (e.good g).wk).wk
  | un r x C ih =>
    have e := back (.wun (wk_un_fresh g).2) (back_wun g) g
    exact e.trans (ih k (e.good g).un).un
  | mixL C q ih =>
    have e := back .wmixL (back_wmixL g) g
    exact e.trans (ih k.1 (e.good g).mix.1).mixL
  | mixR p C ih =>
    have e := back .wmixR (back_wmixR g) g
    exact e.trans (ih k.2 (e.good g).mix.2).mixR
  | andL x C q ih =>
    have e := back (.wandL (wk_and_facts g).2.1) (back_wandL g) g
    exact e.trans (ih k.1 (e.good g).and.1).andL
  | andR x p C ih =>
    have e := back (.wandR (wk_and_facts g).2.2.1) (back_wandR g) g
    exact e.trans (ih k.2 (e.good g).and.2).andR

lemma dead_parts (g : MGood (dead s x A ρ h)) :
    MGood h ∧ h.concl (live s :: x) ≠ none ∧ MGood (.wk ((1 - live s) :: x) A ρ) ∧
      (dead s x A ρ h).concl x ≠ none := by
  cases s
  · exact ⟨g.and.1, g.1.2.2.1, g.and.2, MGood.and_self g⟩
  · exact ⟨g.and.2, g.1.2.2.2.1, g.and.1, MGood.and_self g⟩

lemma dead_live (g : MGood (dead s x A ρ h)) (m : h.concl y ≠ none) (n : y ≠ live s :: x) :
    (dead s x A ρ h).concl y ≠ none ∧ y ≠ x := by
  cases s
  · exact and_live_left g m n
  · exact and_live_right g m n

/-- A dead conjunction moves to the branch that holds its live conjunct. `t₀` witnesses
that this conjunct is fresh below the hole. -/
theorem dead_into (k : K.MarkFree) (g : MGood (dead s y A ρ (K.plug t)))
    (W : MGood (.wk (live s :: y) B (K.plug t₀)))
    (c : t.concl = (MPT.wk (live s :: y) B t₀).concl) :
    REq (dead s y A ρ (K.plug t)) (K.plug (dead s y A ρ t)) := by
  have reach {K : Context} (k : K.MarkFree) (W : MGood (.wk (live s :: y) B (K.plug t₀))) :
      (K.plug t).concl (live s :: y) ≠ none := by
    rw [plug_concl K c, ← (wk_into k W).structural.2]
    simp [MPT.concl, addRoot]
  induction K with
  | hole => exact REq.refl _
  | mark => exact k.elim
  | wk x F C ih =>
    have n : x ≠ live s :: y := Ne.symm (wk_apart W.1.2).1
    have e : REq (dead s y A ρ (.wk x F (C.plug t))) (.wk x F (dead s y A ρ (C.plug t))) := by
      cases s
      · exact REq.single (.wandL n) g
      · exact REq.single (.wandR n) g
    exact e.trans (ih k (e.good g).wk ((FEq.single .ww W).good W).wk).wk
  | un r x C ih =>
    have f := wk_un_fresh W
    have gu : MGood (.un r x (C.plug t)) := (dead_parts g).1
    have l := dead_live g gu.un_seq f.1.symm
    have i := indep_un g (dead_parts g).2.2.2 l.1 l.2.symm
    have e : REq (dead s y A ρ (.un r x (C.plug t))) (.un r x (dead s y A ρ (C.plug t))) := by
      cases s
      · exact REq.rot (.andL i g)
      · exact REq.rot (.andR i g)
    exact e.trans (ih k (e.good g).un ((back_wun W).good W).un).un
  | mixL C q ih =>
    have W' := ((back_wmixL W).good W).mix.1
    have l := reach k.1 W'
    have e : REq (dead s y A ρ (.mix (C.plug t) q)) (.mix (dead s y A ρ (C.plug t)) q) := by
      cases s
      · exact (REq.rot (.ma00 ((and_mixL_back g l).good g))).symm
      · exact (REq.rot (.ma01 ((and_mixR_back g l).good g))).symm
    exact e.trans (ih k.1 (e.good g).mix.1 W').mixL
  | mixR q C ih =>
    have W' := ((back_wmixR W).good W).mix.2
    have l := reach k.2 W'
    have e₀ : REq (dead s y A ρ (.mix q (C.plug t))) (dead s y A ρ (.mix (C.plug t) q)) :=
      (REq.rot (.mixComm (dead_parts g).1)).dead
    have g₀ := e₀.good g
    have e : REq (dead s y A ρ (.mix (C.plug t) q)) (.mix (dead s y A ρ (C.plug t)) q) := by
      cases s
      · exact (REq.rot (.ma00 ((and_mixL_back g₀ l).good g₀))).symm
      · exact (REq.rot (.ma01 ((and_mixR_back g₀ l).good g₀))).symm
    have g₁ := e.good g₀
    exact ((e₀.trans e).trans (REq.rot (.mixComm g₁))).trans (ih k.2 g₁.mix.1 W').mixR
  | andL x C q ih =>
    have f := wk_and_facts W
    have W' := ((back_wandL W).good W).and.1
    have l := reach k.1 W'
    have gu : MGood (.and x (C.plug t) q) := (dead_parts g).1
    have m := dead_live g gu.and_self f.1.symm
    have i := indep_un g (dead_parts g).2.2.2 m.1 m.2.symm
    have e : REq (dead s y A ρ (.and x (C.plug t) q)) (.and x (dead s y A ρ (C.plug t)) q) := by
      cases s
      · exact REq.rot (.aa00 i l g)
      · exact REq.rot (.aa10 i l g)
    exact e.trans (ih k.1 (e.good g).and.1 W').andL
  | andR x q C ih =>
    have f := wk_and_facts W
    have W' := ((back_wandR W).good W).and.2
    have l := reach k.2 W'
    have gu : MGood (.and x q (C.plug t)) := (dead_parts g).1
    have m := dead_live g gu.and_self f.1.symm
    have i := indep_un g (dead_parts g).2.2.2 m.1 m.2.symm
    have e : REq (dead s y A ρ (.and x q (C.plug t))) (.and x q (dead s y A ρ (C.plug t))) := by
      cases s
      · exact REq.rot (.aa01 i l g)
      · exact REq.rot (.aa11 i l g)
    exact e.trans (ih k.2 (e.good g).and.2 W').andR

/-! ## Opening a weakening -/

lemma wk_child (g : MGood (.wk y F t)) (d : ℕ) : t.concl (d::y) = none := by
  have := g.child_none (y := y) (by simp [MPT.concl, addRoot]) d
  simpa [MPT.concl, addRoot] using this

/-- A weakened conjunction as a dead conjunction over `∗`. -/
lemma open_dead (g : MGood (.wk y (conjOf s A B) t)) :
    REq (.wk y (conjOf s A B) t) (dead s y A .star (.wk (live s :: y) B t)) := by
  have c0 := wk_child g 0
  have c1 := wk_child g 1
  have ty := g.1.2
  cases s
  · have e₁ : REq (.wk y (.conj B A) t) (.wk y (.conj B A) (.mix t .star)) :=
      (back' .m5R ⟨g.1.1, trivial, fun z => .inr rfl⟩ (by
        funext z; simp [MPT.concl, mixOp]) g.wk).wk
    refine e₁.trans (back' .o4 ?_ ?_ (e₁.good g))
    · refine ⟨⟨g.1.1, c0⟩, ⟨trivial, rfl⟩, by simp [dead, live, conjOf, MPT.concl, addRoot],
        by simp [dead, live, conjOf, MPT.concl, addRoot], by simp [dead, live, conjOf, MPT.concl, addRoot, ty],
        by simp [dead, live, conjOf, MPT.concl, addRoot], fun z => ?_⟩
      by_cases e : z = 1::y
      · subst e; left; simp [dead, live, conjOf, MPT.concl, addRoot, c1]
      · right; simp [dead, live, conjOf, MPT.concl, addRoot, e]
    · funext z
      by_cases e : z = y
      · subst e; simp [dead, live, conjOf, MPT.concl, addRoot, andSeq, andV]
      by_cases e0 : z = 0::y
      · subst e0; simp [dead, live, conjOf, MPT.concl, addRoot, mixOp, c0]
      by_cases e1 : z = 1::y
      · subst e1; simp [dead, live, conjOf, MPT.concl, addRoot, mixOp, c1]
      simp [dead, live, conjOf, MPT.concl, addRoot, mixOp, andOp, e, e0, e1]
  · have e₁ : REq (.wk y (.conj A B) t) (.wk y (.conj A B) (.mix .star t)) :=
      (back' .m5L ⟨trivial, g.1.1, fun z => .inl rfl⟩ (by
        funext z; simp [MPT.concl, mixOp]) g.wk).wk
    refine e₁.trans (back' .o4 ?_ ?_ (e₁.good g))
    · refine ⟨⟨trivial, rfl⟩, ⟨g.1.1, c1⟩, by simp [dead, live, conjOf, MPT.concl, addRoot],
        by simp [dead, live, conjOf, MPT.concl, addRoot], by simp [dead, live, conjOf, MPT.concl, addRoot],
        by simp [dead, live, conjOf, MPT.concl, addRoot, ty], fun z => ?_⟩
      by_cases e : z = 0::y
      · subst e; right; simp [dead, live, conjOf, MPT.concl, addRoot, c0]
      · left; simp [dead, live, conjOf, MPT.concl, addRoot, e]
    · funext z
      by_cases e : z = y
      · subst e; simp [dead, live, conjOf, MPT.concl, addRoot, andSeq, andV]
      by_cases e0 : z = 0::y
      · subst e0; simp [dead, live, conjOf, MPT.concl, addRoot, mixOp, c0]
      by_cases e1 : z = 1::y
      · subst e1; simp [dead, live, conjOf, MPT.concl, addRoot, mixOp, c1]
      simp [dead, live, conjOf, MPT.concl, addRoot, mixOp, andOp, e, e0, e1]

/-- The literal `(n, β)` is a leaf of the formula. -/
def Leafy (n : ℕ) (β : Bool) : Formula → Prop
  | .lit m γ => m = n ∧ γ = β
  | .conj A B | .disj A B => Leafy n β A ∨ Leafy n β B

/-- **A weakening opens down to any one of its literals.** -/
theorem tower (n : ℕ) (β : Bool) : ∀ (B : Formula) (z : Addr), Leafy n β B →
    ∃ (T : Context) (c : Addr), T.MarkFree ∧ z <:+ c ∧ ∀ t, MGood (.wk z B t) →
      REq (.wk z B t) (T.plug (.wk c (.lit n β) t))
  | .lit m γ, z, l => by
    obtain ⟨rfl, rfl⟩ := l
    exact ⟨.hole, z, trivial, List.suffix_refl _, fun t _ => REq.refl _⟩
  | .conj A B, z, .inl l => by
    obtain ⟨T, c, k, sf, e⟩ := tower n β A (0::z) l
    refine ⟨deadC false z B .star T, c, ⟨k, trivial⟩, (List.suffix_cons _ _).trans sf,
      fun t g => ?_⟩
    have o := open_dead (s := false) (A := B) (B := A) g
    rw [deadC_plug]
    exact o.trans (e t (dead_parts (o.good g)).1).dead
  | .conj A B, z, .inr l => by
    obtain ⟨T, c, k, sf, e⟩ := tower n β B (1::z) l
    refine ⟨deadC true z A .star T, c, ⟨trivial, k⟩, (List.suffix_cons _ _).trans sf,
      fun t g => ?_⟩
    have o := open_dead (s := true) (A := A) (B := B) g
    rw [deadC_plug]
    exact o.trans (e t (dead_parts (o.good g)).1).dead
  | .disj A B, z, .inl l => by
    obtain ⟨T, c, k, sf, e⟩ := tower n β A (0::z) l
    refine ⟨.un (.or₀ B) z T, c, k, (List.suffix_cons _ _).trans sf, fun t g => ?_⟩
    have o : REq (.wk z (.disj A B) t) (.un (.or₀ B) z (.wk (0::z) A t)) := by
      refine back' .o3c ⟨⟨g.1.1, wk_child g 0⟩, by simp [URule.seq, MPT.concl, addRoot],
        by simp [MPT.concl, addRoot, g.1.2]⟩ ?_ g
      funext w
      by_cases e : w = z
      · subst e; simp [URule.seq, MPT.concl, addRoot]
      by_cases e0 : w = 0::z
      · subst e0; simp [MPT.concl, addRoot, unOp, URule.digits, wk_child g 0]
      simp [MPT.concl, addRoot, unOp, URule.digits, e, e0]
    exact o.trans (e t (o.good g).un).un
  | .disj A B, z, .inr l => by
    obtain ⟨T, c, k, sf, e⟩ := tower n β B (1::z) l
    refine ⟨.un (.or₁ A) z T, c, k, (List.suffix_cons _ _).trans sf, fun t g => ?_⟩
    have o : REq (.wk z (.disj A B) t) (.un (.or₁ A) z (.wk (1::z) B t)) := by
      refine back' .o3d ⟨⟨g.1.1, wk_child g 1⟩, by simp [URule.seq, MPT.concl, addRoot],
        by simp [MPT.concl, addRoot, g.1.2]⟩ ?_ g
      funext w
      by_cases e : w = z
      · subst e; simp [URule.seq, MPT.concl, addRoot]
      by_cases e0 : w = 1::z
      · subst e0; simp [MPT.concl, addRoot, unOp, URule.digits, wk_child g 1]
      simp [MPT.concl, addRoot, unOp, URule.digits, e, e0]
    exact o.trans (e t (o.good g).un).un

end PWS.LKStar.Weak.Marked.Raw
