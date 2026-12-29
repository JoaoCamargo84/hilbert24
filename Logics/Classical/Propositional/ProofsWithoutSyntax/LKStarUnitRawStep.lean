import ProofsWithoutSyntax.LKStarUnitRawSound
import ProofsWithoutSyntax.LKStarUnitDMFRoot

/-! # Raw moves on LK*W derivations with units

The relation of `LKStarRawMFStep` with ⊤ and ⊥. The bit `b` says whether O4 and the units of Mix are
allowed. The rule `single` deletes a dead conjunct of width one. -/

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

/-! ## Syntax -/

def _root_.PWS.LKStar.Units.Structural.Weak.Marked.MPT.MarkFree : MPT → Prop
  | .one _ | .ax .. | .star => True
  | .un _ _ t | .wk _ _ t => t.MarkFree
  | .and _ t u | .mix t u => t.MarkFree ∧ u.MarkFree
  | .mark .. => False

def _root_.PWS.LKStar.Units.Structural.Weak.Marked.Context.MarkFree : Context → Prop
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

def _root_.PWS.LKStar.Units.Structural.Weak.Marked.Context.readdress (σ : Addr → Addr) : Context → Context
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
def _root_.PWS.LKStar.Units.Structural.Weak.Marked.Context.Has : Context → Addr → Prop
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

/-! ## The moves

The bit `b` records whether steps must keep the Mix count. -/

/-- O1–O3 and the removal of a weakened conjunction, and when `b` is false also O4 and the units
of Mix. -/
inductive TRule (b : Bool) : MPT → MPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : MPT} {d c : ℕ} (k : Copies d c) :
      TRule b (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x y : Addr} {A B : Formula} {p : MPT} :
      TRule b (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x y : Addr} {A : Formula} {r : URule} {p : MPT} (k : y ∉ Inputs r x) :
      TRule b (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p q : MPT} : TRule b (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p q : MPT} : TRule b (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x y : Addr} {A : Formula} {p q : MPT} (k : y ≠ 0::x) :
      TRule b (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x y : Addr} {B : Formula} {p q : MPT} (k : y ≠ 1::x) :
      TRule b (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o3a {x : Addr} {A : Formula} {p : MPT} :
      TRule b (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : MPT} :
      TRule b (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A B : Formula} {p : MPT} :
      TRule b (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A B : Formula} {p : MPT} :
      TRule b (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | wipe {s : Bool} {x : Addr} {A B : Formula} {p : MPT} :
      TRule b (dead s x A .star (.wk (live s :: x) B p)) (.wk x (conjOf s A B) p)
  | o4 {x : Addr} {A B : Formula} {p q : MPT} (k : b = false) :
      TRule b (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | m5L {p : MPT} (k : b = false) : TRule b (.mix .star p) p
  | m5R {p : MPT} (k : b = false) : TRule b (.mix p .star) p

lemma law_wipe : Law (dead s x A .star (.wk (live s :: x) B p)) (.wk x (conjOf s A B) p) := by
  cases s
  · exact (Rule.law .o4).trans (Rule.law .m5R).wk
  · exact (Rule.law .o4).trans (Rule.law .m5L).wk

lemma TRule.law (m : TRule b' p q) : Law p q := by
  cases m with
  | o2 k => exact Rule.law (.o2 k)
  | ww => exact Rule.law .ww
  | wun k => exact Rule.law (.wun k)
  | wmixL => exact Rule.law .wmixL
  | wmixR => exact Rule.law .wmixR
  | wandL k => exact Rule.law (.wandL k)
  | wandR k => exact Rule.law (.wandR k)
  | o3a => exact Rule.law .o3a
  | o3b => exact Rule.law .o3b
  | o3c => exact Rule.law .o3c
  | o3d => exact Rule.law .o3d
  | wipe => exact law_wipe
  | o4 => exact Rule.law .o4
  | m5L => exact Rule.law .m5L
  | m5R => exact Rule.law .m5R

lemma TRule.mixes (m : TRule true p q) : mMixes p = mMixes q := by
  cases m with
  | o4 k | m5L k | m5R k => cases k
  | @wipe s => cases s <;> simp [dead, mMixes]
  | _ => simp [mMixes]

/-- The exchanged and deleted parts, at a root. -/
inductive XRule : MPT → MPT → Prop where
  | exch {s : Bool} {x a b : Addr} {A : Formula} {ρ ρ' h : MPT}
      (l : h.concl (live s :: 2 :: x) ≠ none)
      (ha : live s :: 2 :: x <:+ a) (hb : live s :: 3 :: x <:+ b) :
      XRule (.un .ctr x (dead s (2::x) A ρ (dead s (3::x) A ρ' h)))
        (.un .ctr x (dead s (2::x) A ρ (dead s (3::x) A ρ' (h.readdress (swap a b)))))
  | excise {s : Bool} {y z : Addr} {A B : Formula} {n : ℕ} {β : Bool} {h : MPT}
      (o : h.MarkFree) (o' : mMixes h = 0) (hc : ∀ w, h.concl w ≠ none → w = live s :: y ∨ w = z)
      (hz : h.concl z = some (.lit n β)) (hB : h.concl (live s :: y) = some B) :
      XRule (dead s y A .star h) (.wk y (conjOf s A B) (.wk z (.lit n β) .star))
  /-- A dead conjunct of width one. Its derivation has only truth axioms. -/
  | single {s : Bool} {y : Addr} {A B : Formula} {h : MPT}
      (o : h.MarkFree) (o' : mMixes h = 0) (hc : ∀ w, h.concl w ≠ none → w = live s :: y)
      (hB : h.concl (live s :: y) = some B) :
      XRule (dead s y A .star h) (.wk y (conjOf s A B) .star)

inductive TStep (b : Bool) : MPT → MPT → Prop where
  | base {p q : MPT} : TRule b p q → MGood p → TStep b p q
  | ext {p q : MPT} : XRule p q → MGood p → MGood q → p.concl = q.concl → TStep b p q
  | perm {p q : MPT} : Rotation p q → TStep b p q
  | ctx {p q : MPT} (C : Context) : TStep b p q → TStep b (C.plug p) (C.plug q)

lemma TStep.structural (e : TStep b' p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | base m h => exact ⟨iff_of_true h.1 (m.law h).1, (m.law h).2.1.symm⟩
  | ext _ h k c => exact ⟨iff_of_true h.1 k.1, c⟩
  | perm h => exact ⟨iff_of_true h.sound.1.1 h.good.1, h.sound.2.2.concl.symm⟩
  | ctx C _ ih => exact ⟨plug_wf C ih.2 ih.1, plug_concl C ih.2⟩

lemma TStep.markFree (e : TStep b' p q) : p.MarkFree ↔ q.MarkFree := by
  induction e with
  | base m h =>
    cases m with
    | @wipe s => cases s <;> simp [dead, MPT.MarkFree]
    | _ => simp [MPT.MarkFree]
  | ext m =>
    cases m with
    | @exch s => cases s <;> simp [dead, MPT.MarkFree]
    | @excise s _ _ _ _ _ _ _ o => cases s <;> simp [dead, MPT.MarkFree, o]
    | @single s _ _ _ _ o => cases s <;> simp [dead, MPT.MarkFree, o]
  | perm m => cases m <;> simp [MPT.MarkFree] <;> tauto
  | ctx C _ ih => simp only [markFree_plug, ih]

lemma TStep.mixes (e : TStep b' p q) : b' = true → mMixes p = mMixes q := by
  induction e with
  | base m h => rintro rfl; exact m.mixes
  | ext m =>
    intro _
    cases m with
    | @exch s => cases s <;> simp [dead, mMixes]
    | @excise s _ _ _ _ _ _ _ _ o => cases s <;> simp [dead, mMixes, o]
    | @single s _ _ _ _ _ o => cases s <;> simp [dead, mMixes, o]
  | perm m => exact fun _ => m.counts.1
  | @ctx p q C _ ih =>
    intro e
    rw [(C.counts (p := p)).1, (C.counts (p := q)).1, ih e]

def RE (b : Bool) : MPT → MPT → Prop := Relation.EqvGen (TStep b)

namespace RE

lemma one (e : TStep b' p q) : RE b' p q := .rel _ _ e
lemma refl (p : MPT) : RE b' p p := Relation.EqvGen.refl _
lemma symm (e : RE b' p q) : RE b' q p := Relation.EqvGen.symm _ _ e
lemma trans (e : RE b' p q) (d : RE b' q t) : RE b' p t := Relation.EqvGen.trans _ _ _ e d
lemma single (m : TRule b' p q) (h : MGood p) : RE b' p q := one (.base m h)
lemma rot (m : Rotation p q) : RE b' p q := one (.perm m)
lemma ctx (C : Context) (e : RE b' p q) : RE b' (C.plug p) (C.plug q) := by
  induction e with
  | rel _ _ s => exact one (.ctx C s)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j
lemma wk (e : RE b' p q) : RE b' (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : RE b' p q) : RE b' (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma andL (e : RE b' p q) : RE b' (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : RE b' p q) : RE b' (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : RE b' p q) : RE b' (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : RE b' p q) : RE b' (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)
lemma dead (e : RE b' p q) : RE b' (dead s x A ρ p) (dead s x A ρ q) := by
  have := e.ctx (deadC s x A ρ .hole)
  rwa [deadC_plug, deadC_plug] at this
lemma structural (e : RE b' p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | rel _ _ s => exact s.structural
  | refl => exact ⟨Iff.rfl, rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm, i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1, i.2.trans j.2⟩
lemma good (e : RE b' p q) (h : MGood p) : MGood q :=
  ⟨e.structural.1.mp h.1, by rw [← e.structural.2]; exact h.2⟩
lemma markFree (e : RE b' p q) : p.MarkFree ↔ q.MarkFree := by
  induction e with
  | rel _ _ s => exact s.markFree
  | refl => exact Iff.rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma mixes (e : RE true p q) : mMixes p = mMixes q := by
  induction e with
  | rel _ _ s => exact s.mixes rfl
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end RE

/-- A rule read backwards. -/
lemma back (w : p.WF) (c : p.concl = q.concl) (h : MGood q) (m : TRule b' p q) : RE b' q p :=
  (RE.single m ⟨w, by rw [c]; exact h.2⟩).symm

lemma back' (m : TRule b' p q) (w : p.WF) (c : p.concl = q.concl) (h : MGood q) : RE b' q p :=
  back w c h m

lemma seq_pad (b : y ∉ Inputs r x) : r.seq x (MPT.wk y A p).concl = r.seq x p.concl := by
  have k (d : ℕ) (hd : d ∈ r.digits) : (MPT.wk y A p).concl (d::x) = p.concl (d::x) := by
    have : d::x ≠ y := by rintro rfl; exact b (List.mem_map.mpr ⟨d, hd, rfl⟩)
    simp [MPT.concl, addRoot, this]
  cases r <;> simp only [URule.seq] <;> simp only [URule.digits] at k <;>
    simp [k 0, k 1, k 2, k 3] <;> grind

lemma back_wun (h : MGood (.wk y A (.un r x p))) :
    RE b' (.wk y A (.un r x p)) (.un r x (.wk y A p)) := by
  have nx : y ≠ x := by rintro rfl; exact h.wk.un_seq h.1.2
  have hx : (MPT.wk y A (.un r x p)).concl x ≠ none := by
    have := h.wk.un_seq
    simpa [MPT.concl, addRoot, nx.symm] using this
  have hy : (MPT.wk y A (.un r x p)).concl y ≠ none := by simp [MPT.concl, addRoot]
  have b : y ∉ Inputs r x := by
    intro m
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp m
    exact nx (h.2 x (d::x) hx hy (List.suffix_cons _ _)).symm
  have py : p.concl y = none := by
    have := h.1.2
    simpa only [MPT.concl, unOp_of_ne _ _ nx b] using this
  have px : (MPT.wk y A p).concl x = none := by
    simpa [MPT.concl, addRoot, nx.symm] using h.wk.1.2.2
  refine back ⟨⟨h.1.1.1, py⟩, by rw [seq_pad b]; exact h.1.1.2.1, px⟩ ?_ h (.wun b)
  change unOp r x (r.seq x (MPT.wk y A p).concl) (MPT.wk y A p).concl = _
  rw [seq_pad b]
  funext z
  by_cases e : z = x
  · subst e; simp [MPT.concl, addRoot, nx.symm]
  by_cases i : z ∈ Inputs r x
  · have : z ≠ y := by rintro rfl; exact b i
    rw [unOp_input _ _ i]
    simp only [MPT.concl, addRoot, ite_eq_right this]
    exact (unOp_input _ _ i).symm
  · rw [unOp_of_ne _ _ e i]
    simp only [MPT.concl, addRoot, unOp_of_ne _ _ e i]

lemma back_wmixL (h : MGood (.wk y A (.mix p q))) :
    RE b' (.wk y A (.mix p q)) (.mix (.wk y A p) q) := by
  obtain ⟨⟨a, b, d⟩, n⟩ := h.1
  have np : p.concl y = none := by by_contra m; exact mix_ne_none_left m n
  have nq : q.concl y = none := by by_contra m; exact mix_ne_none_right m n
  refine back ⟨⟨a, np⟩, b, fun z => ?_⟩ ?_ h .wmixL
  · by_cases e : z = y
    · subst e; exact .inr nq
    · simpa [MPT.concl, addRoot, e] using d z
  · funext z
    by_cases e : z = y <;> simp [MPT.concl, addRoot, mixOp, e]

lemma back_wmixR (h : MGood (.wk y A (.mix p q))) :
    RE b' (.wk y A (.mix p q)) (.mix p (.wk y A q)) := by
  obtain ⟨⟨a, b, d⟩, n⟩ := h.1
  have np : p.concl y = none := by by_contra m; exact mix_ne_none_left m n
  have nq : q.concl y = none := by by_contra m; exact mix_ne_none_right m n
  refine back ⟨a, ⟨b, nq⟩, fun z => ?_⟩ ?_ h .wmixR
  · by_cases e : z = y
    · subst e; exact .inl np
    · simpa [MPT.concl, addRoot, e] using d z
  · funext z
    by_cases e : z = y <;> simp [MPT.concl, addRoot, mixOp, e, np]

lemma wk_and_facts (h : MGood (.wk y A (.and x p q))) :
    y ≠ x ∧ y ≠ 0::x ∧ y ≠ 1::x ∧ p.concl y = none ∧ q.concl y = none := by
  have nx : y ≠ x := by rintro rfl; exact h.wk.and_self h.1.2
  have hx : (MPT.wk y A (.and x p q)).concl x ≠ none := by
    have := h.wk.and_self
    simpa [MPT.concl, addRoot, nx.symm] using this
  have hy : (MPT.wk y A (.and x p q)).concl y ≠ none := by simp [MPT.concl, addRoot]
  have k (d : ℕ) : y ≠ d::x := by
    rintro rfl
    exact nx (h.2 x (d::x) hx hy (List.suffix_cons _ _)).symm
  have := h.1.2
  simp only [MPT.concl, andOp_of_ne _ _ _ nx (k 0) (k 1), Option.or_eq_none_iff] at this
  exact ⟨nx, k 0, k 1, this⟩

lemma back_wandL (h : MGood (.wk y A (.and x p q))) :
    RE b' (.wk y A (.and x p q)) (.and x (.wk y A p) q) := by
  obtain ⟨nx, n0, n1, np, nq⟩ := wk_and_facts h
  obtain ⟨a, b, l, r, px, qx, d⟩ := h.1.1
  refine back ⟨⟨a, np⟩, b, ?_, r, ?_, qx, fun z => ?_⟩ ?_ h (.wandL n0)
  · simpa [MPT.concl, addRoot, n0.symm] using l
  · simpa [MPT.concl, addRoot, nx.symm] using px
  · by_cases e : z = y
    · subst e; exact .inr nq
    · simpa [MPT.concl, addRoot, e] using d z
  · funext z
    by_cases e : z = y
    · subst e; simp [MPT.concl, addRoot, andOp, nx, n0, n1]
    · by_cases e' : z = x <;> simp [MPT.concl, addRoot, andOp, e, e', andSeq, andV, n0.symm, nx.symm]

lemma back_wandR (h : MGood (.wk y A (.and x p q))) :
    RE b' (.wk y A (.and x p q)) (.and x p (.wk y A q)) := by
  obtain ⟨nx, n0, n1, np, nq⟩ := wk_and_facts h
  obtain ⟨a, b, l, r, px, qx, d⟩ := h.1.1
  refine back ⟨a, ⟨b, nq⟩, l, ?_, px, ?_, fun z => ?_⟩ ?_ h (.wandR n1)
  · simpa [MPT.concl, addRoot, n1.symm] using r
  · simpa [MPT.concl, addRoot, nx.symm] using qx
  · by_cases e : z = y
    · subst e; exact .inl np
    · simpa [MPT.concl, addRoot, e] using d z
  · funext z
    by_cases e : z = y
    · subst e; simp [MPT.concl, addRoot, andOp, nx, n0, n1, np]
    · by_cases e' : z = x <;> simp [MPT.concl, addRoot, andOp, e, e', andSeq, andV, n1.symm, nx.symm]

lemma mark_good (h : MGood p) (m : p.concl y ≠ none) : MGood (.mark y p) := ⟨⟨h.1, m⟩, h.2⟩

lemma and_mixR_back (h : MGood (.and x p (.mix q t))) (m : q.concl (1::x) ≠ none) :
    RE b' (.and x p (.mix q t)) (.mix (.and x p q) t) := by
  have H := h
  obtain ⟨⟨wp, ⟨wq, wt, dq⟩, l, r, px, qx, d⟩, i⟩ := H
  have qx' : q.concl x = none ∧ t.concl x = none := by
    simpa [MPT.concl, mixOp, Option.or_eq_none_iff] using qx
  have t1 : t.concl (1::x) = none := (dq _).resolve_left m
  have t0 : t.concl (0::x) = none := by
    by_contra k; exact l ((d _).resolve_right (mix_ne_none_right k))
  have dpq : Disj p.concl q.concl := fun z => (d z).imp_right fun e => by
    by_contra k; exact mix_ne_none_left k e
  have dpt : Disj p.concl t.concl := fun z => (d z).imp_right fun e => by
    by_contra k; exact mix_ne_none_right k e
  have w : (MPT.mix (.and x p q) t).WF := by
    refine ⟨⟨wp, wq, l, m, px, qx'.1, dpq⟩, wt, fun z => ?_⟩
    by_cases a : z = x
    · subst a; exact .inr qx'.2
    by_cases b : z = 0::x
    · subst b; exact .inr t0
    by_cases c : z = 1::x
    · subst c; exact .inr t1
    rcases hz : t.concl z with _ | T
    · exact .inr rfl
    · left
      have e₁ := (dpt z).resolve_right (by simp [hz])
      have e₂ := (dq z).resolve_right (by simp [hz])
      simp [MPT.concl, andOp, a, b, c, e₁, e₂]
  have c : (MPT.mix (.and x p q) t).concl = (MPT.and x p (.mix q t)).concl := by
    funext z
    by_cases a : z = x
    · subst a
      rcases e : q.concl (1::z) with _ | Q
      · exact (m e).elim
      · simp [MPT.concl, andOp, mixOp, andSeq, andV, e, qx'.2]
    by_cases b : z = 0::x
    · subst b; simp [MPT.concl, andOp, mixOp, t0]
    by_cases c : z = 1::x
    · subst c; simp [MPT.concl, andOp, mixOp, t1]
    simp [MPT.concl, andOp, mixOp, a, b, c, Option.or_assoc]
  exact (RE.rot (.ma01 ⟨w, by rw [c]; exact i⟩)).symm

lemma and_mixL_back (h : MGood (.and x (.mix q t) p)) (m : q.concl (0::x) ≠ none) :
    RE b' (.and x (.mix q t) p) (.mix (.and x q p) t) := by
  have H := h
  obtain ⟨⟨⟨wq, wt, dq⟩, wp, r, l, qx, px, d⟩, i⟩ := H
  have qx' : q.concl x = none ∧ t.concl x = none := by
    simpa [MPT.concl, mixOp, Option.or_eq_none_iff] using qx
  have t0 : t.concl (0::x) = none := (dq _).resolve_left m
  have t1 : t.concl (1::x) = none := by
    by_contra k; exact l ((d _).resolve_left (mix_ne_none_right k))
  have dqp : Disj q.concl p.concl := fun z => (d z).imp_left fun e => by
    by_contra k; exact mix_ne_none_left k e
  have dtp : Disj t.concl p.concl := fun z => (d z).imp_left fun e => by
    by_contra k; exact mix_ne_none_right k e
  have w : (MPT.mix (.and x q p) t).WF := by
    refine ⟨⟨wq, wp, m, l, qx'.1, px, dqp⟩, wt, fun z => ?_⟩
    by_cases a : z = x
    · subst a; exact .inr qx'.2
    by_cases b : z = 0::x
    · subst b; exact .inr t0
    by_cases c : z = 1::x
    · subst c; exact .inr t1
    rcases hz : t.concl z with _ | T
    · exact .inr rfl
    · left
      have e₁ := (dtp z).resolve_left (by simp [hz])
      have e₂ := (dq z).resolve_right (by simp [hz])
      simp [MPT.concl, andOp, a, b, c, e₁, e₂]
  have c : (MPT.mix (.and x q p) t).concl = (MPT.and x (.mix q t) p).concl := by
    funext z
    by_cases a : z = x
    · subst a
      rcases e : q.concl (0::z) with _ | Q
      · exact (m e).elim
      · simp [MPT.concl, andOp, mixOp, andSeq, andV, e, qx'.2]
    by_cases b : z = 0::x
    · subst b; simp [MPT.concl, andOp, mixOp, t0]
    by_cases c : z = 1::x
    · subst c; simp [MPT.concl, andOp, mixOp, t1]
    rcases dq z with e | e <;> rcases dtp z with e' | e' <;>
      simp [MPT.concl, andOp, mixOp, a, b, c, e, e']
  exact (RE.rot (.ma00 ⟨w, by rw [c]; exact i⟩)).symm

lemma indep_un {F : MPT} (h : MGood F) (hx : F.concl x ≠ none) (hy : F.concl y ≠ none)
    (n : x ≠ y) : Indep x y :=
  ⟨fun e => n (h.2 x y hx hy e), fun e => n (h.2 y x hy hx e).symm⟩

/-- Side addresses of an input of a conjunction survive in its conclusion. -/
lemma and_live_right (h : MGood (.and x p q)) (m : q.concl y ≠ none) (n : y ≠ 1::x) :
    (MPT.and x p q).concl y ≠ none ∧ y ≠ x := by
  obtain ⟨_, _, _, qx, _, _, q0⟩ := h.and_facts
  have a : y ≠ x := by rintro rfl; exact m qx
  have b : y ≠ 0::x := by rintro rfl; exact m q0
  refine ⟨?_, a⟩
  simp only [MPT.concl, andOp_of_ne _ _ _ a b n]
  cases p.concl y <;> simp_all

lemma and_live_left (h : MGood (.and x p q)) (m : p.concl y ≠ none) (n : y ≠ 0::x) :
    (MPT.and x p q).concl y ≠ none ∧ y ≠ x := by
  obtain ⟨_, _, px, _, _, p1, _⟩ := h.and_facts
  have a : y ≠ x := by rintro rfl; exact m px
  have b : y ≠ 1::x := by rintro rfl; exact m p1
  refine ⟨?_, a⟩
  simp only [MPT.concl, andOp_of_ne _ _ _ a n b]
  exact or_ne_none_left m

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

lemma _root_.PWS.LKStar.Units.Structural.Weak.Marked.MPT.occurs_of_concl {t : MPT} {z : Addr}
    (h : t.concl z ≠ none) : t.Occurs z := by
  induction t with
  | one a =>
    by_contra k
    exact h (by simp [MPT.concl, oneOp, show z ≠ a from k])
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
    RE b' (.wk z F (K.plug t)) (K.plug (.wk z F t)) := by
  induction K with
  | hole => exact RE.refl _
  | mark => exact k.elim
  | wk x A C ih =>
    have e : RE b' (.wk z F (.wk x A (C.plug t))) _ := RE.single .ww g
    exact e.trans (ih k (e.good g).wk).wk
  | un r x C ih =>
    have e := back_wun (b' := b') g
    exact e.trans (ih k (e.good g).un).un
  | mixL C q ih =>
    have e := back_wmixL (b' := b') g
    exact e.trans (ih k.1 (e.good g).mix.1).mixL
  | mixR p C ih =>
    have e := back_wmixR (b' := b') g
    exact e.trans (ih k.2 (e.good g).mix.2).mixR
  | andL x C q ih =>
    have e := back_wandL (b' := b') g
    exact e.trans (ih k.1 (e.good g).and.1).andL
  | andR x p C ih =>
    have e := back_wandR (b' := b') g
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
    RE b' (dead s y A ρ (K.plug t)) (K.plug (dead s y A ρ t)) := by
  have reach {K : Context} (k : K.MarkFree) (W : MGood (.wk (live s :: y) B (K.plug t₀))) :
      (K.plug t).concl (live s :: y) ≠ none := by
    rw [plug_concl K c, ← (wk_into (b' := b') k W).structural.2]
    simp [MPT.concl, addRoot]
  induction K with
  | hole => exact RE.refl _
  | mark => exact k.elim
  | wk x F C ih =>
    have n : x ≠ live s :: y := Ne.symm (wk_apart W.1.2).1
    have e : RE b' (dead s y A ρ (.wk x F (C.plug t))) (.wk x F (dead s y A ρ (C.plug t))) := by
      cases s
      · exact RE.single (.wandL n) g
      · exact RE.single (.wandR n) g
    exact e.trans (ih k (e.good g).wk ((RE.single (b' := b') .ww W).good W).wk).wk
  | un r x C ih =>
    have f := wk_un_fresh W
    have gu : MGood (.un r x (C.plug t)) := (dead_parts g).1
    have l := dead_live g gu.un_seq f.1.symm
    have i := indep_un g (dead_parts g).2.2.2 l.1 l.2.symm
    have e : RE b' (dead s y A ρ (.un r x (C.plug t))) (.un r x (dead s y A ρ (C.plug t))) := by
      cases s
      · exact RE.rot (.andL i g)
      · exact RE.rot (.andR i g)
    exact e.trans (ih k (e.good g).un ((back_wun (b' := b') W).good W).un).un
  | mixL C q ih =>
    have W' := ((back_wmixL (b' := b') W).good W).mix.1
    have l := reach k.1 W'
    have e : RE b' (dead s y A ρ (.mix (C.plug t) q)) (.mix (dead s y A ρ (C.plug t)) q) := by
      cases s
      · exact (RE.rot (.ma00 ((and_mixL_back (b' := b') g l).good g))).symm
      · exact (RE.rot (.ma01 ((and_mixR_back (b' := b') g l).good g))).symm
    exact e.trans (ih k.1 (e.good g).mix.1 W').mixL
  | mixR q C ih =>
    have W' := ((back_wmixR (b' := b') W).good W).mix.2
    have l := reach k.2 W'
    have e₀ : RE b' (dead s y A ρ (.mix q (C.plug t))) (dead s y A ρ (.mix (C.plug t) q)) :=
      (RE.rot (.mixComm (dead_parts g).1)).dead
    have g₀ := e₀.good g
    have e : RE b' (dead s y A ρ (.mix (C.plug t) q)) (.mix (dead s y A ρ (C.plug t)) q) := by
      cases s
      · exact (RE.rot (.ma00 ((and_mixL_back (b' := b') g₀ l).good g₀))).symm
      · exact (RE.rot (.ma01 ((and_mixR_back (b' := b') g₀ l).good g₀))).symm
    have g₁ := e.good g₀
    exact ((e₀.trans e).trans (RE.rot (.mixComm g₁))).trans (ih k.2 g₁.mix.1 W').mixR
  | andL x C q ih =>
    have f := wk_and_facts W
    have W' := ((back_wandL (b' := b') W).good W).and.1
    have l := reach k.1 W'
    have gu : MGood (.and x (C.plug t) q) := (dead_parts g).1
    have m := dead_live g gu.and_self f.1.symm
    have i := indep_un g (dead_parts g).2.2.2 m.1 m.2.symm
    have e : RE b' (dead s y A ρ (.and x (C.plug t) q)) (.and x (dead s y A ρ (C.plug t)) q) := by
      cases s
      · exact RE.rot (.aa00 i l g)
      · exact RE.rot (.aa10 i l g)
    exact e.trans (ih k.1 (e.good g).and.1 W').andL
  | andR x q C ih =>
    have f := wk_and_facts W
    have W' := ((back_wandR (b' := b') W).good W).and.2
    have l := reach k.2 W'
    have gu : MGood (.and x q (C.plug t)) := (dead_parts g).1
    have m := dead_live g gu.and_self f.1.symm
    have i := indep_un g (dead_parts g).2.2.2 m.1 m.2.symm
    have e : RE b' (dead s y A ρ (.and x q (C.plug t))) (.and x q (dead s y A ρ (C.plug t))) := by
      cases s
      · exact RE.rot (.aa01 i l g)
      · exact RE.rot (.aa11 i l g)
    exact e.trans (ih k.2 (e.good g).and.2 W').andR

/-! ## Opening a weakening -/

lemma wk_child (g : MGood (.wk y F t)) (d : ℕ) : t.concl (d::y) = none := by
  have := g.child_none (y := y) (by simp [MPT.concl, addRoot]) d
  simpa [MPT.concl, addRoot] using this

/-- A weakened conjunction as a dead conjunction over `∗`. -/
lemma open_loose (g : MGood (.wk y (conjOf s A B) t)) :
    RE false (.wk y (conjOf s A B) t) (dead s y A .star (.wk (live s :: y) B t)) := by
  have c0 := wk_child g 0
  have c1 := wk_child g 1
  have ty := g.1.2
  cases s
  · have e₁ : RE false (.wk y (.conj B A) t) (.wk y (.conj B A) (.mix t .star)) :=
      (back' (.m5R rfl) ⟨g.1.1, trivial, fun z => .inr rfl⟩ (by
        funext z; simp [MPT.concl, mixOp]) g.wk).wk
    refine e₁.trans (back' (.o4 rfl) ?_ ?_ (e₁.good g))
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
  · have e₁ : RE false (.wk y (.conj A B) t) (.wk y (.conj A B) (.mix .star t)) :=
      (back' (.m5L rfl) ⟨trivial, g.1.1, fun z => .inl rfl⟩ (by
        funext z; simp [MPT.concl, mixOp]) g.wk).wk
    refine e₁.trans (back' (.o4 rfl) ?_ ?_ (e₁.good g))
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

/-- The same without a change of the Mix count. -/
lemma open_dead (g : MGood (.wk y (conjOf s A B) t)) :
    RE b' (.wk y (conjOf s A B) t) (dead s y A .star (.wk (live s :: y) B t)) :=
  (RE.single .wipe ((open_loose g).good g)).symm

/-- The literal or constant `L` is a leaf of the formula. -/
def Leafy (L : Formula) : Formula → Prop
  | .top => .top = L
  | .bot => .bot = L
  | .lit m γ => .lit m γ = L
  | .conj A B | .disj A B => Leafy L A ∨ Leafy L B

/-- **A weakening opens down to any one of its leaves.** -/
theorem tower (b' : Bool) (L : Formula) : ∀ (B : Formula) (z : Addr), Leafy L B →
    ∃ (T : Context) (c : Addr), (T.MarkFree ∧ mMixes (T.plug .star) = 0) ∧ z <:+ c ∧ ∀ t, MGood (.wk z B t) →
      RE b' (.wk z B t) (T.plug (.wk c L t))
  | .top, z, l | .bot, z, l | .lit .., z, l => by
    obtain rfl := l
    exact ⟨.hole, z, ⟨trivial, rfl⟩, List.suffix_refl _, fun t _ => RE.refl _⟩
  | .conj A B, z, .inl l => by
    obtain ⟨T, c, k, sf, e⟩ := tower b' L A (0::z) l
    refine ⟨deadC false z B .star T, c, ⟨⟨k.1, trivial⟩, by simp [deadC, Context.plug, mMixes, k.2]⟩, (List.suffix_cons _ _).trans sf,
      fun t g => ?_⟩
    have o := open_dead (b' := b') (s := false) (A := B) (B := A) g
    rw [deadC_plug]
    exact o.trans (e t (dead_parts (o.good g)).1).dead
  | .conj A B, z, .inr l => by
    obtain ⟨T, c, k, sf, e⟩ := tower b' L B (1::z) l
    refine ⟨deadC true z A .star T, c, ⟨⟨trivial, k.1⟩, by simp [deadC, Context.plug, mMixes, k.2]⟩, (List.suffix_cons _ _).trans sf,
      fun t g => ?_⟩
    have o := open_dead (b' := b') (s := true) (A := A) (B := B) g
    rw [deadC_plug]
    exact o.trans (e t (dead_parts (o.good g)).1).dead
  | .disj A B, z, .inl l => by
    obtain ⟨T, c, k, sf, e⟩ := tower b' L A (0::z) l
    refine ⟨.un (.or₀ B) z T, c, ⟨k.1, by simpa [Context.plug, mMixes] using k.2⟩, (List.suffix_cons _ _).trans sf, fun t g => ?_⟩
    have o : RE b' (.wk z (.disj A B) t) (.un (.or₀ B) z (.wk (0::z) A t)) := by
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
    obtain ⟨T, c, k, sf, e⟩ := tower b' L B (1::z) l
    refine ⟨.un (.or₁ A) z T, c, ⟨k.1, by simpa [Context.plug, mMixes] using k.2⟩, (List.suffix_cons _ _).trans sf, fun t g => ?_⟩
    have o : RE b' (.wk z (.disj A B) t) (.un (.or₁ A) z (.wk (1::z) B t)) := by
      refine back' .o3d ⟨⟨g.1.1, wk_child g 1⟩, by simp [URule.seq, MPT.concl, addRoot],
        by simp [MPT.concl, addRoot, g.1.2]⟩ ?_ g
      funext w
      by_cases e : w = z
      · subst e; simp [URule.seq, MPT.concl, addRoot]
      by_cases e0 : w = 1::z
      · subst e0; simp [MPT.concl, addRoot, unOp, URule.digits, wk_child g 1]
      simp [MPT.concl, addRoot, unOp, URule.digits, e, e0]
    exact o.trans (e t (o.good g).un).un

end PWS.LKStar.Units.Structural.Weak.Marked.Raw
