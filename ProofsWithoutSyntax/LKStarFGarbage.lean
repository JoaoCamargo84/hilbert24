import ProofsWithoutSyntax.LKStarFLocal

/-! # Proposition G_F: the O-moves are garbage collection

`G5_OBSTRUCTION.md` §6. For every instance `l ⇌ r` of O1, O2 on any formula, O3,
O4 and O5, `gc l = gc r`, where `gc` is the full garbage collection of
`LKStarFCollect`, defined from the excision `ε` on full proofs. O5 is stated
for atomic axioms, as in the paper, and also for compound identities.

The proof compares `ε l` with `ε r` directly. O2 uses that excision commutes
with the readdressing `dropCopy`, which is injective and uniform on every
address of the premise (`prune_readdress`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type} {x y : Addr} {A B C : Formula} {p q : FPT}

/-- Equal conclusions and equal excisions give equal garbage collections. -/
theorem gc_eq_of {l r : FPT} (c : l.concl = r.concl) (e : ε l = ε r) : gc l = gc r := by
  have k : excCore l = excCore r := by simp only [excCore, e]
  unfold gc
  rw [dead_eq c (by rw [k]), c, k]

/-! ## O5 with a compound identity -/

/-- A compound identity with port `x`, in either orientation. -/
def idAt (x y : Addr) (C : Formula) : Bool → FPT
  | true => .ident y x C
  | false => .ident x y C

theorem law_m4idAt (b : Bool) :
    Law (.mark x (idAt x y C b)) (.wk x (cond b C.dual C) (.wk y (cond b C C.dual) .star)) := by
  cases b
  · exact law_m4id (.inl rfl)
  · exact (law_m4id (.inr rfl)).trans law_ww

theorem law_o5Rid (b : Bool) :
    Law (.and x (.wk (0::x) A p) (idAt (1::x) y C b))
      (.wk x (.conj A (cond b C.dual C)) (.wk y (cond b C C.dual) p)) := by
  apply law_m1R.trans
  apply ((law_m4idAt b).andR).trans
  apply law_o4.trans
  apply law_wmixR.wk.trans
  exact law_m5R.wk.wk

theorem law_o5Lid (b : Bool) :
    Law (.and x (idAt (0::x) y C b) (.wk (1::x) B q))
      (.wk x (.conj (cond b C.dual C) B) (.wk y (cond b C C.dual) q)) := by
  apply law_m1L.trans
  apply ((law_m4idAt b).andL).trans
  apply law_o4.trans
  apply law_wmixL.wk.trans
  exact law_m5L.wk.wk

/-! ## The O-moves -/

/-- The moves O1–O5 of `G5_OBSTRUCTION.md` §6, for full proofs. O2 acts on any
formula; O5 acts on an atomic axiom or a compound identity. -/
inductive Garbage : FPT → FPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : FPT} {d c : ℕ} (b : Copies d c) :
      Garbage (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x y : Addr} {A B : Formula} {p : FPT} :
      Garbage (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x y : Addr} {A : Formula} {r : URule} {p : FPT} (b : y ∉ Inputs r x) :
      Garbage (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p q : FPT} :
      Garbage (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p q : FPT} :
      Garbage (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x y : Addr} {A : Formula} {p q : FPT} (b : y ≠ 0::x) :
      Garbage (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x y : Addr} {B : Formula} {p q : FPT} (b : y ≠ 1::x) :
      Garbage (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o3a {x : Addr} {A : Formula} {p : FPT} :
      Garbage (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : FPT} :
      Garbage (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A B : Formula} {p : FPT} :
      Garbage (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A B : Formula} {p : FPT} :
      Garbage (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | o4 {x : Addr} {A B : Formula} {p q : FPT} :
      Garbage (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o5R {x y : Addr} {A : Formula} {p : FPT} (b : Bool) (n : ℕ) :
      Garbage (.and x (.wk (0::x) A p) (axAt (1::x) y n b))
        (.wk x (.conj A (lit n b)) (.wk y (lit n (!b)) p))
  | o5L {x y : Addr} {B : Formula} {q : FPT} (b : Bool) (n : ℕ) :
      Garbage (.and x (axAt (0::x) y n b) (.wk (1::x) B q))
        (.wk x (.conj (lit n b) B) (.wk y (lit n (!b)) q))
  | o5Rid {x y : Addr} {A C : Formula} {p : FPT} (b : Bool) :
      Garbage (.and x (.wk (0::x) A p) (idAt (1::x) y C b))
        (.wk x (.conj A (cond b C.dual C)) (.wk y (cond b C C.dual) p))
  | o5Lid {x y : Addr} {B C : Formula} {q : FPT} (b : Bool) :
      Garbage (.and x (idAt (0::x) y C b) (.wk (1::x) B q))
        (.wk x (.conj (cond b C.dual C) B) (.wk y (cond b C C.dual) q))

/-- Every O-move preserves the conclusion and the Hughes drawing. -/
theorem Garbage.law {l r : FPT} (g : Garbage l r) : Law l r := by
  cases g with
  | o2 b => exact (Rule.o2 b).law
  | ww => exact Rule.ww.law
  | wun b => exact (Rule.wun b).law
  | wmixL => exact Rule.wmixL.law
  | wmixR => exact Rule.wmixR.law
  | wandL b => exact (Rule.wandL b).law
  | wandR b => exact (Rule.wandR b).law
  | o3a => exact Rule.o3a.law
  | o3b => exact Rule.o3b.law
  | o3c => exact Rule.o3c.law
  | o3d => exact Rule.o3d.law
  | o4 => exact Rule.o4.law
  | o5R b n => exact law_o5R b n
  | o5L b n => exact law_o5L b n
  | o5Rid b => exact law_o5Rid b
  | o5Lid b => exact law_o5Lid b

/-! ## Excision of the two sides -/

lemma Part.join_zero (a : Part ι) : a.join .zero = a := by cases a <;> rfl

lemma Part.zero_join (a : Part ι) : (Part.zero : Part ι).join a = a := rfl

lemma Part.rebuild_congr (a : Part ι) (r : URule) (x : Addr) {Γ Γ' : ASeq}
    (h : ∀ z ∈ Inputs r x, Γ z = Γ' z) : a.rebuild r x Γ = a.rebuild r x Γ' := by
  cases r with
  | or₂ =>
    simp only [Part.rebuild, h (0::x) (by simp [Inputs, URule.digits]),
      h (1::x) (by simp [Inputs, URule.digits])]
  | _ => rfl

/-- Absent conclusions stay absent, for every labelling. -/
lemma absent_any (hp : FGood p) {z : Addr} (n : p.concl z = none) (g : p.Wire → κ) :
    (prune p g ∅).concl z = none := by
  rw [concl_of_proof (prune_label p g _root_.id ∅)]
  exact (prune_result hp Function.injective_id ∅).absent z n

lemma prune_axAt_dead (n : ℕ) (b : Bool) (g : (axAt x y n b).Wire → κ) :
    prune (axAt x y n b) g (force ∅ x True) = .zero := by
  cases b <;> simp [axAt, prune, force]

lemma prune_idAt_dead (b : Bool) (g : (idAt x y C b).Wire → κ) :
    prune (idAt x y C b) g (force ∅ x True) = .zero := by
  cases b <;> simp [idAt, prune, force]

lemma prune_axAt_live (n : ℕ) (b : Bool) (g : (axAt x y n b).Wire → κ) :
    (prune (axAt x y n b) g ∅).concl x ≠ none := by
  cases b <;> simp [axAt, prune, Part.concl, FPT.concl, axOp]
  split_ifs <;> simp

lemma prune_idAt_live (b : Bool) (g : (idAt x y C b).Wire → κ) :
    (prune (idAt x y C b) g ∅).concl x ≠ none := by
  cases b <;> simp [idAt, prune, Part.concl, FPT.concl, axOp]
  split_ifs <;> simp

lemma ε_wun {r : URule} (b : y ∉ Inputs r x) :
    ε (.un r x (.wk y A p)) = ε (.wk y A (.un r x p)) := by
  show ((prune p _root_.id (pull ∅ r x)).rebuild r x (FPT.concl (.wk y A p))).proof =
    ((prune p _root_.id (pull ∅ r x)).rebuild r x p.concl).proof
  rw [Part.rebuild_congr _ r x fun z hz => ?_]
  have : z ≠ y := fun e => b (e ▸ hz)
  simp [FPT.concl, addRoot, this]

lemma ε_o3a (h : FGood (.un .or₂ x (.wk (0::x) A p))) :
    ε (.un .or₂ x (.wk (0::x) A p)) = ε (.un (.or₁ A) x p) := by
  have a0 : ∀ {κ : Type} (g : (FPT.un .or₂ x (.wk (0::x) A p)).Wire → κ),
      (prune p g ∅).concl (0::x) = none :=
    fun g => absent_any h.un.wk h.1.1.2 g
  have e : (FPT.wk (0::x) A p).concl (0::x) = some A := by simp [FPT.concl, addRoot]
  simp only [ε, excise, prune, pull_empty, Part.rebuild, a0, ↓reduceIte, e, Option.getD_some]
  rfl

lemma ε_o3b (h : FGood (.un .or₂ x (.wk (1::x) B p))) :
    ε (.un .or₂ x (.wk (1::x) B p)) = ε (.un (.or₀ B) x p) := by
  have a1 : ∀ {κ : Type} (g : (FPT.un .or₂ x (.wk (1::x) B p)).Wire → κ),
      (prune p g ∅).concl (1::x) = none :=
    fun g => absent_any h.un.wk h.1.1.2 g
  have e : (FPT.wk (1::x) B p).concl (1::x) = some B := by simp [FPT.concl, addRoot]
  simp only [ε, excise, prune, pull_empty, Part.rebuild, a1, ↓reduceIte, e, Option.getD_some]
  rfl

lemma ε_o3c (h : FGood (.un (.or₀ B) x (.wk (0::x) A p))) :
    ε (.un (.or₀ B) x (.wk (0::x) A p)) = ε (.wk x (.disj A B) p) := by
  have a0 : ∀ {κ : Type} (g : (FPT.un (.or₀ B) x (.wk (0::x) A p)).Wire → κ),
      (prune p g ∅).concl (0::x) = none := fun g => absent_any h.un.wk h.1.1.2 g
  simp only [ε, excise, prune, pull_empty, Part.rebuild, a0, ↓reduceIte]
  rfl

lemma ε_o3d (h : FGood (.un (.or₁ A) x (.wk (1::x) B p))) :
    ε (.un (.or₁ A) x (.wk (1::x) B p)) = ε (.wk x (.disj A B) p) := by
  have a1 : ∀ {κ : Type} (g : (FPT.un (.or₁ A) x (.wk (1::x) B p)).Wire → κ),
      (prune p g ∅).concl (1::x) = none := fun g => absent_any h.un.wk h.1.1.2 g
  simp only [ε, excise, prune, pull_empty, Part.rebuild, a1, ↓reduceIte]
  rfl

lemma ε_o4 (h : FGood (.and x (.wk (0::x) A p) (.wk (1::x) B q))) :
    ε (.and x (.wk (0::x) A p) (.wk (1::x) B q)) = ε (.wk x (.conj A B) (.mix p q)) := by
  have a0 : ∀ {κ : Type} (g : (FPT.wk (0::x) A p).Wire → κ), (prune p g ∅).concl (0::x) = none :=
    fun g => absent_any h.and.1.wk h.and.1.1.2 g
  have pf : ∀ {κ : Type} (g : (FPT.wk (1::x) B q).Wire → κ) (D : Prop),
      prune q g (force ∅ (1::x) D) = prune q g ∅ :=
    fun g D => prune_force_absent (t := q) g h.and.2.not_occurs_wk D
  simp only [ε, excise, prune, Set.mem_empty_iff_false, force_empty_false, a0, ↓reduceIte, pf]
  rfl

/-- The right premise dies with the weakened left conjunct. -/
lemma ε_deadR {t : FPT} (h : FGood (.and x (.wk (0::x) A p) t))
    (k : ∀ {κ : Type} (g : t.Wire → κ), prune t g (force ∅ (1::x) True) = .zero) :
    ε (.and x (.wk (0::x) A p) t) = (prune p _root_.id ∅).proof := by
  have a0 : ∀ {κ : Type} (g : (FPT.wk (0::x) A p).Wire → κ), (prune p g ∅).concl (0::x) = none :=
    fun g => absent_any h.and.1.wk h.and.1.1.2 g
  simp only [ε, excise, prune, Set.mem_empty_iff_false, force_empty_false, a0, ↓reduceIte, k,
    Part.join_zero]
  exact prune_label p _ _ ∅

/-- The left premise dies with the weakened right conjunct. -/
lemma ε_deadL {t : FPT} (h : FGood (.and x t (.wk (1::x) B q)))
    (k : ∀ {κ : Type} (g : t.Wire → κ), prune t g (force ∅ (0::x) True) = .zero)
    (v : ∀ {κ : Type} (g : t.Wire → κ), (prune t g ∅).concl (0::x) ≠ none) :
    ε (.and x t (.wk (1::x) B q)) = (prune q _root_.id ∅).proof := by
  have a1 : ∀ {κ : Type} (g : (FPT.wk (1::x) B q).Wire → κ), (prune q g ∅).concl (1::x) = none :=
    fun g => absent_any h.and.2.wk h.and.2.1.2 g
  simp only [ε, excise, prune, Set.mem_empty_iff_false, force_empty_false, v, a1, ↓reduceIte,
    k, Part.zero_join]
  exact prune_label q _ _ ∅

/-! ## O2: excision commutes with dropping a copy -/

/-- The addresses that `dropCopy x c` moves injectively: the cone of `c::x`
and everything incomparable with `x`. -/
def dropSet (x : Addr) (c : ℕ) : Set Addr := {w | c :: x <:+ w ∨ (¬ x <:+ w ∧ ¬ w <:+ x)}

lemma not_suffix_cons {x y : Addr} (h1 : ¬ x <:+ y) (h2 : ¬ y <:+ x) (d : ℕ) :
    ¬ x <:+ d :: y := by
  intro e
  rcases List.suffix_cons_iff.mp e with e | e
  · exact h2 (by rw [e]; exact List.suffix_cons d y)
  · exact h1 e

theorem uni_drop (x : Addr) (c : ℕ) : Uni (dropCopy x c) (dropSet x c) where
  inj := by
    intro y hy z hz e
    rcases hy with hy | ⟨hy1, -⟩ <;> rcases hz with hz | ⟨hz1, -⟩
    · obtain ⟨l, rfl⟩ := hy
      obtain ⟨m, rfl⟩ := hz
      simp only [drop_append] at e
      rw [List.append_cancel_right e]
    · obtain ⟨l, rfl⟩ := hy
      rw [drop_append, drop_out hz1] at e
      exact absurd ⟨l, e⟩ hz1
    · obtain ⟨m, rfl⟩ := hz
      rw [drop_out hy1, drop_append] at e
      exact absurd ⟨m, e.symm⟩ hy1
    · rwa [drop_out hy1, drop_out hz1] at e
  cons := by
    intro y hy d
    rcases hy with hy | ⟨h1, h2⟩
    · obtain ⟨l, rfl⟩ := hy
      rw [← List.cons_append, drop_append, drop_append, List.cons_append]
    · rw [drop_out (not_suffix_cons h1 h2 d), drop_out h1]
  closed := by
    intro y hy d
    rcases hy with hy | ⟨h1, h2⟩
    · exact .inl (hy.trans (List.suffix_cons d y))
    · exact .inr ⟨not_suffix_cons h1 h2 d, fun e => h2 ((List.suffix_cons d y).trans e)⟩

lemma o2_occurs {d c : ℕ} (b : Copies d c) {A : Formula}
    (h : FGood (.un .ctr x (.wk (d::x) A p))) : ∀ w, p.Occurs w → w ∈ dropSet x c := by
  intro w hw
  have hp := h.un.wk
  obtain ⟨y, hy, yw⟩ := FPT.exists_root hp.1 hw
  by_cases e : y = c :: x
  · exact .inl (e ▸ yw)
  have hd : y ≠ d :: x := fun e' => hy (e' ▸ h.1.1.2)
  have px : p.concl x = none := by
    have := h.1.2.2
    simpa [FPT.concl, addRoot, (List.cons_ne_self d x).symm] using this
  have yx : y ≠ x := fun e' => hy (e' ▸ px)
  have hlx : (FPT.un .ctr x (.wk (d::x) A p)).concl x ≠ none := by
    simpa [FPT.concl, unOp] using h.1.2.1
  have hly : (FPT.un .ctr x (.wk (d::x) A p)).concl y ≠ none := by
    rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simpa [FPT.concl, unOp, addRoot, URule.digits, yx, e, hd] using hy
  refine .inr ⟨fun xw => ?_, fun wx => yx (h.2 y x hly hlx (yw.trans wx))⟩
  rcases List.suffix_or_suffix_of_suffix xw yw with k | k
  · exact yx (h.2 x y hlx hly k).symm
  · exact yx (h.2 y x hly hlx k)

lemma ε_o2 {d c : ℕ} (b : Copies d c) {A : Formula} (h : FGood (.un .ctr x (.wk (d::x) A p))) :
    ε (.un .ctr x (.wk (d::x) A p)) = ε (p.readdress (dropCopy x c)) := by
  have hp : FGood p := h.un.wk
  have hr : FGood (p.readdress (dropCopy x c)) := by
    obtain ⟨w, e, -⟩ := (Rule.o2 b).law h
    exact ⟨w, e ▸ h.2⟩
  have T := prune_readdress (uni_drop x c) p hp hr (o2_occurs b h) (f := _root_.id)
    (f' := _root_.id) Function.injective_id Function.injective_id (S := ∅) (S' := ∅) (by simp)
  unfold Tr at T
  have rW : Result (.wk (d::x) A p) (_root_.id : p.Wire → p.Wire) ∅ (prune p _root_.id ∅) :=
    prune_result h.un Function.injective_id ∅
  have rP : Result p _root_.id ∅ (prune p _root_.id ∅) := prune_result hp Function.injective_id ∅
  have hcx : (FPT.wk (d::x) A p).concl (c::x) ≠ none := URule.finput_ne_none h.1.2.1
    (by rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [URule.digits])
  have hdx : (prune p _root_.id ∅).concl (d::x) = none := rP.absent _ h.1.1.2
  have fix : (prune p _root_.id ∅).concl (c::x) = none →
      (prune p _root_.id ∅).proof.map (·.readdress (dropCopy x c)) =
        (prune p _root_.id ∅).proof := by
    intro k
    have pl := prune_plain p _root_.id ∅
    have ok := rP.ok
    have ab := rW.absent
    cases hP : prune p _root_.id ∅ with
    | zero => rfl
    | tree u j =>
      rw [hP] at pl ok ab k
      have uc : ∀ z, u.concl z ≠ none → (FPT.wk (d::x) A p).concl z ≠ none :=
        fun z hz hn => hz (ab z hn)
      simp only [Part.proof, Option.map_some, Option.some.injEq]
      conv_rhs => rw [← readdress_id' u]
      apply readdress_occ pl
      intro z hz
      have n : ¬ c :: x <:+ z := by
        intro m
        obtain ⟨y, hy, yz⟩ := FPT.exists_root ok.1 hz
        rcases List.suffix_or_suffix_of_suffix yz m with k' | k'
        · exact hy (by rw [h.un.2 y (c::x) (uc y hy) hcx k']; exact k)
        · exact hy (by rw [← h.un.2 (c::x) y hcx (uc y hy) k']; exact k)
      simp [dropCopy, n]
  show ((prune p _root_.id (pull ∅ .ctr x)).rebuild .ctr x (FPT.concl (.wk (d::x) A p))).proof =
    (prune (p.readdress (dropCopy x c)) _root_.id ∅).proof
  rw [pull_empty, T]
  rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Part.rebuild, hdx, ↓reduceIte]
    by_cases k : (prune p _root_.id ∅).concl (3::x) = none
    · simp only [k, ↓reduceIte]; exact (fix k).symm
    · simp only [k, ↓reduceIte]
      exact rise_drop rW h k (by simp [Inputs, URule.digits, hdx])
  · simp only [Part.rebuild, hdx, ↓reduceIte]
    by_cases k : (prune p _root_.id ∅).concl (2::x) = none
    · simp only [k, ↓reduceIte]; exact (fix k).symm
    · simp only [k, ↓reduceIte]
      exact rise_drop rW h k (by simp [Inputs, URule.digits, hdx])

/-! ## Proposition G_F -/

theorem Garbage.ε_eq {l r : FPT} (g : Garbage l r) (h : FGood l) : ε l = ε r := by
  cases g with
  | o2 b => exact ε_o2 b h
  | ww => rfl
  | wun b => exact ε_wun b
  | wmixL => rfl
  | wmixR => rfl
  | wandL _ => rfl
  | wandR _ => rfl
  | o3a => exact ε_o3a h
  | o3b => exact ε_o3b h
  | o3c => exact ε_o3c h
  | o3d => exact ε_o3d h
  | o4 => exact ε_o4 h
  | o5R b n => exact ε_deadR h (prune_axAt_dead n b)
  | o5L b n => exact ε_deadL h (prune_axAt_dead n b) (prune_axAt_live n b)
  | o5Rid b => exact ε_deadR h (prune_idAt_dead b)
  | o5Lid b => exact ε_deadL h (prune_idAt_dead b) (prune_idAt_live b)

/-- **Proposition G_F.** Every instance of O1, O2 on any formula, O3, O4 and O5
has the same garbage collection on both sides. -/
theorem propositionG {l r : FPT} (g : Garbage l r) (h : FGood l) : gc l = gc r :=
  gc_eq_of (g.law h).2.1.symm (g.ε_eq h)

end PWS.LKStar.Weak.Full
