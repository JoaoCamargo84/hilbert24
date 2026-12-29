import ProofsWithoutSyntax.LKStarFMark

/-! # The moves D and E (G5_FULL §2)

**E** expands a compound identity by one layer: a conjunction at one port and a
binary disjunction at the other, over identities on the immediate subformulas.
Literal subformulas use the atomic axiom with the positive occurrence first.

**D** distributes a contraction of `A ∨ B` over the binary introductions of its
two copies. The transport `dMap x` exchanges the cones at `d::c::x` and
`c::d::x` for `d ∈ {0,1}`, `c ∈ {2,3}`, fixing every other address. Both
moves leave the lax drawing unchanged up to a bijection of wires, so they are
sound in every marked context by Lemma G‡.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {ι κ : Type}

@[simp] lemma cons_cons_ne_self' (a b : ℕ) (x : Addr) : (a :: b :: x = x) = False :=
  eq_false (ne_of_length_ne (by simp; omega))

@[simp] lemma self_ne_cons_cons' (a b : ℕ) (x : Addr) : (x = a :: b :: x) = False :=
  eq_false (ne_of_length_ne (by simp; omega))

/-! ## E -/

lemma axOp_swap {α : Type} {p q : Addr} (h : p ≠ q) (u v : α) : axOp p q u v = axOp q p v u := by
  funext z
  unfold axOp
  by_cases a : z = p
  · subst a; simp [h]
  · simp [a]

lemma paint_orAnd {a b : Addr} (I : Indep a b) (u u' v v' : Ink ι) :
    unOp .or₂ a (URule.or₂.fink a (andOp b (inkAnd b (axOp (0::b) (0::a) u u')
        (axOp (1::b) (1::a) v v')) (axOp (0::b) (0::a) u u') (axOp (1::b) (1::a) v v')))
      (andOp b (inkAnd b (axOp (0::b) (0::a) u u') (axOp (1::b) (1::a) v v'))
        (axOp (0::b) (0::a) u u') (axOp (1::b) (1::a) v v')) =
      axOp b a (conj u.1 v.1, fork true u.2 v.2) (disj u'.1 v'.1, fork false u'.2 v'.2) := by
  have hab := I.ne
  have h0 : ∀ d, (d :: a : Addr) ≠ b := I.cons_ne
  have h1 : ∀ d, (a : Addr) ≠ d :: b := I.ne_cons
  have h2 : ∀ d e, (d :: a : Addr) ≠ e :: b := I.cons_ne_cons
  have h3 : ∀ d e, (e :: b : Addr) ≠ d :: a := fun d e k => h2 d e k.symm
  have h4 : ∀ d, (d :: b : Addr) ≠ a := fun d k => h1 d k.symm
  have h5 : ∀ d, (b : Addr) ≠ d :: a := fun d k => h0 d k.symm
  funext z
  by_cases za : z = a
  · subst za
    simp [unOp, URule.fink, andOp, axOp, h0, h2, hab]
  by_cases zb : z = b
  · subst zb
    simp [unOp, URule.digits, andOp, axOp, inkAnd, andV, combineInk, h5, Ne.symm hab]
  by_cases z0 : z = 0 :: a
  · subst z0; simp [unOp, URule.digits, axOp, za, zb]
  by_cases z1 : z = 1 :: a
  · subst z1; simp [unOp, URule.digits, axOp, za, zb]
  have : z ∉ URule.or₂.digits.map (· :: a) := by simp [URule.digits, z0, z1]
  rw [unOp_of_ne _ _ za this]
  by_cases y0 : z = 0 :: b
  · subst y0; simp [andOp, axOp, za, zb]
  by_cases y1 : z = 1 :: b
  · subst y1; simp [andOp, axOp, za, zb]
  simp [andOp, axOp, za, zb, z0, z1, y0, y1]


/-- The identity on any formula. Atomic identity keeps the positive occurrence first. -/
def idt (p q : Addr) : Formula → FPT
  | .lit a false => .ax p q a
  | .lit a true => .ax q p a
  | .conj A B => .ident p q (.conj A B)
  | .disj A B => .ident p q (.disj A B)

def idtWire (p q : Addr) : (A : Formula) → (idt p q A).Wire ≃ Leaf A
  | .lit _ false | .lit _ true | .conj .. | .disj .. => Equiv.refl _

lemma idt_paint {p q : Addr} (h : p ≠ q) (A : Formula) (f : Leaf A → ι) :
    paint (idt p q A) (f ∘ idtWire p q A) = axOp p q (A, idPos A f) (A.dual, idNeg A f) := by
  cases A with
  | lit a b =>
    cases b
    · rfl
    · exact axOp_swap h.symm _ _
  | conj A B => rfl
  | disj A B => rfl

lemma idt_wf {p q : Addr} (A : Formula) : (idt p q A).WF ↔ p ≠ q := by
  cases A with
  | lit a b =>
    cases b
    · exact Iff.rfl
    · exact ne_comm
  | conj A B | disj A B => simp [idt, FPT.WF, Compound]

lemma idt_concl {p q : Addr} (h : p ≠ q) (A : Formula) :
    (idt p q A).concl = axOp p q A A.dual := by
  funext z
  rw [← fst_paint (idt p q A) ((fun _ : Leaf A => ()) ∘ idtWire p q A) z, idt_paint h,
    map_axOp]

lemma idt_forced {p q : Addr} (A : Formula) (g : (idt p q A).Wire → ι) :
    forced (idt p q A) g = ∅ := by
  cases A with
  | lit a b => cases b <;> rfl
  | conj A B | disj A B => rfl

lemma FGood.ident_indep {p q : Addr} {A : Formula} (h : FGood (.ident p q A)) : Indep p q := by
  have a : (FPT.ident p q A).concl p ≠ none := by simp [FPT.concl, axOp]
  have b : (FPT.ident p q A).concl q ≠ none := by
    by_cases e : q = p <;> simp [FPT.concl, axOp, e]
  have n : p ≠ q := h.1.2
  exact ⟨fun e => n (h.2 _ _ a b e), fun e => n (h.2 _ _ b a e).symm⟩

/-- Conclusion and well-formedness of one layer of E, conjunction at `b`, disjunction
at `a`, with the identity on the first disjunct at `0::?` and the second at `1::?`. -/
lemma or_and_wf {a b : Addr} (I : Indep a b) {L R : FPT} {X X' Y Y' : Formula}
    (wL : L.WF) (wR : R.WF) (cL : L.concl = axOp (0::b) (0::a) X X')
    (cR : R.concl = axOp (1::b) (1::a) Y Y') : (FPT.un .or₂ a (.and b L R)).WF := by
  have h0 : ∀ d, (d :: a : Addr) ≠ b := I.cons_ne
  have h1 : ∀ d, (a : Addr) ≠ d :: b := I.ne_cons
  have h2 : ∀ d e, (d :: a : Addr) ≠ e :: b := I.cons_ne_cons
  have h3 : ∀ d e, (e :: b : Addr) ≠ d :: a := fun d e k => h2 d e k.symm
  have h4 : ∀ d, (d :: b : Addr) ≠ a := fun d k => h1 d k.symm
  have h5 : ∀ d, (b : Addr) ≠ d :: a := fun d k => h0 d k.symm
  have hab := I.ne
  refine ⟨⟨wL, wR, by simp [cL, axOp], by simp [cR, axOp], by simp [cL, axOp, h5],
    by simp [cR, axOp, h5], fun z => ?_⟩, ?_, ?_⟩
  · simp only [cL, cR, axOp]
    by_cases e1 : z = 0::b
    · subst e1; simp [h3]
    by_cases e2 : z = 0::a
    · subst e2; simp [h2]
    simp [e1, e2]
  · simp [FPT.concl, URule.fseq, andOp, cL, cR, axOp, h0, h2]
  · simp [FPT.concl, andOp, cL, cR, axOp, hab, h1]

theorem plaw_eConj {p q : Addr} {A B : Formula} :
    PLaw (.ident p q (.conj A B))
      (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) := by
  intro h
  have I := h.ident_indep
  have n0 : (0::p : Addr) ≠ 0::q := fun e => I.ne (List.cons.inj e).2
  have n1 : (1::p : Addr) ≠ 1::q := fun e => I.ne (List.cons.inj e).2
  refine plaw_paint h (or_and_wf I.symm ((idt_wf A).mpr n0) ((idt_wf B).mpr n1)
    (idt_concl n0 A) (idt_concl n1 B))
    ⟨Equiv.sumCongr (idtWire _ _ A).symm (idtWire _ _ B).symm, fun ι f => ?_, fun ι f => ?_⟩
  · change (idt (0::p) (0::q) A).Wire ⊕ (idt (1::p) (1::q) B).Wire → ι at f
    have hL : paint (idt (0::p) (0::q) A) (f ∘ Sum.inl) =
        axOp (0::p) (0::q) (A, idPos A (f ∘ Sum.inl ∘ (idtWire _ _ A).symm))
          (A.dual, idNeg A (f ∘ Sum.inl ∘ (idtWire _ _ A).symm)) := by
      rw [← idt_paint n0]; congr 1; funext w
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hR : paint (idt (1::p) (1::q) B) (f ∘ Sum.inr) =
        axOp (1::p) (1::q) (B, idPos B (f ∘ Sum.inr ∘ (idtWire _ _ B).symm))
          (B.dual, idNeg B (f ∘ Sum.inr ∘ (idtWire _ _ B).symm)) := by
      rw [← idt_paint n1]; congr 1; funext w
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    simp only [paint]
    erw [hL, hR]
    refine (paint_orAnd I.symm _ _ _ _).trans ?_
    rfl
  · change forced (idt (0::p) (0::q) A) (f ∘ Sum.inl) ∪ forced (idt (1::p) (1::q) B)
      (f ∘ Sum.inr) = ∅
    rw [idt_forced, idt_forced, Set.empty_union]

theorem law_eConj {p q : Addr} {A B : Formula} :
    Law (.ident p q (.conj A B))
      (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) :=
  (plaw_eConj).law

theorem plaw_eDisj {p q : Addr} {A B : Formula} :
    PLaw (.ident p q (.disj A B))
      (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) := by
  intro h
  have I := h.ident_indep
  have n0 : (0::p : Addr) ≠ 0::q := fun e => I.ne (List.cons.inj e).2
  have n1 : (1::p : Addr) ≠ 1::q := fun e => I.ne (List.cons.inj e).2
  refine plaw_paint h (or_and_wf I ((idt_wf A).mpr n0) ((idt_wf B).mpr n1)
    ((idt_concl n0 A).trans (axOp_swap n0 _ _)) ((idt_concl n1 B).trans (axOp_swap n1 _ _)))
    ⟨Equiv.sumCongr (idtWire _ _ A).symm (idtWire _ _ B).symm, fun ι f => ?_, fun ι f => ?_⟩
  · change (idt (0::p) (0::q) A).Wire ⊕ (idt (1::p) (1::q) B).Wire → ι at f
    have hL : paint (idt (0::p) (0::q) A) (f ∘ Sum.inl) =
        axOp (0::q) (0::p) (A.dual, idNeg A (f ∘ Sum.inl ∘ (idtWire _ _ A).symm))
          (A, idPos A (f ∘ Sum.inl ∘ (idtWire _ _ A).symm)) := by
      rw [← axOp_swap n0, ← idt_paint n0]; congr 1; funext w
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hR : paint (idt (1::p) (1::q) B) (f ∘ Sum.inr) =
        axOp (1::q) (1::p) (B.dual, idNeg B (f ∘ Sum.inr ∘ (idtWire _ _ B).symm))
          (B, idPos B (f ∘ Sum.inr ∘ (idtWire _ _ B).symm)) := by
      rw [← axOp_swap n1, ← idt_paint n1]; congr 1; funext w
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    simp only [paint]
    erw [hL, hR]
    refine (paint_orAnd I _ _ _ _).trans ?_
    rw [axOp_swap (Ne.symm I.ne)]
    rfl
  · change forced (idt (0::p) (0::q) A) (f ∘ Sum.inl) ∪ forced (idt (1::p) (1::q) B)
      (f ∘ Sum.inr) = ∅
    rw [idt_forced, idt_forced, Set.empty_union]

theorem law_eDisj {p q : Addr} {A B : Formula} :
    Law (.ident p q (.disj A B))
      (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) :=
  (plaw_eDisj).law

/-! ## D -/

/-- Both copies of a disjunction directly below the base are permuted digit by digit. -/
def dSwappable (a b : ℕ) : Bool :=
  ((a == 2 || a == 3) && (b == 0 || b == 1)) || ((a == 0 || a == 1) && (b == 2 || b == 3))

lemma dSwappable_comm (a b : ℕ) : dSwappable a b = dSwappable b a := by
  unfold dSwappable; cases a == 2 <;> cases a == 3 <;> cases a == 0 <;> cases a == 1 <;>
    cases b == 2 <;> cases b == 3 <;> cases b == 0 <;> cases b == 1 <;> rfl

/-- Exchange the first two digits of a stem read from the base, when one is a
disjunct digit and the other a copy digit. -/
def swapHead : List ℕ → List ℕ
  | a :: b :: l => if dSwappable a b then b :: a :: l else a :: b :: l
  | l => l

lemma swapHead_swapHead (l : List ℕ) : swapHead (swapHead l) = l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: l =>
    by_cases h : dSwappable a b
    · simp [swapHead, h, dSwappable_comm b a]
    · simp [swapHead, h]

def swapE : List ℕ ≃ List ℕ := ⟨swapHead, swapHead, swapHead_swapHead, swapHead_swapHead⟩

/-- The transport of D: `u ++ d::c::x ↦ u ++ c::d::x` for `d ∈ {0,1}` and `c ∈ {2,3}`,
and conversely. Every other address is fixed. -/
def dMap (x : Addr) : Addr ≃ Addr := stemEquiv x swapE

lemma dMap_symm (x w : Addr) : (dMap x).symm w = dMap x w := rfl

lemma dMap_dMap (x w : Addr) : dMap x (dMap x w) = w := (dMap x).symm_apply_apply w

lemma dMap_swap (x : Addr) (l : List ℕ) (a b : ℕ) (h : dSwappable a b = true) :
    dMap x (l ++ a :: b :: x) = l ++ b :: a :: x := by
  rw [show l ++ a :: b :: x = (l ++ [a, b]) ++ x by simp]
  change stemMap x swapHead _ = _
  rw [stemMap_append]
  simp [swapHead, dSwappable_comm b a, h]

lemma dMap_short (x : Addr) (l : List ℕ) (h : l.length < 2) : dMap x (l ++ x) = l ++ x := by
  change stemMap x swapHead (l ++ x) = _
  rw [stemMap_append]
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

lemma dMap_out {x z : Addr} (h : ¬ x <:+ z) : dMap x z = z := stemMap_of_not _ h

lemma dMap_cone {x z : Addr} (h : x <:+ z) : x <:+ dMap x z := stemMap_cone _ h

lemma swapHead_append (l : List ℕ) (d : ℕ) (h : 2 ≤ l.length) :
    swapHead (l ++ [d]) = swapHead l ++ [d] := by
  match l, h with
  | a :: b :: l, _ => by_cases k : dSwappable a b <;> simp [swapHead, k]

lemma dMap_cons {x y : Addr} (d : ℕ) (h : ∀ w, y = w ++ x → 2 ≤ w.length) (hx : x ≠ d :: y) :
    dMap x (d :: y) = d :: dMap x y :=
  stemMap_cons x swapHead y d (fun w e => swapHead_append _ d (by simpa using h w e)) hx

lemma unOp_eq_none {α : Type} {r : URule} {y w : Addr} {v : Option α} {N : Addr → Option α}
    (h1 : w ≠ y) (h2 : w ∉ r.digits.map (· :: y) → N w = none) : unOp r y v N w = none := by
  unfold unOp
  rw [ite_eq_right_iff.mpr (fun e => absurd e h1)]
  split_ifs with h
  · rfl
  · exact h2 h

lemma unOp_out {α : Type} {r : URule} {y w : Addr} {v : Option α} {N : Addr → Option α}
    (h : ¬ y <:+ w) : unOp r y v N w = N w := by
  refine unOp_of_ne _ _ (fun e => h (e ▸ List.suffix_refl _)) ?_
  intro i
  obtain ⟨d, -, rfl⟩ := mem_inputs.mp i
  exact h (List.suffix_cons _ _)

lemma merge_fork_or (g h k l : Graph ι) :
    merge (fork false g h) (fork false k l) = fork false (merge g k) (merge h l) := by
  simp only [merge, fork, Graph.mk.injEq, Multiset.map_add, Bool.false_eq_true, ite_false,
    add_zero]
  constructor <;> ac_rfl

/-- The trace computation of D. -/
lemma d_ink {x : Addr} {N : Addr → Option (Ink ι)} {A B : Formula} {g₀ g₁ k₀ k₁ : Graph ι}
    (h02 : N (0::2::x) = some (A, g₀)) (h12 : N (1::2::x) = some (B, g₁))
    (h03 : N (0::3::x) = some (A, k₀)) (h13 : N (1::3::x) = some (B, k₁))
    (hN : ∀ v, x <:+ v → v ≠ 0::2::x → v ≠ 1::2::x → v ≠ 0::3::x → v ≠ 1::3::x → N v = none) :
    unOp .or₂ x (URule.or₂.fink x
        (unOp .ctr (0::x) (URule.ctr.fink (0::x)
          (unOp .ctr (1::x) (URule.ctr.fink (1::x) (fun w => N (dMap x w)))
            (fun w => N (dMap x w))))
          (unOp .ctr (1::x) (URule.ctr.fink (1::x) (fun w => N (dMap x w)))
            (fun w => N (dMap x w)))))
      (unOp .ctr (0::x) (URule.ctr.fink (0::x)
          (unOp .ctr (1::x) (URule.ctr.fink (1::x) (fun w => N (dMap x w)))
            (fun w => N (dMap x w))))
          (unOp .ctr (1::x) (URule.ctr.fink (1::x) (fun w => N (dMap x w)))
            (fun w => N (dMap x w)))) =
    unOp .ctr x (URule.ctr.fink x
        (unOp .or₂ (2::x) (URule.or₂.fink (2::x)
          (unOp .or₂ (3::x) (URule.or₂.fink (3::x) N) N))
          (unOp .or₂ (3::x) (URule.or₂.fink (3::x) N) N)))
      (unOp .or₂ (2::x) (URule.or₂.fink (2::x)
          (unOp .or₂ (3::x) (URule.or₂.fink (3::x) N) N))
          (unOp .or₂ (3::x) (URule.or₂.fink (3::x) N) N)) := by
  have s20 : dMap x (2::0::x) = 0::2::x := dMap_swap x [] 2 0 rfl
  have s30 : dMap x (3::0::x) = 0::3::x := dMap_swap x [] 3 0 rfl
  have s21 : dMap x (2::1::x) = 1::2::x := dMap_swap x [] 2 1 rfl
  have s31 : dMap x (3::1::x) = 1::3::x := dMap_swap x [] 3 1 rfl
  funext w
  by_cases wx : w = x
  · subst wx
    simp [unOp, URule.fink, fsumInk, URule.digits, h02, h12, h03, h13, s20, s30, s21, s31,
      merge_fork_or]
  by_cases cone : x <:+ w
  · have ni {r : URule} {y : Addr} (i : w ∉ r.digits.map (· :: y)) (d : ℕ) (m : d ∈ r.digits)
        (e : w = d :: y) : False := i (mem_inputs.mpr ⟨d, m, e⟩)
    have back {v : Addr} (e : dMap x w = v) : w = dMap x v := by rw [← e, dMap_dMap]
    rw [unOp_eq_none wx (fun i1 => unOp_eq_none (ni i1 2 (by simp [URule.digits]))
      (fun i2 => unOp_eq_none (ni i1 3 (by simp [URule.digits])) (fun i3 => hN w cone
        (ni i2 0 (by simp [URule.digits])) (ni i2 1 (by simp [URule.digits]))
        (ni i3 0 (by simp [URule.digits])) (ni i3 1 (by simp [URule.digits])))))]
    refine unOp_eq_none wx (fun j1 => unOp_eq_none (ni j1 0 (by simp [URule.digits]))
      (fun j2 => unOp_eq_none (ni j1 1 (by simp [URule.digits])) (fun j3 => ?_)))
    refine hN _ (dMap_cone cone) (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun e => ?_)
    · exact ni j2 2 (by simp [URule.digits]) ((back e).trans (dMap_swap x [] 0 2 rfl))
    · exact ni j3 2 (by simp [URule.digits]) ((back e).trans (dMap_swap x [] 1 2 rfl))
    · exact ni j2 3 (by simp [URule.digits]) ((back e).trans (dMap_swap x [] 0 3 rfl))
    · exact ni j3 3 (by simp [URule.digits]) ((back e).trans (dMap_swap x [] 1 3 rfl))
  have o {d : ℕ} : ¬ d :: x <:+ w := fun e => cone (suffix_of_cons_suffix e)
  rw [unOp_out cone, unOp_out cone, unOp_out o, unOp_out o, unOp_out o, unOp_out o,
    dMap_out cone]


lemma or2_fseq_some {y : Addr} {Γ : ASeq} {F : Formula} (h : URule.or₂.fseq y Γ = some F) :
    ∃ A B, Γ (0::y) = some A ∧ Γ (1::y) = some B ∧ F = disj A B := by
  simp only [URule.fseq] at h
  split at h
  · rename_i A B a b
    exact ⟨A, B, a, b, (Option.some.inj h).symm⟩
  · cases h

lemma dMap_self (x : Addr) : dMap x x = x := dMap_short x [] (by simp)

lemma dMap_one (x : Addr) (d : ℕ) : dMap x (d :: x) = d :: x := dMap_short x [d] (by simp)

/-- Facts about the premise of a good D redex. -/
structure DRedex (x : Addr) (ρ : FPT) (A B : Formula) : Prop where
  good : FGood ρ
  c02 : ρ.concl (0::2::x) = some A
  c12 : ρ.concl (1::2::x) = some B
  c03 : ρ.concl (0::3::x) = some A
  c13 : ρ.concl (1::3::x) = some B
  cone : ∀ v, x <:+ v → v ≠ 0::2::x → v ≠ 1::2::x → v ≠ 0::3::x → v ≠ 1::3::x → ρ.concl v = none
  above : ∀ v, ρ.concl v ≠ none → ¬ v <:+ x

lemma FGood.dRedex {x : Addr} {ρ : FPT}
    (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))) :
    ∃ A B, DRedex x ρ A B := by
  have g2 := h.un
  have g3 := g2.un
  have gρ := g3.un
  obtain ⟨⟨⟨⟨wρ, s3, n3⟩, s2, n2⟩, sx, nx⟩, inc⟩ := id h
  obtain ⟨F, e2, e3⟩ := fctr_seq_ne_none sx
  simp only [FPT.concl, unOp_self] at e2
  obtain ⟨A, B, a0, a1, rfl⟩ := or2_fseq_some e2
  have k3 : (FPT.un .or₂ (3::x) ρ).concl (3::x) = some (disj A B) := by
    rw [← e3]; simp [FPT.concl, unOp, URule.digits]
  simp only [FPT.concl, unOp_self] at k3
  obtain ⟨A', B', b0, b1, e⟩ := or2_fseq_some k3
  obtain ⟨rfl, rfl⟩ := Formula.disj.inj e
  have m (v : Addr) (h1 : v ≠ 3::x) (h2 : v ≠ 0::3::x) (h3 : v ≠ 1::3::x) :
      (FPT.un .or₂ (3::x) ρ).concl v = ρ.concl v :=
    unOp_of_ne _ _ h1 (by simp [URule.digits, h2, h3])
  have m2 (v : Addr) (h1 : v ≠ 2::x) (h2 : v ≠ 0::2::x) (h3 : v ≠ 1::2::x) :
      (FPT.un .or₂ (2::x) (.un .or₂ (3::x) ρ)).concl v = (FPT.un .or₂ (3::x) ρ).concl v :=
    unOp_of_ne _ _ h1 (by simp [URule.digits, h2, h3])
  have rx : ρ.concl x = none := by
    rw [← m x (by simp) (by simp) (by simp), ← m2 x (by simp) (by simp) (by simp)]; exact nx
  have r2 : ρ.concl (2::x) = none := by
    rw [← m (2::x) (by simp) (by simp) (by simp)]; exact n2
  refine ⟨A, B, ⟨gρ, ?_, ?_, b0, b1, ?_, ?_⟩⟩
  · rw [← m _ (by simp) (by simp) (by simp)]; exact a0
  · rw [← m _ (by simp) (by simp) (by simp)]; exact a1
  · intro v c v1 v2 v3 v4
    by_cases ex : v = x
    · subst ex; exact rx
    by_cases e2' : v = 2::x
    · subst e2'; exact r2
    by_cases e3' : v = 3::x
    · subst e3'; exact n3
    rw [← m v e3' v3 v4, ← m2 v e2' v1 v2]
    exact h.cone_none c ex (by simp [URule.digits, e2', e3'])
  · intro v hv s
    by_cases ex : v = x
    · subst ex; exact hv rx
    have l : v.length < x.length := by
      have := s.length_le
      rcases Nat.lt_or_ge v.length x.length with a | a
      · exact a
      exact absurd (s.eq_of_length (by omega)) ex
    have t : (FPT.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ))).concl v ≠ none := by
      have n (d : ℕ) (u : Addr) : v ≠ d :: u ++ x := ne_of_length_ne (by simp; omega)
      have i : v ∉ URule.ctr.digits.map (· :: x) := fun i => by
        obtain ⟨d, -, e⟩ := mem_inputs.mp i
        exact n d [] e
      rw [FPT.concl, unOp_of_ne _ _ ex i,
        m2 v (n 2 []) (n 0 [2]) (n 1 [2]), m v (n 3 []) (n 0 [3]) (n 1 [3])]
      exact hv
    exact ex (inc v x t h.un_seq s)

lemma DRedex.principal {x : Addr} {ρ : FPT} {A B : Formula} (D : DRedex x ρ A B)
    (y : Addr) (hy : ρ.Principals y) (d : ℕ) : dMap x (d :: y) = d :: dMap x y := by
  obtain ⟨r, hr, ry⟩ := FPT.exists_root D.good.1 (FPT.occurs_of_principals hy)
  refine dMap_cons d (fun w e => ?_) (fun e => D.above r hr (ry.trans (e ▸ List.suffix_cons d y)))
  subst e
  rcases List.suffix_or_suffix_of_suffix ry (List.suffix_append w x) with s | s
  · exact absurd s (D.above r hr)
  obtain ⟨u, rfl⟩ := s
  have four : u = [0, 2] ∨ u = [1, 2] ∨ u = [0, 3] ∨ u = [1, 3] := by
    by_contra k
    simp only [not_or] at k
    exact hr (D.cone _ (List.suffix_append u x)
      (fun e => k.1 (List.append_cancel_right (as := u) (bs := x) (cs := [0,2]) e))
      (fun e => k.2.1 (List.append_cancel_right (as := u) (bs := x) (cs := [1,2]) e))
      (fun e => k.2.2.1 (List.append_cancel_right (as := u) (bs := x) (cs := [0,3]) e))
      (fun e => k.2.2.2 (List.append_cancel_right (as := u) (bs := x) (cs := [1,3]) e)))
  obtain ⟨v, e⟩ := ry
  have : w = v ++ u := List.append_cancel_right (by simpa using e.symm)
  subst this
  rcases four with rfl | rfl | rfl | rfl <;> simp

/-- **Proposition S_F for D.** The binary instance of D preserves the lax drawing. -/
theorem plaw_d {x : Addr} {ρ : FPT} :
    PLaw (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))
      (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x))))) := by
  intro h
  obtain ⟨A, B, D⟩ := h.dRedex
  have hσ := D.principal
  have rc (w : Addr) : (ρ.readdress (dMap x)).concl w = ρ.concl (dMap x w) :=
    concl_readdress (dMap x) ρ hσ w
  have s20 : dMap x (2::0::x) = 0::2::x := dMap_swap x [] 2 0 rfl
  have s30 : dMap x (3::0::x) = 0::3::x := dMap_swap x [] 3 0 rfl
  have s21 : dMap x (2::1::x) = 1::2::x := dMap_swap x [] 2 1 rfl
  have s31 : dMap x (3::1::x) = 1::3::x := dMap_swap x [] 3 1 rfl
  have n0 : ρ.concl (0::x) = none := D.cone _ (List.suffix_cons _ _) (by simp) (by simp)
    (by simp) (by simp)
  have n1 : ρ.concl (1::x) = none := D.cone _ (List.suffix_cons _ _) (by simp) (by simp)
    (by simp) (by simp)
  have nx : ρ.concl x = none := D.cone _ (List.suffix_refl _) (by simp) (by simp)
    (by simp) (by simp)
  -- well-formedness of the right side
  have w1 : (FPT.un .ctr (1::x) (ρ.readdress (dMap x))).WF := by
    refine ⟨(wf_readdress _ ρ hσ).mpr D.good.1, ?_, ?_⟩
    · rw [fctr_seq_eq (A := B) (by rw [rc, s21, D.c12]) (by rw [rc, s31, D.c13])]; simp
    · rw [rc, dMap_one, n1]
  have c1 (v : Addr) (a : v ≠ 1::x) (b : v ≠ 2::1::x) (c : v ≠ 3::1::x) :
      (FPT.un .ctr (1::x) (ρ.readdress (dMap x))).concl v = ρ.concl (dMap x v) := by
    rw [← rc]; exact unOp_of_ne _ _ a (by simp [URule.digits, b, c])
  have w0 : (FPT.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))).WF := by
    refine ⟨w1, ?_, ?_⟩
    · rw [fctr_seq_eq (A := A) (by rw [c1 _ (by simp) (by simp) (by simp), s20, D.c02])
        (by rw [c1 _ (by simp) (by simp) (by simp), s30, D.c03])]; simp
    · rw [c1 _ (by simp) (by simp) (by simp), dMap_one, n0]
  have wr : (FPT.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x))))).WF := by
    refine ⟨w0, ?_, ?_⟩
    · have a : (FPT.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))).concl (0::x) =
          some A := by
        rw [FPT.concl, unOp_self]
        exact fctr_seq_eq (by rw [c1 _ (by simp) (by simp) (by simp), s20, D.c02])
          (by rw [c1 _ (by simp) (by simp) (by simp), s30, D.c03])
      have b : (FPT.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))).concl (1::x) =
          some B := by
        rw [FPT.concl, unOp_of_ne _ _ (by simp) (by simp [URule.digits]), FPT.concl, unOp_self]
        exact fctr_seq_eq (by rw [rc, s21, D.c12]) (by rw [rc, s31, D.c13])
      simp [URule.fseq, a, b]
    · rw [FPT.concl, unOp_of_ne _ _ (by simp) (by simp [URule.digits]),
        c1 _ (by simp) (by simp) (by simp), dMap_self, nx]
  refine plaw_paint h wr ⟨(FPT.readdressWire (dMap x) ρ).symm, fun ι f => ?_, fun ι f => ?_⟩
  · change unOp .or₂ x (URule.or₂.fink x _) _ = _
    simp only [paint]
    rw [paint_readdress (dMap x) ρ hσ f]
    have q (v : Addr) (F : Formula) (e : ρ.concl v = some F) :
        ∃ g, paint ρ (f ∘ (FPT.readdressWire (dMap x) ρ).symm) v = some (F, g) := by
      have k := fst_paint ρ (f ∘ (FPT.readdressWire (dMap x) ρ).symm) v
      rw [e] at k
      obtain ⟨⟨F', g⟩, a, b⟩ := Option.map_eq_some_iff.mp k
      cases b
      exact ⟨g, a⟩
    obtain ⟨g₀, a0⟩ := q _ _ D.c02
    obtain ⟨g₁, a1⟩ := q _ _ D.c12
    obtain ⟨k₀, b0⟩ := q _ _ D.c03
    obtain ⟨k₁, b1⟩ := q _ _ D.c13
    exact d_ink a0 a1 b0 b1 (fun v c v1 v2 v3 v4 => paint_eq_none.mpr (D.cone v c v1 v2 v3 v4))
  · exact forced_readdress (dMap x) ρ D.good.1 hσ f


theorem law_d {x : Addr} {ρ : FPT} :
    Law (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))
      (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x))))) :=
  (plaw_d).law