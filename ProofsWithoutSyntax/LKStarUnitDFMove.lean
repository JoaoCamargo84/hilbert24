import ProofsWithoutSyntax.LKStarUnitDFOrd

/-! # The moves D and E (G5_FULL §2)

**E** expands a compound identity by one layer: a conjunction at one port and a
binary disjunction at the other, over identities on the immediate subformulas.
Literal subformulas use the atomic axiom with the positive occurrence first.
At a constant, E produces a truth axiom and weakens bottom.

**D** distributes a contraction of `A ∨ B` over the binary introductions of its
two copies. The transport `dMap x` exchanges the cones at `d::c::x` and
`c::d::x` for `d ∈ {0,1}`, `c ∈ {2,3}`, fixing every other address. Both
moves leave the lax drawing unchanged up to a bijection of wires, so they are
sound in every marked context by Lemma G‡.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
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
  | .top => .ident p q .top
  | .bot => .ident p q .bot
  | .lit a false => .ax p q a
  | .lit a true => .ax q p a
  | .conj A B => .ident p q (.conj A B)
  | .disj A B => .ident p q (.disj A B)

def idtWire (p q : Addr) : (A : Formula) → (idt p q A).Wire ≃ Leaf A
  | .top | .bot | .lit _ false | .lit _ true | .conj .. | .disj .. => Equiv.refl _

lemma idt_paint {p q : Addr} (h : p ≠ q) (A : Formula) (f : Leaf A → ι) :
    paint (idt p q A) (f ∘ idtWire p q A) = axOp p q (A, idPos A f) (A.dual, idNeg A f) := by
  cases A with
  | lit a b =>
    cases b
    · rfl
    · exact axOp_swap h.symm _ _
  | top | bot => rfl
  | conj A B => rfl
  | disj A B => rfl

lemma idt_wf {p q : Addr} (A : Formula) : (idt p q A).WF ↔ p ≠ q := by
  cases A with
  | lit a b =>
    cases b
    · exact Iff.rfl
    · exact ne_comm
  | top | bot | conj | disj => simp [idt, FPT.WF, Compound]

lemma idt_concl {p q : Addr} (h : p ≠ q) (A : Formula) :
    (idt p q A).concl = axOp p q A A.dual := by
  funext z
  rw [← fst_paint (idt p q A) ((fun _ : Leaf A => ()) ∘ idtWire p q A) z, idt_paint h,
    map_axOp]

lemma idt_forced {p q : Addr} (A : Formula) (g : (idt p q A).Wire → ι) :
    forced (idt p q A) g = ∅ := by
  cases A with
  | lit a b => cases b <;> rfl
  | top | bot | conj | disj => rfl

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

theorem plaw_eTop {p q : Addr} :
    PLaw (.ident p q .top) (.wk q .bot (.one p)) := by
  intro h
  have n : p ≠ q := h.1.2
  refine plaw_paint h (by simp [FPT.WF,FPT.concl,oneOp,n.symm])
    ⟨Equiv.refl Unit,?_,fun _ _ => rfl⟩
  intro ι f
  funext z
  by_cases a : z = p
  · subst z; simp only [paint,addRoot,oneOp,axOp,ite_eq_right n,ite_true]; rfl
  simp only [paint,addRoot,oneOp,axOp,ite_eq_right a]
  split <;> rfl

theorem plaw_eBot {p q : Addr} :
    PLaw (.ident p q .bot) (.wk p .bot (.one q)) := by
  intro h
  have n : p ≠ q := h.1.2
  refine plaw_paint h (by simp [FPT.WF,FPT.concl,oneOp,n])
    ⟨Equiv.refl Unit,?_,fun _ _ => rfl⟩
  intro ι f
  funext z
  simp only [paint,addRoot,oneOp,axOp]
  split_ifs <;> rfl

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

end PWS.LKStar.Units.Structural.Weak.Full
end

/-! # Marked moves for full LK with units

The marked fragment uses O1–O4, M1–M5 and truth absorption.
M4 kills a literal pair. At other identities first use E, including
the two constant expansions. D distributes binary disjunction contraction.
The 24 rotation families and all contextual instances are sound
by `Step.law`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → Option ℕ}

inductive Rule : FPT → FPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : FPT} {d c : ℕ} (b : Copies d c) :
      Rule (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x : Addr} {y : Addr} {A : Formula} {B : Formula} {p : FPT} :
      Rule (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x : Addr} {y : Addr} {A : Formula} {r : URule} {p : FPT} (b : y ∉ Inputs r x) :
      Rule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      Rule (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      Rule (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x : Addr} {y : Addr} {A : Formula} {p : FPT} {q : FPT} (b : y ≠ 0::x) :
      Rule (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x : Addr} {y : Addr} {B : Formula} {p : FPT} {q : FPT} (b : y ≠ 1::x) :
      Rule (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o4 {x : Addr} {A : Formula} {B : Formula} {p : FPT} {q : FPT} :
      Rule (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o3a {x : Addr} {A : Formula} {p : FPT} :
      Rule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : FPT} :
      Rule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A : Formula} {B : Formula} {p : FPT} :
      Rule (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A : Formula} {B : Formula} {p : FPT} :
      Rule (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : FPT} :
      Rule (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x : Addr} {y : Addr} {r : URule} {p : FPT} (n : y ≠ x) :
      Rule (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x : Addr} {y : Addr} {A : Formula} {p : FPT} (n : y ≠ x) :
      Rule (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p : FPT} {q : FPT} :
      Rule (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2mixL {y : Addr} {p : FPT} {q : FPT} (a : p.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix (.mark y p) q)
  | m2mixR {y : Addr} {p : FPT} {q : FPT} (a : q.concl y ≠ none) :
      Rule (.mark y (.mix p q)) (.mix p (.mark y q))
  | m2andL {x : Addr} {y : Addr} {p : FPT} {q : FPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      Rule (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x : Addr} {y : Addr} {p : FPT} {q : FPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      Rule (.mark y (.and x p q)) (.and x p (.mark y q))
  | m2comm {x : Addr} {y : Addr} {p : FPT} :
      Rule (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x : Addr} {p : FPT} :
      Rule (.mark x (.mark x p)) (.mark x p)
  | m3 {x : Addr} {A : Formula} {p : FPT} :
      Rule (.mark x (.wk x A p)) (.wk x A p)
  | m5L {p : FPT} :
      Rule (.mix .star p) p
  | m5R {p : FPT} :
      Rule (.mix p .star) p
  | m1R {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      Rule (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p : FPT} {q : FPT} :
      Rule (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | m4 {x : Addr} {y : Addr} {z : Addr} {n : ℕ} (b : z = x ∨ z = y) :
      Rule (.mark z (.ax x y n)) (axPad x y n)
  | mTruth {x : Addr} : Rule (.mark x (.one x)) (.wk x top .star)
  | eTop {p q : Addr} : Rule (.ident p q .top) (.wk q .bot (.one p))
  | eBot {p q : Addr} : Rule (.ident p q .bot) (.wk p .bot (.one q))
  | eConj {p q : Addr} {A B : Formula} :
      Rule (.ident p q (.conj A B))
        (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | eDisj {p q : Addr} {A B : Formula} :
      Rule (.ident p q (.disj A B))
        (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))
  | d {x : Addr} {ρ : FPT} :
      Rule (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))
        (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))))

theorem Rule.law (a : Rule p q) : Law p q := by
  cases a with
  | o2 b => exact law_o2 b
  | ww => exact law_ww
  | wun b => exact law_wun b
  | wmixL => exact law_wmixL
  | wmixR => exact law_wmixR
  | wandL b => exact law_wandL b
  | wandR b => exact law_wandR b
  | o4 => exact law_o4
  | o3a => exact law_o3a
  | o3b => exact law_o3b
  | o3c => exact law_o3c
  | o3d => exact law_o3d
  | m2un => exact law_m2un
  | m2side n => exact law_m2side n
  | m2wk n => exact law_m2wk n
  | m2and => exact law_m2and
  | m2mixL a => exact law_m2mixL a
  | m2mixR a => exact law_m2mixR a
  | m2andL a n => exact law_m2andL a n
  | m2andR a n => exact law_m2andR a n
  | m2comm => exact law_m2comm
  | m2idem => exact law_m2idem
  | m3 => exact law_m3
  | m5L => exact law_m5L
  | m5R => exact law_m5R
  | m1R => exact law_m1R
  | m1L => exact law_m1L
  | m4 b => exact law_m4 b
  | mTruth => exact law_truth
  | eTop => exact plaw_eTop.law
  | eBot => exact plaw_eBot.law
  | eConj => exact law_eConj
  | eDisj => exact law_eDisj
  | d => exact law_d

/-- Rules, rotations and closure under marked contexts. -/
inductive Step : FPT → FPT → Prop where
  | localRule {p q : FPT} : Rule p q → FGood p → Step p q
  | perm {p q : FPT} : Rotation p q → Step p q
  | ctx {p q : FPT} (C : Context) : Step p q → Step (C.plug p) (C.plug q)

lemma Step.structural (a : Step p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction a with
  | localRule m h => exact ⟨iff_of_true h.1 (m.law h).1,(m.law h).2.1.symm⟩
  | perm h => exact ⟨iff_of_true h.sound.1.1 h.good.1,h.sound.2.2.concl.symm⟩
  | ctx C _ ih => exact ⟨plug_wf C ih.2 ih.1,plug_concl C ih.2⟩

/-- **Proposition S_F.** Every step is sound, in arbitrary marked contexts. -/
theorem Step.law (a : Step p q) : Law p q := by
  induction a with
  | localRule m _ => exact m.law
  | perm m => exact law_rot m
  | ctx C _ ih => exact ih.context C

/-- Marked equivalence of full proofs: the equivalence closure of `Step`. -/
def MarkedEq : FPT → FPT → Prop := Relation.EqvGen Step

namespace MarkedEq

lemma one (a : Step p q) : MarkedEq p q := .rel _ _ a
lemma refl (p : FPT) : MarkedEq p p := Relation.EqvGen.refl _
lemma symm (a : MarkedEq p q) : MarkedEq q p := Relation.EqvGen.symm _ _ a
lemma trans (a : MarkedEq p q) (d : MarkedEq q t) : MarkedEq p t :=
  Relation.EqvGen.trans _ _ _ a d

lemma ctx (C : Context) (a : MarkedEq p q) : MarkedEq (C.plug p) (C.plug q) := by
  induction a with
  | rel _ _ m => exact one (.ctx C m)
  | refl => exact refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma structural (a : MarkedEq p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction a with
  | rel _ _ m => exact m.structural
  | refl => exact ⟨Iff.rfl,rfl⟩
  | symm _ _ _ i => exact ⟨i.1.symm,i.2.symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩

lemma good (a : MarkedEq p q) (h : FGood p) : FGood q :=
  ⟨a.structural.1.mp h.1,by rw [← a.structural.2]; exact h.2⟩

theorem sound (a : MarkedEq p q) (h : FGood p) : Iso p q := by
  induction a with
  | rel _ _ m => exact (m.law h).2.2
  | refl => exact Iso.refl _
  | symm _ _ e i => exact (i ((MarkedEq.symm e).good h)).symm
  | trans _ _ _ e _ i j => exact (i h).trans (j (good e h))

end MarkedEq

end PWS.LKStar.Units.Structural.Weak.Full
end

/-! # The old marked calculus inside the full one

Each contextual step of the wide marked calculus (`Marked.Step true`)
is a single step of the full calculus in the corresponding context
obtained by embedding the old context. The embedding preserves the conclusion,
well-formedness, the lax drawing, the forced tokens and hence the marked
semantics (`iso_ofM`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.MixFree (PathIn)

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ : ASeq} {t p q : Marked.MPT} {x y z : Addr} {A B : Formula} {r : URule}

lemma ofM_readdress (σ : Addr → Addr) (t : Marked.MPT) :
    ofM (t.readdress σ) = (ofM t).readdress σ := by
  induction t <;> simp [ofM, Marked.MPT.readdress, FPT.readdress, *]

lemma ofM_marks (l : List Addr) (t : Marked.MPT) : ofM (Marked.marks l t) = marks l (ofM t) := by
  induction l <;> simp [Marked.marks, marks, ofM, *]

/-- The embedding of the old marked syntax is faithful. -/
lemma ofM_injective : Function.Injective ofM := by
  intro a b e
  induction a generalizing b with
  | one | ax => cases b <;> simp_all [ofM]
  | star => cases b <;> simp_all [ofM]
  | un r x a ih =>
    cases b <;> simp only [ofM, FPT.un.injEq, reduceCtorEq] at e
    obtain ⟨rfl, rfl, h⟩ := e
    rw [ih h]
  | wk x A a ih =>
    cases b <;> simp only [ofM, FPT.wk.injEq, reduceCtorEq] at e
    obtain ⟨rfl, rfl, h⟩ := e
    rw [ih h]
  | mark x a ih =>
    cases b <;> simp only [ofM, FPT.mark.injEq, reduceCtorEq] at e
    obtain ⟨rfl, h⟩ := e
    rw [ih h]
  | and x a a' i j =>
    cases b <;> simp only [ofM, FPT.and.injEq, reduceCtorEq] at e
    obtain ⟨rfl, h, k⟩ := e
    rw [i h, j k]
  | mix a a' i j =>
    cases b <;> simp only [ofM, FPT.mix.injEq, reduceCtorEq] at e
    obtain ⟨h, k⟩ := e
    rw [i h, j k]

/-- Embedding of old contexts. -/
def ofMC : Marked.Context → Context
  | .hole => .hole
  | .wk x A C => .wk x A (ofMC C)
  | .un r x C => .un r x (ofMC C)
  | .andL x C q => .andL x (ofMC C) (ofM q)
  | .andR x p C => .andR x (ofM p) (ofMC C)
  | .mixL C q => .mixL (ofMC C) (ofM q)
  | .mixR p C => .mixR (ofM p) (ofMC C)
  | .mark x C => .mark x (ofMC C)

lemma ofM_plugC (C : Marked.Context) (t : Marked.MPT) :
    ofM (C.plug t) = (ofMC C).plug (ofM t) := by
  induction C <;> simp [Marked.Context.plug, Context.plug, ofMC, ofM, *]

lemma lift_rotation (m : Marked.Rotation p q) : Rotation (ofM p) (ofM q) := by
  cases m with
  | uu h w => exact .uu h (ofM_good w)
  | andL h w => exact .andL h (ofM_good w)
  | andR h w => exact .andR h (ofM_good w)
  | mixL w => exact .mixL (ofM_good w)
  | mixR w => exact .mixR (ofM_good w)
  | mixComm w => exact .mixComm (ofM_good w)
  | mixAssoc w => exact .mixAssoc (ofM_good w)
  | ma00 w => exact .ma00 (ofM_good w)
  | ma01 w => exact .ma01 (ofM_good w)
  | ma10 w => exact .ma10 (ofM_good w)
  | ma11 w => exact .ma11 (ofM_good w)
  | aa00 h d w => exact .aa00 h (by rw [ofM_concl w.1.1.1]; exact d) (ofM_good w)
  | aa01 h d w => exact .aa01 h (by rw [ofM_concl w.1.1.2.1]; exact d) (ofM_good w)
  | aa10 h d w => exact .aa10 h (by rw [ofM_concl w.1.2.1.1]; exact d) (ofM_good w)
  | aa11 h d w => exact .aa11 h (by rw [ofM_concl w.1.2.1.2.1]; exact d) (ofM_good w)
  | ctrComm w =>
    simp only [ofM, ofM_readdress]
    exact .ctrComm (ofM_good w)
  | ctrAssoc w =>
    simp only [ofM, ofM_readdress]
    exact .ctrAssoc (ofM_good w)

lemma lift_rule (m : Marked.Rule p q) (h : Marked.MGood p) : Rule (ofM p) (ofM q) := by
  cases m with
  | o2 b =>
    simp only [ofM, ofM_readdress]
    exact .o2 b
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
  | m2un =>
    simp only [ofM, ofM_marks]
    exact .m2un
  | m2side n => exact .m2side n
  | m2wk n => exact .m2wk n
  | m2and => exact .m2and
  | m2mixL a => exact .m2mixL (by rw [ofM_concl h.1.1.1]; exact a)
  | m2mixR a => exact .m2mixR (by rw [ofM_concl h.1.1.2.1]; exact a)
  | m2andL a n => exact .m2andL (by rw [ofM_concl h.1.1.1]; exact a) n
  | m2andR a n => exact .m2andR (by rw [ofM_concl h.1.1.2.1]; exact a) n
  | m2comm => exact .m2comm
  | m2idem => exact .m2idem
  | m3 => exact .m3
  | m5L => exact .m5L
  | m5R => exact .m5R
  | m1R => exact .m1R
  | m1L => exact .m1L
  | mTruth => exact .mTruth
  | m4 b => exact .m4 b

/-- A single old contextual step is a single full step. -/
theorem lift_step {b : Bool} (m : Marked.Step b p q) : Step (ofM p) (ofM q) := by
  induction m with
  | localRule m h => exact .localRule (lift_rule m h) (ofM_good h)
  | perm m => exact .perm (lift_rotation m)
  | ctx C _ ih =>
    rw [ofM_plugC, ofM_plugC]
    exact .ctx (ofMC C) ih

lemma lift_steps {b : Bool} (m : Marked.Steps b p q) : MarkedEq (ofM p) (ofM q) := by
  induction m with
  | rel _ _ s => exact MarkedEq.one (lift_step s)
  | refl => exact MarkedEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma ofM_sem {t : Marked.MPT} (h : t.WF) (j : t.Wire → ι) :
    sem (ofM t) (j ∘ ofMWire t) = Marked.sem t j := by
  unfold sem Marked.sem
  rw [ofM_concl h, ofM_lax, ofM_forced]

/-- The full marked semantics restricts to the old one. -/
theorem iso_ofM (hp : p.WF) (hq : q.WF) : Iso (ofM p) (ofM q) ↔ Marked.Iso p q := by
  constructor
  · rintro ⟨ι, l, j, hl, hj, e⟩
    refine ⟨ι, l ∘ (ofMWire p).symm, j ∘ (ofMWire q).symm,
      hl.comp (ofMWire p).symm.injective, hj.comp (ofMWire q).symm.injective, ?_⟩
    rw [← ofM_sem hp, ← ofM_sem hq]
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using e
  · rintro ⟨ι, l, j, hl, hj, e⟩
    exact ⟨ι, l ∘ ofMWire p, j ∘ ofMWire q, hl.comp (ofMWire p).injective,
      hj.comp (ofMWire q).injective, by rw [ofM_sem hp, ofM_sem hq, e]⟩

end PWS.LKStar.Units.Structural.Weak.Full
end

/-! Ordinary paths and the Mix count. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Full

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.MixFree (PathIn)

variable {Γ : ASeq} {t p q u v : FPT} {x y z : Addr} {A B : Formula} {r : URule}

@[simp] lemma fMixes_readdress (σ : Addr → Addr) (p : FPT) :
    fMixes (p.readdress σ) = fMixes p := by
  induction p <;> simp [FPT.readdress, fMixes, *]

@[simp] lemma fMixes_marks (l : List Addr) (p : FPT) : fMixes (marks l p) = fMixes p := by
  induction l <;> simp [marks, fMixes, *]

lemma Context.mixes (C : Context) : fMixes (C.plug p) = fMixes (C.plug .star) + fMixes p := by
  induction C <;> simp only [Context.plug, fMixes] <;> omega

def FPath (Γ : ASeq) : FPT → FPT → Prop :=
  PathIn (fun a => FProves a Γ) Step
theorem FPath.sound (e : FPath Γ p q) : MarkedEq p q := PathIn.forget e
lemma MarkedEq.path (e : MarkedEq p q) (h : FProves p Γ) : FPath Γ p q :=
  PathIn.of_eqvGen e (fun s => by
    obtain ⟨w,l⟩ := s.structural
    simp only [FProves, w, l]) h

end PWS.LKStar.Units.Structural.Weak.Full
end
