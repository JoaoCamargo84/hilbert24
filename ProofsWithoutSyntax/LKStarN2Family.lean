import ProofsWithoutSyntax.LKStarN2Tools

/-! # G5n2, milestone 1: the family `π^Y_s`

`G5_OBSTRUCTION.md` §3, for every `s`. The atoms are

* `d = 0`, `e = 1`, `c_j = j + 1` for `1 ≤ j ≤ s`, and `y_i = s + 1 + i` for `1 ≤ i ≤ s`.

The roots of `Σ^Y_s` are `[0]` (the formula `e ∧ B`), `[1]` (`d`), `[2]` (`d̄`) and
`[2 + i]` (`ȳ_i`). Inside the root `y = [0]`:

* `X_j` is at `1^j :: y`, so `B = X₁` is at `[1,0]`;
* `Y` is at `a₁ = 1^{s+1} :: y` (`YTower.yAddr`), `Y_i` at `1^{i-1} :: a₁`, and `y_i` at
  `0 :: 1^{i-1} :: a₁` for `i < s`, `y_s` at `1^{s-1} :: a₁`.

`piY 4` is literally `TowerFour.π` (`piY_four`).

Main results: `piY_good`, `piY_ordinary`, `piY_proves`, `sigmaY_root`, `sigmaY_cases`,
`Yform_pureConj`, `Yform_leaf`, `clq_piY`, `core_piY` (the excised core is the single
`d` axiom) and `not_clq_gc`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

/-- `Ychain a k = y_a ∧ (y_{a+1} ∧ (⋯ ∧ y_{a+k}))`, with positive atoms. -/
def Ychain (a : ℕ) : ℕ → Formula
  | 0 => .lit a false
  | k + 1 => .conj (.lit a false) (Ychain (a + 1) k)

/-- `Xchain c k Y = c_c ∨ (c_{c+1} ∨ ⋯ ∨ (c_{c+k-1} ∨ Y))`, with positive atoms. -/
def Xchain (c : ℕ) : ℕ → Formula → Formula
  | 0, Y => Y
  | k + 1, Y => .disj (.lit c false) (Xchain (c + 1) k Y)

/-- `Y = y₁ ∧ (y₂ ∧ ⋯ ∧ y_s)`, a pure conjunction of the `s` atoms `s + 2, …, 2s + 1`. -/
def Yform (s : ℕ) : Formula := Ychain (s + 2) (s - 1)

/-- `B = X₁ = c₁ ∨ (c₂ ∨ ⋯ ∨ (c_s ∨ Y))`, with the atoms `c_j = j + 1`. -/
def Bform (s : ℕ) : Formula := Xchain 2 s (Yform s)

namespace YTower

/-- The address `a₁ = 1^{s+1} :: y` of `Y`, with `y = [0]`. -/
def yAddr (s : ℕ) : Addr := List.replicate (s + 1) 1 ++ [0]

/-- `κ`: the conjunctions joining the axioms on `y_a, …, y_{a+k}`, with the negative
ends at `[q], …, [q + k]`. -/
def kap (x : Addr) (q a : ℕ) : ℕ → FPT
  | 0 => .ax x [q] a
  | k + 1 => .and x (.ax (0 :: x) [q] a) (kap (1 :: x) (q + 1) (a + 1) k)

/-- `ρ`: the tower of `k` rules `∨₁[c]` at `x, 1 :: x, …`. -/
def rho (x : Addr) (c : ℕ) : ℕ → FPT → FPT
  | 0, t => t
  | k + 1, t => .un (.or₁ (.lit c false)) x (rho (1 :: x) (c + 1) k t)

/-- The tower as a context. -/
def rhoCtx (x : Addr) (c : ℕ) : ℕ → Context
  | 0 => .hole
  | k + 1 => .un (.or₁ (.lit c false)) x (rhoCtx (1 :: x) (c + 1) k)

lemma rhoCtx_plug (x : Addr) (c k : ℕ) (t : FPT) : (rhoCtx x c k).plug t = rho x c k t := by
  induction k generalizing x c with
  | zero => rfl
  | succ k ih => exact congrArg (FPT.un _ x) (ih _ _)

/-- The left premise `W[e]_{0::y} ax(p, p̄)` with the `d` axiom. -/
def left : FPT := .wk [0, 0] (.lit 1 false) (.ax [1] [2] 0)

/-- `κ₁`. -/
def core (s : ℕ) : FPT := kap (yAddr s) 3 (s + 2) (s - 1)

/-- `ρ₁`. -/
def tower (s : ℕ) : FPT := rho [1, 0] 2 s (core s)

end YTower

open YTower

/-- **The derivation `π^Y_s`** of `G5_OBSTRUCTION.md` §3. -/
def piY (s : ℕ) : FPT := .and [0] left (tower s)

/-- The sequent `Σ^Y_s`. -/
def SigmaY (s : ℕ) : ASeq := (piY s).concl

/-- The invariant: some subderivation has an occurrence of `Y` carrying a full clique. -/
def Clq (s : ℕ) (t : FPT) : Prop := CarriesClique t (Yform s)

/-- The instance at `s = 4` is the derivation of `TowerFour`. -/
theorem piY_four : piY 4 = TowerFour.π := rfl

namespace YTower

/-! ## The conjunctions `κ` -/

lemma kap_root (x : Addr) (q a k : ℕ) : (kap x q a k).concl x = some (Ychain a k) := by
  induction k generalizing x q a with
  | zero => simp [kap, FPT.concl, axOp, Ychain]
  | succ k ih => simp [kap, FPT.concl, andSeq, andV, axOp, Ychain, ih]

lemma length_ne {x : Addr} (hx : 2 ≤ x.length) (n : ℕ) : x ≠ [n] := by
  rintro rfl; simp at hx

lemma kap_roots {x : Addr} (hx : 2 ≤ x.length) {q a k : ℕ} {z : Addr} {H : Formula}
    (h : (kap x q a k).concl z = some H) :
    (z = x ∧ H = Ychain a k) ∨ ∃ n m, z = [n] ∧ q ≤ n ∧ H = .lit m true := by
  induction k generalizing x q a z H with
  | zero =>
    simp only [kap, FPT.concl, axOp] at h
    split_ifs at h with e1 e2
    · exact .inl ⟨e1, (Option.some.inj h).symm⟩
    · exact .inr ⟨q, a, e2, le_refl _, (Option.some.inj h).symm⟩
  | succ k ih =>
    by_cases e : z = x
    · subst e
      rw [kap_root] at h
      exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    have hx' : 2 ≤ (1 :: x).length := by simp; omega
    simp only [kap, FPT.concl] at h
    by_cases e0 : z = 0 :: x
    · simp [andOp, e0] at h
    by_cases e1 : z = 1 :: x
    · simp [andOp, e1] at h
    rw [andOp_of_ne _ _ _ e e0 e1] at h
    cases hp : axOp (0 :: x) [q] (Formula.lit a false) (Formula.lit a true) z with
    | some H' =>
      rw [hp] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      simp only [axOp, e0, ite_false] at hp
      split_ifs at hp with f2
      exact .inr ⟨q, a, f2, le_refl _, (Option.some.inj hp).symm⟩
    | none =>
      rw [hp, Option.none_or] at h
      rcases ih hx' h with ⟨f1, -⟩ | ⟨n, m, f1, f2, f3⟩
      · exact absurd f1 e1
      · exact .inr ⟨n, m, f1, by omega, f3⟩

lemma kap_wf {x : Addr} (hx : 2 ≤ x.length) (q a k : ℕ) : (kap x q a k).WF := by
  induction k generalizing x q a with
  | zero => exact length_ne hx q
  | succ k ih =>
    have hx' : 2 ≤ (1 :: x).length := by simp; omega
    have hx0 : 2 ≤ (0 :: x).length := by simp; omega
    refine ⟨length_ne hx0 q, ih hx' _ _, by simp [FPT.concl, axOp], by simp [kap_root], ?_, ?_, ?_⟩
    · simp [FPT.concl, axOp, length_ne hx q]
    · cases e : (kap (1 :: x) (q + 1) (a + 1) k).concl x with
      | none => rfl
      | some H =>
        rcases kap_roots hx' e with ⟨f, -⟩ | ⟨n, m, f, -⟩
        · exact absurd f.symm (List.cons_ne_self 1 x)
        · exact absurd f (length_ne hx n)
    · intro z
      by_cases hp : (FPT.ax (0 :: x) [q] a).concl z = none
      · exact .inl hp
      right
      cases e : (kap (1 :: x) (q + 1) (a + 1) k).concl z with
      | none => rfl
      | some H =>
        exfalso
        have hx1 : x ≠ [] := by rintro rfl; simp at hx
        simp only [FPT.concl, axOp] at hp
        rcases kap_roots hx' e with ⟨rfl, -⟩ | ⟨n, m, rfl, f2, -⟩
        · split_ifs at hp with g1 g2
          · simp at g1
          · simp only [List.cons.injEq] at g2; exact hx1 g2.2
          · exact hp rfl
        · split_ifs at hp with g1 g2
          · simp only [List.cons.injEq] at g1; exact hx1 g1.2.symm
          · simp only [List.cons.injEq] at g2; omega
          · exact hp rfl

lemma kap_ordinary (x : Addr) (q a k : ℕ) : (kap x q a k).Ordinary := by
  induction k generalizing x q a with
  | zero => trivial
  | succ k ih => exact ⟨trivial, ih _ _ _⟩

/-- The tokens of `κ` over its conjunction form a full clique. -/
lemma kap_clique (x : Addr) (q a k : ℕ) :
    HasClq (kap x q a k) _root_.id x (Ychain a k) [] := by
  induction k generalizing x q a with
  | zero => exact hasClq_ax _
  | succ k ih => exact hasClq_and_root (hasClq_ax _) ((ih (1 :: x) (q + 1) (a + 1)).rename Sum.inr)

/-! ## The tower `ρ` -/

lemma replicate_cons (k : ℕ) (x : Addr) :
    List.replicate (k + 1) 1 ++ x = List.replicate k 1 ++ 1 :: x := by
  simp [List.replicate_succ']

lemma rho_root {x : Addr} {c k : ℕ} {t : FPT} {X : Formula}
    (h : t.concl (List.replicate k 1 ++ x) = some X) :
    (rho x c k t).concl x = some (Xchain c k X) := by
  induction k generalizing x c with
  | zero => simpa [rho, Xchain] using h
  | succ k ih =>
    rw [replicate_cons] at h
    simp [rho, FPT.concl, unOp, URule.fseq, ih h, Xchain]

lemma rho_roots {x : Addr} {c k : ℕ} {t : FPT} {z : Addr} {H : Formula}
    (h : (rho x c k t).concl z = some H) :
    z = x ∨ (t.concl z = some H ∧ z ≠ List.replicate k 1 ++ x) := by
  induction k generalizing x c with
  | zero =>
    by_cases e : z = x
    · exact .inl e
    · exact .inr ⟨h, by simpa using e⟩
  | succ k ih =>
    by_cases e : z = x
    · exact .inl e
    simp only [rho, FPT.concl] at h
    by_cases e1 : z = 1 :: x
    · simp [unOp, e1, URule.digits] at h
    rw [unOp_of_ne _ _ e (by simp [URule.digits, e1])] at h
    rcases ih h with f | ⟨f1, f2⟩
    · exact absurd f e1
    · exact .inr ⟨f1, by rwa [replicate_cons]⟩

lemma rho_wf {x : Addr} {c k : ℕ} {t : FPT} (ht : t.WF)
    (hr : t.concl (List.replicate k 1 ++ x) ≠ none)
    (hn : ∀ j < k, t.concl (List.replicate j 1 ++ x) = none) : (rho x c k t).WF := by
  induction k generalizing x c with
  | zero => exact ht
  | succ k ih =>
    have hr' : t.concl (List.replicate k 1 ++ 1 :: x) ≠ none := by rwa [← replicate_cons]
    have hn' : ∀ j < k, t.concl (List.replicate j 1 ++ 1 :: x) = none := fun j hj => by
      rw [← replicate_cons]; exact hn (j + 1) (by omega)
    obtain ⟨X, hX⟩ := Option.ne_none_iff_exists'.mp hr'
    refine ⟨ih hr' hn', by simp [URule.fseq, rho_root hX], ?_⟩
    cases e2 : (rho (1 :: x) (c + 1) k t).concl x with
    | none => rfl
    | some H =>
      rcases rho_roots e2 with f | ⟨f1, -⟩
      · exact absurd f.symm (List.cons_ne_self 1 x)
      · have := hn 0 (by omega)
        simp only [List.replicate_zero, List.nil_append] at this
        rw [this] at f1; cases f1

lemma rho_ordinary {x : Addr} {c k : ℕ} {t : FPT} (h : t.Ordinary) : (rho x c k t).Ordinary := by
  induction k generalizing x c with
  | zero => exact h
  | succ k ih => exact ih

/-! ## `π^Y_s` -/

lemma yAddr_eq (s : ℕ) : yAddr s = List.replicate s 1 ++ [1, 0] := by
  simp [yAddr, List.replicate_succ']

lemma yAddr_length (s : ℕ) : 2 ≤ (yAddr s).length := by simp [yAddr]

lemma core_root (s : ℕ) : (core s).concl (yAddr s) = some (Yform s) := kap_root _ _ _ _

lemma core_roots {s : ℕ} {z : Addr} {H : Formula} (h : (core s).concl z = some H) :
    (z = yAddr s ∧ H = Yform s) ∨ ∃ n m, z = [n] ∧ 3 ≤ n ∧ H = .lit m true :=
  kap_roots (yAddr_length s) h

lemma tower_root (s : ℕ) : (tower s).concl [1, 0] = some (Bform s) :=
  rho_root (by rw [← yAddr_eq]; exact core_root s)

lemma tower_roots {s : ℕ} {z : Addr} {H : Formula} (h : (tower s).concl z = some H) :
    z = [1, 0] ∨ ∃ n m, z = [n] ∧ 3 ≤ n ∧ H = .lit m true := by
  rcases rho_roots h with e | ⟨h', ne⟩
  · exact .inl e
  rcases core_roots h' with ⟨rfl, -⟩ | k
  · exact absurd (yAddr_eq s) ne
  · exact .inr k

lemma tower_wf (s : ℕ) : (tower s).WF := by
  refine rho_wf (kap_wf (yAddr_length s) _ _ _) (by rw [← yAddr_eq, core_root]; simp) ?_
  intro j hj
  cases e : (core s).concl (List.replicate j 1 ++ [1, 0]) with
  | none => rfl
  | some H =>
    exfalso
    rcases core_roots e with ⟨f, -⟩ | ⟨n, m, f, -⟩
    · rw [yAddr_eq] at f
      have := congrArg List.length f
      simp at this; omega
    · have := congrArg List.length f
      simp at this

lemma left_concl (z : Addr) :
    left.concl z = if z = [0, 0] then some (.lit 1 false) else
      if z = [1] then some (.lit 0 false) else if z = [2] then some (.lit 0 true) else none := by
  simp only [left, FPT.concl, addRoot, axOp]

lemma piY_root0 (s : ℕ) : (piY s).concl [0] = some (.conj (.lit 1 false) (Bform s)) := by
  simp [piY, FPT.concl, andSeq, andV, left_concl, tower_root]

lemma piY_roots {s : ℕ} {z : Addr} {H : Formula} (h : (piY s).concl z = some H) :
    (z = [0] ∧ H = .conj (.lit 1 false) (Bform s)) ∨ ∃ n m b, z = [n] ∧ H = .lit m b := by
  by_cases e : z = [0]
  · subst e
    rw [piY_root0] at h
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  right
  simp only [piY, FPT.concl] at h
  by_cases e0 : z = [0, 0]
  · simp [andOp, e0] at h
  by_cases e1 : z = [1, 0]
  · simp [andOp, e1] at h
  rw [andOp_of_ne _ _ _ e e0 e1] at h
  cases hl : left.concl z with
  | some H' =>
    rw [hl] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    rw [left_concl] at hl
    simp only [e0, ite_false] at hl
    split_ifs at hl with f2 f3
    · exact ⟨1, 0, false, f2, (Option.some.inj hl).symm⟩
    · exact ⟨2, 0, true, f3, (Option.some.inj hl).symm⟩
  | none =>
    rw [hl, Option.none_or] at h
    rcases tower_roots h with f | ⟨n, m, f, -, rfl⟩
    · exact absurd f e1
    · exact ⟨n, m, true, f, rfl⟩

lemma piY_root_length {s : ℕ} {z : Addr} (h : (piY s).concl z ≠ none) : z.length = 1 := by
  obtain ⟨H, hH⟩ := Option.ne_none_iff_exists'.mp h
  rcases piY_roots hH with ⟨rfl, -⟩ | ⟨n, m, b, rfl, -⟩ <;> rfl

theorem _root_.PWS.LKStar.Weak.Full.piY_good (s : ℕ) : FGood (piY s) := by
  refine ⟨⟨⟨by simp [FPT.WF], by simp [FPT.concl, axOp]⟩, tower_wf s, by simp [left_concl], by simp [tower_root],
    by simp [left_concl], ?_, ?_⟩, ?_⟩
  · cases e : (tower s).concl [0] with
    | none => rfl
    | some H =>
      rcases tower_roots e with f | ⟨n, m, f, f2, -⟩
      · cases f
      · simp at f; omega
  · intro z
    by_cases hl : left.concl z = none
    · exact .inl hl
    right
    cases e : (tower s).concl z with
    | none => rfl
    | some H =>
      exfalso
      rw [left_concl] at hl
      rcases tower_roots e with rfl | ⟨n, m, rfl, f2, -⟩
      · simp at hl
      · split_ifs at hl with g1 g2 g3
        · simp at g1
        · simp at g2; omega
        · simp at g3; omega
        · exact hl rfl
  · intro y z hy hz yz
    exact yz.eq_of_length ((piY_root_length hy).trans (piY_root_length hz).symm)

theorem _root_.PWS.LKStar.Weak.Full.piY_ordinary (s : ℕ) : (piY s).Ordinary :=
  ⟨trivial, rho_ordinary (kap_ordinary _ _ _ _)⟩

theorem _root_.PWS.LKStar.Weak.Full.piY_markFree (s : ℕ) : (piY s).MarkFree := (piY_ordinary s).markFree

theorem _root_.PWS.LKStar.Weak.Full.piY_proves (s : ℕ) : FProves (piY s) (SigmaY s) :=
  ⟨(piY_good s).1, rfl, (piY_good s).2⟩

/-! ## The sequent `Σ^Y_s` -/

/-- The root `[0]` carries `e ∧ B`. -/
theorem _root_.PWS.LKStar.Weak.Full.sigmaY_root (s : ℕ) : SigmaY s [0] = some (.conj (.lit 1 false) (Bform s)) :=
  piY_root0 s

/-- Every other root carries a literal. -/
theorem _root_.PWS.LKStar.Weak.Full.sigmaY_cases {s : ℕ} {z : Addr} {H : Formula} (h : SigmaY s z = some H) :
    (z = [0] ∧ H = .conj (.lit 1 false) (Bform s)) ∨ ∃ m b, H = .lit m b := by
  rcases piY_roots h with k | ⟨n, m, b, -, rfl⟩
  · exact .inl k
  · exact .inr ⟨m, b, rfl⟩

/-! ## The formula `Y` -/

lemma Ychain_conjs (a k : ℕ) : (Ychain a k).Conjs := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih => exact ⟨trivial, ih _⟩

lemma Ychain_pos (a k : ℕ) : (Ychain a k).Pos := by
  induction k generalizing a with
  | zero =>
    intro l n b h
    exact (Formula.lit.inj (Formula.sub_lit h).2).2
  | succ k ih =>
    intro l n b h
    cases l with
    | nil => cases h
    | cons d l =>
      cases d
      · exact (Formula.lit.inj (Formula.sub_lit h).2).2
      · exact ih _ l n b h

/-- The leaf of `y_{a+m}`. -/
lemma Ychain_leaf {a k m : ℕ} (hm : m ≤ k) :
    ∃ l, (Ychain a k).sub l = some (.lit (a + m) false) := by
  induction k generalizing a m with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨[], rfl⟩
  | succ k ih =>
    cases m with
    | zero => exact ⟨[false], rfl⟩
    | succ m =>
      obtain ⟨l, hl⟩ := ih (a := a + 1) (m := m) (by omega)
      exact ⟨true :: l, by rw [show a + (m + 1) = a + 1 + m by omega]; exact hl⟩

theorem _root_.PWS.LKStar.Weak.Full.Yform_pureConj {s : ℕ} (hs : 2 ≤ s) : (Yform s).PureConj := by
  obtain ⟨k, hk⟩ : ∃ k, s - 1 = k + 1 := ⟨s - 2, by omega⟩
  refine ⟨⟨_, _, by rw [Yform, hk]; rfl⟩, Ychain_conjs _ _⟩

theorem _root_.PWS.LKStar.Weak.Full.Yform_pos (s : ℕ) : (Yform s).Pos := Ychain_pos _ _

/-- `Y` has a positive leaf on each atom `y_i = s + 1 + i`, `1 ≤ i ≤ s`. -/
theorem _root_.PWS.LKStar.Weak.Full.Yform_leaf {s i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ s) :
    ∃ l, (Yform s).sub l = some (.lit (s + 1 + i) false) := by
  obtain ⟨l, hl⟩ := Ychain_leaf (a := s + 2) (k := s - 1) (m := i - 1) (by omega)
  exact ⟨l, by rw [show s + 1 + i = s + 2 + (i - 1) by omega]; exact hl⟩

/-! ## The clique and its absence after collection -/

theorem _root_.PWS.LKStar.Weak.Full.clq_piY {s : ℕ} (hs : 2 ≤ s) : Clq s (piY s) := by
  have _ := hs
  obtain ⟨g, K, e, k⟩ := kap_clique (yAddr s) 3 (s + 2) (s - 1)
  refine ⟨.andR [0] left (rhoCtx [1, 0] 2 s), core s, yAddr s, g, K, ?_, core_root s, e, k⟩
  simp only [Context.plug, rhoCtx_plug]
  rfl

lemma kap_prune {ι : Type} (x : Addr) (q a k : ℕ) :
    ∀ (f : (kap x q a k).Wire → ι) (S : Set Addr), x ∈ S → prune (kap x q a k) f S = .zero := by
  induction k generalizing x q a with
  | zero =>
    intro f S hx
    simp [kap, prune, hx]
  | succ k ih =>
    intro f S hx
    have h1 : prune (kap (1 :: x) (q + 1) (a + 1) k) (f ∘ Sum.inr) (force S (1 :: x) True) =
        .zero := ih _ _ _ _ _ (by simp [force])
    have m0 : 0 :: x ∈ force S (0 :: x) (x ∈ S) := by simp [force, hx]
    simp [kap, prune, m0, Part.concl, Part.join]
    exact h1

lemma rho_prune {ι : Type} (x : Addr) (c k : ℕ) (t : FPT)
    (ht : ∀ (f : t.Wire → ι) (S : Set Addr), List.replicate k 1 ++ x ∈ S → prune t f S = .zero) :
    ∀ (f : (rho x c k t).Wire → ι) (S : Set Addr), x ∈ S → prune (rho x c k t) f S = .zero := by
  induction k generalizing x c with
  | zero => exact fun f S hx => ht f S (by simpa using hx)
  | succ k ih =>
    intro f S hx
    have ht' : ∀ (f : t.Wire → ι) (S : Set Addr), List.replicate k 1 ++ 1 :: x ∈ S →
        prune t f S = .zero := fun f S h => ht f S (by rwa [replicate_cons])
    have m : 1 :: x ∈ pull S (.or₁ (.lit c false)) x := by
      simp [pull, Inputs, URule.digits, hx]
    have := ih (1 :: x) (c + 1) ht' f _ m
    simp only [rho, prune, this]
    simp [Part.rebuild, Part.concl]

/-- **The excised core of `π^Y_s` is the single `d` axiom.** -/
theorem _root_.PWS.LKStar.Weak.Full.core_piY (s : ℕ) : excCore (piY s) = .ax [1] [2] 0 := by
  have z : ∀ {ι : Type} (f : (tower s).Wire → ι) (S : Set Addr), [1, 0] ∈ S →
      prune (tower s) f S = .zero := fun f S h =>
    rho_prune [1, 0] 2 s (core s)
      (fun f S h => kap_prune _ _ _ _ f S (by rwa [yAddr_eq])) f S h
  have a : ∀ {ι : Type} (f : left.Wire → ι) (S : Set Addr), [1] ∉ S → [2] ∉ S →
      prune left f S = .tree (.ax [1] [2] 0) f := by
    intro ι f S h1 h2
    simp [left, prune, h1, h2]
  simp [excCore, ε, excise, piY, prune, a, z, force, Part.concl, FPT.concl, axOp, Part.join,
    Part.proof]

theorem _root_.PWS.LKStar.Weak.Full.not_clq_gc {s : ℕ} (hs : 2 ≤ s) : ¬ Clq s (gc (piY s)) := by
  have h := (gc_proves (piY_good s) (piY_ordinary s)).good
  unfold Clq gc at *
  rw [core_piY] at h ⊢
  exact no_clique_restore_ax _ _ _ (Yform_pureConj hs) h

end YTower

end PWS.LKStar.Weak.Full
