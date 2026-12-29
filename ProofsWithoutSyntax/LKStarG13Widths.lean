import ProofsWithoutSyntax.LKStarG9RawWidth
import ProofsWithoutSyntax.LKStarN2Facts

/-! # G13, H2: the raw transposition at every width

`RawWidth.width_two` treats width two. The family here is the one of `G5_OBSTRUCTION.md` §11
with `m` conjuncts and a tower of height `m`, which `scripts/lk_weak.py` checks for
`m = 2, 3, 4`. `width s` settles every `s ≥ 2`: both sides prove `Σ^Y_s`, their
combinatorial proofs agree, and the clique is lost. At `s = 2` the two proofs are
literally those of `RawWidth.width_two` (`σ_two`, `σ'_two`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Graph

namespace RawWidths

open Raw YTower

variable {s : ℕ} {u v z : Addr}

/-- The two exchanged leaves, `0::2::a` and `0::3::a`. -/
def i₀ (s : ℕ) : Addr := 0 :: 2 :: yAddr s
def j₀ (s : ℕ) : Addr := 0 :: 3 :: yAddr s

/-- An axiom on `y₁` at `u`, with a weakened `y₁` at `v`. -/
def leaf (s : ℕ) (u v : Addr) : FPT := .wk v (.lit (s+2) false) (.ax u [3] (s+2))

/-- The first copy of `Y`, at `2::a`. -/
def upper (s : ℕ) (u v : Addr) : FPT :=
  .and (2::yAddr s) (leaf s u v) (kap (1::2::yAddr s) 4 (s+3) (s-2))

/-- The second copy of `Y`, at `3::a`, with a weakened second conjunct. -/
def both (s : ℕ) (u v : Addr) : FPT :=
  .and (3::yAddr s) (upper s u v) (.wk (1::3::yAddr s) (Ychain (s+3) (s-2)) .star)

def body (s : ℕ) (u v : Addr) : FPT := .un .ctr (yAddr s) (both s u v)
def hole (s : ℕ) (u v : Addr) : FPT := rho [1,0] 2 s (body s u v)

/-- The proof on the left of the scheme. -/
def σ (s : ℕ) : FPT :=
  Raw.dead true [0] (.lit 1 false) RawWidth.side (hole s (i₀ s) (j₀ s))
/-- The same proof with the two leaf addresses exchanged in the hole. -/
def σ' (s : ℕ) : FPT :=
  Raw.dead true [0] (.lit 1 false) RawWidth.side
    ((hole s (i₀ s) (j₀ s)).readdress (swap (i₀ s) (j₀ s)))

/-! ## The exchanged hole -/

lemma kap_readdress {τ : Addr → Addr} {x : Addr} (h : ∀ z, x <:+ z → τ z = z)
    (one : ∀ n, τ [n] = [n]) (q a k : ℕ) : (kap x q a k).readdress τ = kap x q a k := by
  induction k generalizing x q a with
  | zero => simp only [kap, FPT.readdress, h x List.suffix_rfl, one]
  | succ k ih =>
    simp only [kap, FPT.readdress, h x List.suffix_rfl, h (0::x) (List.suffix_cons _ _), one,
      ih (fun z m => h z ((List.suffix_cons _ _).trans m))]

lemma rho_readdress {τ : Addr → Addr} {N : ℕ} (h : ∀ z : Addr, z.length < N → τ z = z)
    {x : Addr} {c k : ℕ} (m : x.length + k ≤ N) (t : FPT) :
    (rho x c k t).readdress τ = rho x c k (t.readdress τ) := by
  induction k generalizing x c with
  | zero => rfl
  | succ k ih =>
    simp only [rho, FPT.readdress]
    rw [h x (by omega), ih (by simp only [List.length_cons]; omega)]

lemma swap_short (z : Addr) (h : z.length < s + 4) : swap (i₀ s) (j₀ s) z = z :=
  swap_of_ne (by rintro rfl; simp [i₀, yAddr] at h) (by rintro rfl; simp [j₀, yAddr] at h)

lemma head_ne {d e : ℕ} {x y z : Addr} (n : d ≠ e) (l : x.length = y.length)
    (h : d::x <:+ z) : z ≠ e::y := by
  rintro rfl
  have := h.eq_of_length (by simp [l])
  exact n (List.cons.inj this).1

lemma hole_readdress (s : ℕ) :
    (hole s (i₀ s) (j₀ s)).readdress (swap (i₀ s) (j₀ s)) = hole s (j₀ s) (i₀ s) := by
  have one (n : ℕ) : swap (i₀ s) (j₀ s) [n] = [n] := swap_short _ (by simp)
  have k : (kap (1::2::yAddr s) 4 (s+3) (s-2)).readdress (swap (i₀ s) (j₀ s)) =
      kap (1::2::yAddr s) 4 (s+3) (s-2) := kap_readdress (fun z m => swap_of_ne
        (head_ne (d := 1) (e := 0) (y := 2::yAddr s) one_ne_zero rfl m)
        (head_ne (d := 1) (e := 0) (x := 2::yAddr s) (y := 3::yAddr s) one_ne_zero (by simp) m)) one _ _ _
  have e0 : swap (i₀ s) (j₀ s) (yAddr s) = yAddr s := swap_short _ (by simp [yAddr])
  have e2 : swap (i₀ s) (j₀ s) (2::yAddr s) = 2::yAddr s := swap_short _ (by simp [yAddr])
  have e3 : swap (i₀ s) (j₀ s) (3::yAddr s) = 3::yAddr s := swap_short _ (by simp [yAddr])
  have e4 : swap (i₀ s) (j₀ s) (1::3::yAddr s) = 1::3::yAddr s := swap_of_ne
    (by simp [i₀]) (by simp [j₀])
  unfold hole
  rw [rho_readdress (N := s+4) (fun z m => swap_short z m) (by simp; omega)]
  simp only [body, both, upper, leaf, FPT.readdress, k, e0, e2, e3, e4, one, swap_left, swap_right]

lemma σ'_eq (s : ℕ) :
    σ' s = Raw.dead true [0] (.lit 1 false) RawWidth.side (hole s (j₀ s) (i₀ s)) := by
  rw [σ', hole_readdress]

/-- At width two these are the proofs of `RawWidth.width_two`. -/
theorem σ_two : σ 2 = RawWidth.σ := rfl
theorem σ'_two : σ' 2 = RawWidth.σ' := rfl

/-! ## Conclusions -/

/-- The negative ends of `κ`. -/
def fan (q a k : ℕ) : ASeq
  | [n] => if q ≤ n ∧ n ≤ q + k then some (.lit (a + (n - q)) true) else none
  | _ => none

lemma fan_long (q a k : ℕ) (h : z.length ≠ 1) : fan q a k z = none := by
  match z with
  | [] => rfl
  | [n] => simp at h
  | _::_::_ => rfl

lemma fan_some {q a k : ℕ} {H : Formula} (h : fan q a k z = some H) :
    ∃ n m, z = [n] ∧ q ≤ n ∧ H = .lit m true := by
  match z with
  | [] => cases h
  | [n] =>
    simp only [fan] at h
    split_ifs at h with e
    exact ⟨n, _, rfl, e.1, (Option.some.inj h).symm⟩
  | _::_::_ => cases h

/-- The first end of `κ`, split off. -/
lemma fan_step (q a k : ℕ) (z : Addr) :
    (if z = [q] then some (Formula.lit a true) else none).or (fan (q+1) (a+1) k z) =
      fan q a (k+1) z := by
  match z with
  | [] => rfl
  | [n] =>
    simp only [fan, List.cons.injEq, and_true]
    by_cases e : n = q
    · subst e; simp
    by_cases l : q + 1 ≤ n ∧ n ≤ q + 1 + k
    · have m : q ≤ n ∧ n ≤ q + (k+1) := by omega
      simp only [e, l, m, and_self, ite_true, ite_false, Option.none_or]
      congr 2; omega
    · have m : ¬ (q ≤ n ∧ n ≤ q + (k+1)) := by omega
      simp only [e, l, m, ite_false, Option.none_or]
  | _::_::_ => simp [fan]

lemma kap_concl {x : Addr} (hx : 2 ≤ x.length) (q a k : ℕ) (z : Addr) :
    (kap x q a k).concl z = if z = x then some (Ychain a k) else fan q a k z := by
  induction k generalizing x q a z with
  | zero =>
    simp only [kap, FPT.concl, axOp, Ychain]
    split_ifs with e f
    · rfl
    · subst f; simp [fan]
    · match z with
      | [] => rfl
      | [n] =>
        have n' : n ≠ q := fun e => f (by rw [e])
        exact (ite_eq_right (by omega)).symm
      | _::_::_ => rfl
  | succ k ih =>
    by_cases e : z = x
    · subst e; simp [kap_root]
    have long (d : ℕ) : (d::x).length ≠ 1 := by rw [List.length_cons]; omega
    simp only [kap, FPT.concl, e, ite_false]
    by_cases e0 : z = 0::x
    · subst e0; rw [fan_long _ _ _ (long 0)]; simp [andOp]
    by_cases e1 : z = 1::x
    · subst e1; rw [fan_long _ _ _ (long 1)]; simp [andOp]
    rw [andOp_of_ne _ _ _ e e0 e1, ih (by simp; omega), ite_eq_right e1, ← fan_step]
    simp only [axOp, e0, ite_false]

/-- The two leaves in one of the two orders. -/
def Pair (s : ℕ) (u v : Addr) : Prop := (u = i₀ s ∧ v = j₀ s) ∨ (u = j₀ s ∧ v = i₀ s)

lemma long_ne {x : Addr} (h : 2 ≤ x.length) (n : ℕ) : x ≠ [n] := by rintro rfl; simp at h

lemma leaf_concl (h : Pair s u v) (z : Addr) : (leaf s u v).concl z =
    if z = i₀ s then some (.lit (s+2) false) else if z = j₀ s then some (.lit (s+2) false) else
      if z = [3] then some (.lit (s+2) true) else none := by
  have n : i₀ s ≠ j₀ s := by simp [i₀, j₀]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [leaf, FPT.concl, addRoot, axOp] <;> split_ifs <;> simp_all

lemma leaf_wf (h : Pair s u v) : (leaf s u v).WF := by
  have a : i₀ s ≠ [3] := long_ne (by simp [i₀]) _
  have b : j₀ s ≠ [3] := long_ne (by simp [j₀]) _
  have n : i₀ s ≠ j₀ s := by simp [i₀, j₀]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a, by simp [FPT.concl, axOp, n.symm, b]⟩
  · exact ⟨b, by simp [FPT.concl, axOp, n, a]⟩

lemma suc_eq (hs : 2 ≤ s) : s - 2 + 1 = s - 1 := by omega

lemma upper_concl (hs : 2 ≤ s) (h : Pair s u v) (z : Addr) : (upper s u v).concl z =
    if z = 2::yAddr s then some (Yform s) else if z = j₀ s then some (.lit (s+2) false) else
      fan 3 (s+2) (s-1) z := by
  have l : 2 ≤ (1::2::yAddr s).length := by simp
  by_cases e : z = 2::yAddr s
  · subst e
    simp only [upper, FPT.concl, andOp, andSeq, andV, ite_true]
    rw [leaf_concl h, kap_root]
    simp [i₀, Yform_eq hs]
  simp only [upper, FPT.concl, e, ite_false]
  by_cases e0 : z = 0::2::yAddr s
  · subst e0
    rw [fan_long _ _ _ (by simp [yAddr])]; simp [andOp, j₀]
  by_cases e1 : z = 1::2::yAddr s
  · subst e1
    rw [fan_long _ _ _ (by simp [yAddr])]; simp [andOp, j₀]
  rw [andOp_of_ne _ _ _ e e0 e1, leaf_concl h, kap_concl l, ite_eq_right e1,
    ite_eq_right (show ¬ z = i₀ s from e0), ← suc_eq hs, ← fan_step]
  by_cases e2 : z = j₀ s
  · simp [e2]
  · simp only [e2, ite_false]

lemma both_concl (hs : 2 ≤ s) (h : Pair s u v) (z : Addr) : (both s u v).concl z =
    if z = 3::yAddr s then some (Yform s) else if z = 2::yAddr s then some (Yform s) else
      fan 3 (s+2) (s-1) z := by
  by_cases e : z = 3::yAddr s
  · subst e
    simp only [both, FPT.concl, andOp, andSeq, andV, ite_true]
    rw [upper_concl hs h]
    simp [j₀, Yform_eq hs, addRoot]
  simp only [both, FPT.concl, e, ite_false]
  by_cases e0 : z = 0::3::yAddr s
  · subst e0
    rw [fan_long _ _ _ (by simp [yAddr])]; simp [andOp]
  by_cases e1 : z = 1::3::yAddr s
  · subst e1
    rw [fan_long _ _ _ (by simp [yAddr])]; simp [andOp]
  rw [andOp_of_ne _ _ _ e e0 e1, upper_concl hs h, ite_eq_right (show ¬ z = j₀ s from e0)]
  simp [addRoot, e1]

/-- The contracted hole proves the same sequent as `κ₁`. -/
lemma body_concl (hs : 2 ≤ s) (h : Pair s u v) : (body s u v).concl = (YTower.core s).concl := by
  funext z
  rw [YTower.core, kap_concl (yAddr_length s)]
  by_cases e : z = yAddr s
  · subst e
    simp [body, FPT.concl, unOp, URule.fseq, both_concl hs h, Yform]
  simp only [body, FPT.concl, e, ite_false]
  by_cases e2 : z = 2::yAddr s
  · subst e2
    rw [fan_long _ _ _ (by simp [yAddr])]; simp [unOp, URule.digits]
  by_cases e3 : z = 3::yAddr s
  · subst e3
    rw [fan_long _ _ _ (by simp [yAddr])]; simp [unOp, URule.digits]
  rw [unOp_of_ne _ _ e (by simp [URule.digits, e2, e3]), both_concl hs h]
  simp [e2, e3]

lemma body_wf (hs : 2 ≤ s) (h : Pair s u v) : (body s u v).WF := by
  have l : 2 ≤ (1::2::yAddr s).length := by simp
  have hu : (upper s u v).WF := by
    refine ⟨leaf_wf h, kap_wf l _ _ _, ?_, by simp [kap_root], ?_, ?_, ?_⟩
    · rw [leaf_concl h]; simp [i₀]
    · rw [leaf_concl h]; simp [i₀, j₀, yAddr]
    · rw [kap_concl l, fan_long _ _ _ (by simp [yAddr])]; simp
    · intro z
      by_cases m : (leaf s u v).concl z = none
      · exact .inl m
      right
      rw [leaf_concl h] at m
      rw [kap_concl l]
      split_ifs at m with a b c
      · subst a; rw [fan_long _ _ _ (by simp [i₀])]; simp [i₀]
      · subst b; rw [fan_long _ _ _ (by simp [j₀])]; simp [j₀]
      · subst c; simp [fan]
      · exact (m rfl).elim
  refine ⟨⟨hu, ⟨trivial, rfl⟩, ?_, by simp [FPT.concl, addRoot], ?_, by simp [FPT.concl, addRoot], ?_⟩,
    by simp [URule.fseq, both_concl hs h], ?_⟩
  · rw [upper_concl hs h]; simp [j₀]
  · rw [upper_concl hs h, fan_long _ _ _ (by simp [yAddr])]; simp [j₀]
  · intro z
    by_cases m : z = 1::3::yAddr s
    · subst m
      rw [upper_concl hs h, fan_long _ _ _ (by simp [yAddr])]; simp [j₀]
    · right; simp [FPT.concl, addRoot, m]
  · rw [both_concl hs h, fan_long _ _ _ (by simp [yAddr])]; simp

/-! ## The two sides -/

lemma pair : Pair s (i₀ s) (j₀ s) := .inl ⟨rfl, rfl⟩
lemma pair' : Pair s (j₀ s) (i₀ s) := .inr ⟨rfl, rfl⟩

/-- Everything below the contraction. -/
def frame (s : ℕ) : Context := .andR [0] left (rhoCtx [1,0] 2 s)

lemma frame_core (s : ℕ) : (frame s).plug (YTower.core s) = piY s := by
  simp [frame, Context.plug, rhoCtx_plug, piY, tower]

lemma frame_body (s : ℕ) (u v : Addr) : (frame s).plug (body s u v) =
    Raw.dead true [0] (.lit 1 false) RawWidth.side (hole s u v) := by
  simp only [frame, Context.plug, rhoCtx_plug]; rfl

lemma sound (hs : 2 ≤ s) (h : Pair s u v) :
    FGood ((frame s).plug (body s u v)) ∧ ((frame s).plug (body s u v)).concl = SigmaY s := by
  have c := body_concl hs h
  have w : (body s u v).WF ↔ (YTower.core s).WF :=
    iff_of_true (body_wf hs h) (kap_wf (yAddr_length s) _ _ _)
  refine ⟨(plug_good (frame s) c w).mpr ?_, (plug_concl (frame s) c).trans ?_⟩
  · rw [frame_core]; exact piY_good s
  · rw [frame_core]; rfl

lemma good (hs : 2 ≤ s) : FGood (σ s) := by
  have := (sound hs pair).1
  rwa [frame_body] at this
lemma good' (hs : 2 ≤ s) : FGood (σ' s) := by
  have := (sound hs pair').1
  rwa [frame_body, ← σ'_eq] at this
lemma concl_eq (hs : 2 ≤ s) : (σ s).concl = SigmaY s := by
  have := (sound hs pair).2
  rwa [frame_body] at this
lemma concl_eq' (hs : 2 ≤ s) : (σ' s).concl = SigmaY s := by
  have := (sound hs pair').2
  rwa [frame_body, ← σ'_eq] at this

lemma rho_markFree {x : Addr} {c k : ℕ} {t : FPT} (h : t.MarkFree) : (rho x c k t).MarkFree := by
  induction k generalizing x c with
  | zero => exact h
  | succ k ih => exact ih

lemma markFree (u v : Addr) :
    (Raw.dead true [0] (.lit 1 false) RawWidth.side (hole s u v)).MarkFree :=
  ⟨trivial, rho_markFree ⟨⟨trivial, (kap_ordinary _ _ _ _).markFree⟩, trivial⟩⟩

lemma above (d e : ℕ) (s : ℕ) : ([1,0] : Addr) <:+ d::e::yAddr s := by
  rw [yAddr_eq]
  exact ⟨d::e::List.replicate s 1, by simp⟩

theorem iso (hs : 2 ≤ s) : Iso (σ s) (σ' s) :=
  single_sound (good hs) (good' hs) (markFree _ _) (by
      have := markFree (s := s) (j₀ s) (i₀ s)
      rwa [← σ'_eq] at this)
    ((concl_eq hs).trans (concl_eq' hs).symm) (above _ _ s) (above _ _ s)

/-! ## The clique on the left -/

theorem clique (hs : 2 ≤ s) : Clq s (σ s) := by
  have k : RootClq (upper s (i₀ s) (j₀ s)) (2::yAddr s) (Yform s) := by
    refine ⟨by rw [upper_concl hs pair]; simp, ?_⟩
    rw [Yform_eq hs]
    refine hasClq_and_root ?_ ((kap_clique _ _ _ _).rename Sum.inr)
    obtain ⟨g, K, e, k⟩ := hasClq_ax (a := i₀ s) (b := [3]) (n := s+2)
      (fun _ => (Sum.inl () : (upper s (i₀ s) (j₀ s)).Wire))
    refine ⟨g, K, ?_, k⟩
    change addRoot (j₀ s) empty (lax (.ax (i₀ s) [3] (s+2)) _) (i₀ s) = _
    exact (ite_eq_right (by simp [i₀, j₀])).trans e
  have k₂ := cc_plug (frame s) (cc_plug (.un .ctr (yAddr s) (.andL (3::yAddr s) .hole
    (.wk (1::3::yAddr s) (Ychain (s+3) (s-2)) .star))) (cc_of_full k))
  have e := frame_body s (i₀ s) (j₀ s)
  unfold Clq σ
  rw [← e]
  exact k₂

/-! ## No clique on the right -/

lemma Ychain_ne_neg (a k m : ℕ) : Ychain a k ≠ .lit m true := by
  cases k <;> simp [Ychain]

lemma Ychain_head {a b k l : ℕ} (h : Ychain a k = Ychain b l) : a = b := by
  cases k <;> cases l <;> simp [Ychain] at h
  · exact h
  · exact h.1

lemma not_full_of {t : FPT} {F : Formula} (h : ∀ z, t.concl z ≠ some F) : ¬ RootFull t F :=
  fun ⟨z, e, _⟩ => h z e

lemma no_kap {x : Addr} (hx : 2 ≤ x.length) (q a k b l : ℕ) (n : b < a) :
    ¬ CarriesClique (kap x q a k) (Ychain b l) := by
  have root {x : Addr} (hx : 2 ≤ x.length) (q a k : ℕ) (n : b < a) :
      ¬ RootFull (kap x q a k) (Ychain b l) := not_full_of fun z e => by
    rcases kap_roots hx e with ⟨-, f⟩ | ⟨_, m, -, -, f⟩
    · exact absurd (Ychain_head f) (by omega)
    · exact Ychain_ne_neg _ _ _ f
  induction k generalizing x q a with
  | zero => exact fun h => root hx q a 0 n (cc_ax h)
  | succ k ih =>
    intro h
    rcases cc_and h with h | h | h
    · exact root hx q a (k+1) n h
    · refine not_full_of (fun z e => ?_) (cc_ax h)
      simp only [FPT.concl, axOp] at e
      split_ifs at e
      · have := Ychain_head (k := 0) (Option.some.inj e); omega
      · exact Ychain_ne_neg _ _ _ (Option.some.inj e).symm
    · exact ih (by simp; omega) (q+1) (a+1) (by omega) h

/-- In the first copy, the exchanged proof has only a weakening over `y₁`. -/
lemma upper_dead (hs : 2 ≤ s) {ι : Type} (f : (upper s (j₀ s) (i₀ s)).Wire → ι) :
    ¬ HasClq (upper s (j₀ s) (i₀ s)) f (2::yAddr s) (Yform s) [] := by
  change (FPT.and (2::yAddr s) (leaf s (j₀ s) (i₀ s))
    (kap (1::2::yAddr s) 4 (s+3) (s-2))).Wire → ι at f
  rintro ⟨g, K, e, k⟩
  obtain ⟨g₁, e₁⟩ : ∃ g₁, lax (kap (1::2::yAddr s) 4 (s+3) (s-2)) (f ∘ Sum.inr) (1::2::yAddr s) =
      some g₁ := Option.ne_none_iff_exists'.mp
        (mt (lax_none (kap_wf (by simp) _ _ _)).mp (by simp [kap_root]))
  have e₀ : lax (leaf s (j₀ s) (i₀ s)) (f ∘ Sum.inl) (0::2::yAddr s) = some empty := by
    simp [leaf, lax, addRoot, i₀]
  have e' : andV (Graph.fork true) (2::yAddr s) (lax (leaf s (j₀ s) (i₀ s)) (f ∘ Sum.inl))
      (lax (kap (1::2::yAddr s) 4 (s+3) (s-2)) (f ∘ Sum.inr)) = some g := by
    simpa [upper, lax, andOp] using e
  rw [andV, e₀, e₁] at e'
  cases e'
  rw [Yform_eq hs] at k
  obtain ⟨w, -, m⟩ := k.1 [false] trivial
  simp [fork, empty] at m

/-- In the second copy it has only a weakening over the other conjuncts. -/
lemma both_dead (hs : 2 ≤ s) {ι : Type} (f : (both s u v).Wire → ι) (h : Pair s u v) :
    ¬ HasClq (both s u v) f (3::yAddr s) (Yform s) [] := by
  change (FPT.and (3::yAddr s) (upper s u v)
    (.wk (1::3::yAddr s) (Ychain (s+3) (s-2)) .star)).Wire → ι at f
  rintro ⟨g, K, e, k⟩
  obtain ⟨g₁, e₁⟩ : ∃ g₁, lax (upper s u v) (f ∘ Sum.inl) (0::3::yAddr s) = some g₁ :=
    Option.ne_none_iff_exists'.mp (mt (lax_none (body_wf hs h).1.1).mp (by
      rw [upper_concl hs h]; simp [j₀]))
  have e₀ : lax (.wk (1::3::yAddr s) (Ychain (s+3) (s-2)) .star) (f ∘ Sum.inr) (1::3::yAddr s) =
      some empty := by simp [lax, addRoot]
  have e' : andV (Graph.fork true) (3::yAddr s) (lax (upper s u v) (f ∘ Sum.inl))
      (lax (.wk (1::3::yAddr s) (Ychain (s+3) (s-2)) .star) (f ∘ Sum.inr)) = some g := by
    simpa [both, lax, andOp] using e
  rw [andV, e₁, e₀] at e'
  cases e'
  rw [Yform_eq hs] at k
  obtain ⟨l, hl⟩ := (Ychain (s+3) (s-2)).exists_leaf
  obtain ⟨w, -, m⟩ := k.1 (true::l) hl
  simp [fork, empty] at m

lemma both_side {ι : Type} {f : (both s u v).Wire → ι} {F : Formula}
    (h : HasClq (both s u v) f (2::yAddr s) F []) :
    HasClq (upper s u v) (f ∘ Sum.inl) (2::yAddr s) F [] := by
  change (FPT.and (3::yAddr s) (upper s u v)
    (.wk (1::3::yAddr s) (Ychain (s+3) (s-2)) .star)).Wire → ι at f
  obtain ⟨g, K, e, k⟩ := h
  refine ⟨g, K, ?_, k⟩
  have e' : (lax (upper s u v) (f ∘ Sum.inl) (2::yAddr s)).or
      (lax (.wk (1::3::yAddr s) (Ychain (s+3) (s-2)) .star) (f ∘ Sum.inr) (2::yAddr s)) =
        some g := by
    rw [← andOp_of_ne (x := 3::yAddr s) (andV (Graph.fork true) (3::yAddr s)
      (lax (upper s u v) (f ∘ Sum.inl)) (lax (.wk (1::3::yAddr s) (Ychain (s+3) (s-2)) .star)
        (f ∘ Sum.inr))) _ _ (by simp) (by simp [yAddr]) (by simp [yAddr])]
    exact e
  have n : lax (.wk (1::3::yAddr s) (Ychain (s+3) (s-2)) .star) (f ∘ Sum.inr) (2::yAddr s) =
      none := by simp [lax, addRoot, yAddr]
  rwa [n, Option.or_none] at e'

theorem no_clique (hs : 2 ≤ s) : ¬ Clq s (σ' s) := by
  have wb := body_wf hs pair'
  have gb : FGood (body s (j₀ s) (i₀ s)) := by
    refine ⟨wb, ?_⟩
    rw [body_concl hs pair']
    intro y z hy hz yz
    obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp hy
    obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp hz
    rcases core_roots hA with ⟨rfl, -⟩ | ⟨n, m, rfl, h3, -⟩ <;>
      rcases core_roots hB with ⟨rfl, -⟩ | ⟨n', m', rfl, h3', -⟩
    · rfl
    · have := yz.length_le; have := yAddr_length s; simp at *; omega
    · exfalso
      have : ([n] : Addr) <:+ [0] := by
        rcases List.suffix_or_suffix_of_suffix yz (l₂ := [0])
          (by rw [yAddr]; exact List.suffix_append _ _) with a | a
        · exact a
        · have := a.eq_of_length rfl; exact this ▸ List.suffix_rfl
      have := (List.cons.inj (this.eq_of_length rfl)).1
      omega
    · exact yz.eq_of_length rfl
  have gc : FGood (both s (j₀ s) (i₀ s)) := gb.un
  have lits {t : FPT} (h : ∀ z H, t.concl z = some H → ∃ m b, H = .lit m b) :
      ¬ RootFull t (Yform s) := not_full_of fun z e => by
    obtain ⟨m, b, f⟩ := h z _ e
    rw [Yform_eq hs] at f; cases f
  -- the first copy
  have h₁ : ¬ Clq s (upper s (j₀ s) (i₀ s)) := by
    intro h
    rcases cc_and h with h | h | h
    · obtain ⟨z, e, k⟩ := h
      change (upper s (j₀ s) (i₀ s)).concl z = _ at e
      rw [upper_concl hs pair'] at e
      split_ifs at e with a b
      · subst a; exact upper_dead hs _ k
      · rw [Yform_eq hs] at e; cases e
      · obtain ⟨_, m, -, -, f⟩ := fan_some e
        rw [Yform_eq hs] at f; cases f
    · have l : ∀ z H, (leaf s (j₀ s) (i₀ s)).concl z = some H → ∃ m b, H = .lit m b := by
        intro z H e
        rw [leaf_concl pair'] at e
        split_ifs at e <;> cases e <;> exact ⟨_, _, rfl⟩
      rcases cc_wk h with h | h
      · exact lits l h
      · refine lits (fun z H e => ?_) (cc_ax h)
        simp only [FPT.concl, axOp] at e
        split_ifs at e <;> cases e <;> exact ⟨_, _, rfl⟩
    · exact no_kap (by simp) _ _ _ _ _ (by omega) h
  -- the second copy
  have h₂ : ¬ Clq s (both s (j₀ s) (i₀ s)) := by
    intro h
    rcases cc_and h with h | h | h
    · obtain ⟨z, e, k⟩ := h
      change (both s (j₀ s) (i₀ s)).concl z = _ at e
      rw [both_concl hs pair'] at e
      split_ifs at e with a b
      · subst a; exact both_dead hs _ pair' k
      · subst b; exact upper_dead hs _ (both_side k)
      · obtain ⟨_, m, -, -, f⟩ := fan_some e
        rw [Yform_eq hs] at f; cases f
    · exact h₁ h
    · rcases cc_wk h with h | h
      · refine not_full_of (fun z e => ?_) h
        simp only [FPT.concl, addRoot] at e
        split_ifs at e
        have := Ychain_head (Option.some.inj e); omega
      · obtain ⟨z, k⟩ := cc_star h
        exact not_full_star k
  -- the contraction
  have h₃ : ¬ Clq s (body s (j₀ s) (i₀ s)) := by
    intro h
    rcases cc_un h with h | h
    · obtain ⟨z, e, g, K, eg, k⟩ := h
      change (body s (j₀ s) (i₀ s)).concl z = _ at e
      rw [body_concl hs pair'] at e
      rcases core_roots e with ⟨rfl, -⟩ | ⟨_, m, -, -, f⟩
      · have some₂ : ∃ g₂, lax (both s (j₀ s) (i₀ s)) _root_.id (2::yAddr s) = some g₂ :=
          Option.ne_none_iff_exists'.mp (mt (lax_none gc.1).mp (by
            rw [both_concl hs pair']; simp))
        have some₃ : ∃ g₃, lax (both s (j₀ s) (i₀ s)) _root_.id (3::yAddr s) = some g₃ :=
          Option.ne_none_iff_exists'.mp (mt (lax_none gc.1).mp (by
            rw [both_concl hs pair']; simp))
        obtain ⟨g₂, e₂⟩ := some₂
        obtain ⟨g₃, e₃⟩ := some₃
        have eg' : (URule.ctr.graph (yAddr s) (lax (both s (j₀ s) (i₀ s)) _root_.id)) = some g :=
          (ite_eq_left rfl).symm.trans eg
        simp only [URule.graph] at eg'
        rw [e₂, e₃] at eg'
        cases eg'
        rcases clique_merge k (closedAt gc Function.injective_id e₂)
          (closedAt gc Function.injective_id e₃)
          (fun u a => sepAt gc Function.injective_id (by simp) e₂ e₃ a) with k | k
        · exact upper_dead hs _ (both_side ⟨g₂, K, e₂, k⟩)
        · exact both_dead hs _ pair' ⟨g₃, K, e₃, k⟩
      · rw [Yform_eq hs] at f; cases f
    · exact h₂ h
  -- the tower
  have h₄ (k : ℕ) (x : Addr) (c : ℕ) (r : List.replicate k 1 ++ x = yAddr s) :
      ¬ Clq s (rho x c k (body s (j₀ s) (i₀ s))) := by
    induction k generalizing x c with
    | zero => exact h₃
    | succ k ih =>
      intro h
      rcases cc_un h with h | h
      · refine not_full_of (fun z e => ?_) h
        change (rho x c (k+1) (body s (j₀ s) (i₀ s))).concl z = _ at e
        by_cases m : z = x
        · subst m
          simp only [rho, FPT.concl, unOp, URule.fseq, ite_true] at e
          obtain ⟨B, -, f⟩ := Option.map_eq_some_iff.mp e
          rw [Yform_eq hs] at f; cases f
        rcases rho_roots e with a | ⟨e, n⟩
        · exact m a
        rw [body_concl hs pair'] at e
        rcases core_roots e with ⟨rfl, -⟩ | ⟨_, m', -, -, f⟩
        · exact n r.symm
        · rw [Yform_eq hs] at f; cases f
      · exact ih _ _ (by rwa [← replicate_cons]) h
  -- the dead conjunction
  intro h
  have e := concl_eq' hs
  rw [σ'_eq] at h e
  rcases cc_and h with h | h | h
  · refine not_full_of (fun z k => ?_) h
    change (Raw.dead true [0] (.lit 1 false) RawWidth.side (hole s (j₀ s) (i₀ s))).concl z = _ at k
    rw [e] at k
    rcases sigmaY_cases k with ⟨-, f⟩ | ⟨m, b, f⟩
    · rw [Yform_eq hs] at f
      simp at f
    · rw [Yform_eq hs] at f; cases f
  · rcases cc_wk h with h | h
    · refine lits (fun z H e => ?_) h
      simp only [RawWidth.side, FPT.concl, addRoot, axOp] at e
      split_ifs at e <;> cases e <;> exact ⟨_, _, rfl⟩
    · refine lits (fun z H e => ?_) (cc_ax h)
      simp only [FPT.concl, axOp] at e
      split_ifs at e <;> cases e <;> exact ⟨_, _, rfl⟩
  · exact h₄ s [1,0] 2 (yAddr_eq s).symm h

/-- **H2. The raw transposition at every width.** For every `s ≥ 2` one sound raw move,
an instance of `Raw.single_sound`, joins two proofs of `Σ^Y_s` without marks and changes `Clq`. -/
theorem width (hs : 2 ≤ s) : FProves (σ s) (SigmaY s) ∧ FProves (σ' s) (SigmaY s) ∧
    (σ s).MarkFree ∧ (σ' s).MarkFree ∧ Iso (σ s) (σ' s) ∧ Clq s (σ s) ∧ ¬ Clq s (σ' s) :=
  ⟨⟨(good hs).1, concl_eq hs, concl_eq hs ▸ (good hs).2⟩,
    ⟨(good' hs).1, concl_eq' hs, concl_eq' hs ▸ (good' hs).2⟩, markFree _ _,
    by rw [σ'_eq]; exact markFree _ _, iso hs, clique hs, no_clique hs⟩

end RawWidths

end PWS.LKStar.Weak.Full
