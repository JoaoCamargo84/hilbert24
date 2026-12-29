import ProofsWithoutSyntax.LKStarG9Syntax
import ProofsWithoutSyntax.LKStarG9RawKill

/-! # G9a and G9b: an explicit finite family without the empty proof

`linear` is a list of 40 schemes. Each is `Linear` and `StarFree` and has at most four
rules on each side and at most one explicit occurrence in a hole. `linear_presents`: with
the 24 rotation families they present equality of combinatorial proofs, and `∗` occurs
nowhere on the paths. This refutes Conjecture E∗ (`conjecture_e_star_false`) and answers
Question Q1 (`question_q1`), since linear schemes are bounded excision schemes.

`deleteS` is the move that deletes a branch with a single conclusion. It is sound and in
the class `Deletion`, and it is not `Linear`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked (MPT MGood MProves Copies dropCopy FRule)

/-- The address variable `i`. -/
abbrev v (i : ℕ) : ATm := ⟨[], i⟩
/-- The input `d` of the address variable `i`. -/
abbrev c (d i : ℕ) : ATm := ⟨[d], i⟩

/-- Holes with a context variable and no explicit occurrence that matters. Occurrences
used by a rule of the frame are present because the instance is well formed. -/
abbrev free : ℕ → HoleSeq := fun _ => ⟨[], true⟩
/-- Hole `i` has the explicit occurrence `a : B` with `B` the variable 2. -/
abbrev withOcc (i : ℕ) (a : ATm) : ℕ → HoleSeq := fun j => ⟨if j = i then [(a, .var 2)] else [], true⟩

def s_o2a : Schema :=
  ⟨.un .ctr (v 0) (.wk (c 2 0) (.var 0) (.hole 0 [])),
    .hole 0 [.cone (c 3 0) (v 0)],
    [], free⟩
def s_o2b : Schema :=
  ⟨.un .ctr (v 0) (.wk (c 3 0) (.var 0) (.hole 0 [])),
    .hole 0 [.cone (c 2 0) (v 0)],
    [], free⟩
def s_ww : Schema :=
  ⟨.wk (v 1) (.var 1) (.wk (v 0) (.var 0) (.hole 0 [])),
    .wk (v 0) (.var 0) (.wk (v 1) (.var 1) (.hole 0 [])),
    [], free⟩
def s_wun_or0 : Schema :=
  ⟨.un (.or₀ (.var 1)) (v 0) (.wk (v 1) (.var 0) (.hole 0 [])),
    .wk (v 1) (.var 0) (.un (.or₀ (.var 1)) (v 0) (.hole 0 [])),
    [.ne (v 1) (c 0 0)], free⟩
def s_wun_or1 : Schema :=
  ⟨.un (.or₁ (.var 1)) (v 0) (.wk (v 1) (.var 0) (.hole 0 [])),
    .wk (v 1) (.var 0) (.un (.or₁ (.var 1)) (v 0) (.hole 0 [])),
    [.ne (v 1) (c 1 0)], free⟩
def s_wun_or2 : Schema :=
  ⟨.un .or₂ (v 0) (.wk (v 1) (.var 0) (.hole 0 [])),
    .wk (v 1) (.var 0) (.un .or₂ (v 0) (.hole 0 [])),
    [.ne (v 1) (c 0 0), .ne (v 1) (c 1 0)], free⟩
def s_wun_ctr : Schema :=
  ⟨.un .ctr (v 0) (.wk (v 1) (.var 0) (.hole 0 [])),
    .wk (v 1) (.var 0) (.un .ctr (v 0) (.hole 0 [])),
    [.ne (v 1) (c 2 0), .ne (v 1) (c 3 0)], free⟩
def s_wmixL : Schema :=
  ⟨.mix (.wk (v 0) (.var 0) (.hole 0 [])) (.hole 1 []),
    .wk (v 0) (.var 0) (.mix (.hole 0 []) (.hole 1 [])),
    [], free⟩
def s_wmixR : Schema :=
  ⟨.mix (.hole 0 []) (.wk (v 0) (.var 0) (.hole 1 [])),
    .wk (v 0) (.var 0) (.mix (.hole 0 []) (.hole 1 [])),
    [], free⟩
def s_wandL : Schema :=
  ⟨.and (v 0) (.wk (v 1) (.var 0) (.hole 0 [])) (.hole 1 []),
    .wk (v 1) (.var 0) (.and (v 0) (.hole 0 []) (.hole 1 [])),
    [.ne (v 1) (c 0 0)], free⟩
def s_wandR : Schema :=
  ⟨.and (v 0) (.hole 0 []) (.wk (v 1) (.var 0) (.hole 1 [])),
    .wk (v 1) (.var 0) (.and (v 0) (.hole 0 []) (.hole 1 [])),
    [.ne (v 1) (c 1 0)], free⟩
def s_o4 : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])) (.wk (c 1 0) (.var 1) (.hole 1 [])),
    .wk (v 0) (.conj (.var 0) (.var 1)) (.mix (.hole 0 []) (.hole 1 [])),
    [], free⟩
def s_o3a : Schema :=
  ⟨.un .or₂ (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])),
    .un (.or₁ (.var 0)) (v 0) (.hole 0 []),
    [], free⟩
def s_o3b : Schema :=
  ⟨.un .or₂ (v 0) (.wk (c 1 0) (.var 0) (.hole 0 [])),
    .un (.or₀ (.var 0)) (v 0) (.hole 0 []),
    [], free⟩
def s_o3c : Schema :=
  ⟨.un (.or₀ (.var 1)) (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])),
    .wk (v 0) (.disj (.var 0) (.var 1)) (.hole 0 []),
    [], free⟩
def s_o3d : Schema :=
  ⟨.un (.or₁ (.var 0)) (v 0) (.wk (c 1 0) (.var 1) (.hole 0 [])),
    .wk (v 0) (.disj (.var 0) (.var 1)) (.hole 0 []),
    [], free⟩
def s_m2un_or0 : Schema :=
  ⟨.mark (v 0) (.un (.or₀ (.var 1)) (v 0) (.hole 0 [])),
    .un (.or₀ (.var 1)) (v 0) (.mark (c 0 0) (.hole 0 [])),
    [], free⟩
def s_m2un_or1 : Schema :=
  ⟨.mark (v 0) (.un (.or₁ (.var 1)) (v 0) (.hole 0 [])),
    .un (.or₁ (.var 1)) (v 0) (.mark (c 1 0) (.hole 0 [])),
    [], free⟩
def s_m2un_or2 : Schema :=
  ⟨.mark (v 0) (.un .or₂ (v 0) (.hole 0 [])),
    .un .or₂ (v 0) (.mark (c 0 0) (.mark (c 1 0) (.hole 0 []))),
    [], free⟩
def s_m2un_ctr : Schema :=
  ⟨.mark (v 0) (.un .ctr (v 0) (.hole 0 [])),
    .un .ctr (v 0) (.mark (c 2 0) (.mark (c 3 0) (.hole 0 []))),
    [], free⟩
def s_m2side_or0 : Schema :=
  ⟨.mark (v 1) (.un (.or₀ (.var 1)) (v 0) (.hole 0 [])),
    .un (.or₀ (.var 1)) (v 0) (.mark (v 1) (.hole 0 [])),
    [.ne (v 1) (v 0)], free⟩
def s_m2side_or1 : Schema :=
  ⟨.mark (v 1) (.un (.or₁ (.var 1)) (v 0) (.hole 0 [])),
    .un (.or₁ (.var 1)) (v 0) (.mark (v 1) (.hole 0 [])),
    [.ne (v 1) (v 0)], free⟩
def s_m2side_or2 : Schema :=
  ⟨.mark (v 1) (.un .or₂ (v 0) (.hole 0 [])),
    .un .or₂ (v 0) (.mark (v 1) (.hole 0 [])),
    [.ne (v 1) (v 0)], free⟩
def s_m2side_ctr : Schema :=
  ⟨.mark (v 1) (.un .ctr (v 0) (.hole 0 [])),
    .un .ctr (v 0) (.mark (v 1) (.hole 0 [])),
    [.ne (v 1) (v 0)], free⟩
def s_m2wk : Schema :=
  ⟨.mark (v 1) (.wk (v 0) (.var 0) (.hole 0 [])),
    .wk (v 0) (.var 0) (.mark (v 1) (.hole 0 [])),
    [.ne (v 1) (v 0)], free⟩
def s_m2and : Schema :=
  ⟨.mark (v 0) (.and (v 0) (.hole 0 []) (.hole 1 [])),
    .and (v 0) (.mark (c 0 0) (.hole 0 [])) (.mark (c 1 0) (.hole 1 [])),
    [], free⟩
def s_m2mixL : Schema :=
  ⟨.mark (v 1) (.mix (.hole 0 []) (.hole 1 [])),
    .mix (.mark (v 1) (.hole 0 [])) (.hole 1 []),
    [], withOcc 0 (v 1)⟩
def s_m2mixR : Schema :=
  ⟨.mark (v 1) (.mix (.hole 0 []) (.hole 1 [])),
    .mix (.hole 0 []) (.mark (v 1) (.hole 1 [])),
    [], withOcc 1 (v 1)⟩
def s_m2andL : Schema :=
  ⟨.mark (v 1) (.and (v 0) (.hole 0 []) (.hole 1 [])),
    .and (v 0) (.mark (v 1) (.hole 0 [])) (.hole 1 []),
    [.ne (v 1) (c 0 0)], withOcc 0 (v 1)⟩
def s_m2andR : Schema :=
  ⟨.mark (v 1) (.and (v 0) (.hole 0 []) (.hole 1 [])),
    .and (v 0) (.hole 0 []) (.mark (v 1) (.hole 1 [])),
    [.ne (v 1) (c 1 0)], withOcc 1 (v 1)⟩
def s_m2comm : Schema :=
  ⟨.mark (v 1) (.mark (v 0) (.hole 0 [])),
    .mark (v 0) (.mark (v 1) (.hole 0 [])),
    [], free⟩
def s_m2idem : Schema :=
  ⟨.mark (v 0) (.mark (v 0) (.hole 0 [])),
    .mark (v 0) (.hole 0 []),
    [], free⟩
def s_m3 : Schema :=
  ⟨.mark (v 0) (.wk (v 0) (.var 0) (.hole 0 [])),
    .wk (v 0) (.var 0) (.hole 0 []),
    [], free⟩
def s_m1R : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])) (.hole 1 []),
    .and (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])) (.mark (c 1 0) (.hole 1 [])),
    [], free⟩
def s_m1L : Schema :=
  ⟨.and (v 0) (.hole 0 []) (.wk (c 1 0) (.var 0) (.hole 1 [])),
    .and (v 0) (.mark (c 0 0) (.hole 0 [])) (.wk (c 1 0) (.var 0) (.hole 1 [])),
    [], free⟩
def s_flip : Schema :=
  ⟨.mark (v 1) (.ax (v 0) (v 1) 0),
    .mark (v 0) (.ax (v 0) (v 1) 0),
    [], free⟩
def s_exch : Schema :=
  ⟨.wk (v 0) (.lit 0 false) (.wk (v 1) (.lit 0 true) (.mark (v 2) (.ax (v 2) (v 3) 1))),
    .wk (v 2) (.lit 1 false) (.wk (v 3) (.lit 1 true) (.mark (v 0) (.ax (v 0) (v 1) 0))),
    [], free⟩
def s_absorb : Schema :=
  ⟨.mix (.mark (v 0) (.ax (v 0) (v 1) 0)) (.hole 0 []),
    .wk (v 0) (.lit 0 false) (.wk (v 1) (.lit 0 true) (.hole 0 [])),
    [], free⟩
def s_m6R : Schema :=
  ⟨.and (v 0) (.mark (c 0 0) (.hole 0 [])) (.hole 1 []),
    .and (v 0) (.mark (c 0 0) (.hole 0 [])) (.mark (c 1 0) (.hole 1 [])),
    [], free⟩
def s_m6L : Schema :=
  ⟨.and (v 0) (.hole 0 []) (.mark (c 1 0) (.hole 1 [])),
    .and (v 0) (.mark (c 0 0) (.hole 0 [])) (.mark (c 1 0) (.hole 1 [])),
    [], free⟩

/-- The family. -/
def linear : List Schema :=
  [s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr, s_wmixL,
    s_wmixR, s_wandL, s_wandR, s_o4, s_o3a, s_o3b, s_o3c, s_o3d,
    s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr, s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr,
    s_m2wk, s_m2and, s_m2mixL, s_m2mixR, s_m2andL, s_m2andR, s_m2comm, s_m2idem,
    s_m3, s_m1R, s_m1L, s_flip, s_exch, s_absorb, s_m6R, s_m6L]

/-! ## The classes -/

theorem linear_length : linear.length = 40 := rfl

theorem linear_linear : ∀ S ∈ linear, S.Linear := by
  simp only [linear, List.forall_mem_cons, List.forall_mem_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;>
    (refine ⟨⟨by decide, by decide, by decide, ?_⟩, by decide, by decide⟩
     intro h m e i
     simp [Frame.holes, s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr, s_wmixL, s_wmixR, s_wandL, s_wandR, s_o4, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr, s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2mixL, s_m2mixR, s_m2andL, s_m2andR, s_m2comm, s_m2idem, s_m3, s_m1R, s_m1L, s_flip, s_exch, s_absorb, s_m6R, s_m6L] at m
     try (rcases m with rfl | rfl)
     all_goals simp_all)

theorem linear_starFree : ∀ S ∈ linear, S.StarFree := by
  simp only [linear, List.forall_mem_cons, List.forall_mem_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;> simp [Schema.StarFree, Frame.StarFree, s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr, s_wmixL, s_wmixR, s_wandL, s_wandR, s_o4, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr, s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2mixL, s_m2mixR, s_m2andL, s_m2andR, s_m2comm, s_m2idem, s_m3, s_m1R, s_m1L, s_flip, s_exch, s_absorb, s_m6R, s_m6L]

theorem linear_bounded : ∀ S ∈ linear, S.Bounded 4 := by
  simp only [linear, List.forall_mem_cons, List.forall_mem_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;>
    (refine ⟨by decide, by decide, fun i => ?_⟩
     simp only [s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr, s_wmixL, s_wmixR, s_wandL, s_wandR, s_o4, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr, s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2mixL, s_m2mixR, s_m2andL, s_m2andR, s_m2comm, s_m2idem, s_m3, s_m1R, s_m1L, s_flip, s_exch, s_absorb, s_m6R, s_m6L]
     first | exact Nat.zero_le _ | (split <;> simp))

/-! ## Every application is a rule of `FRule` -/

variable {V : Val} {θ : ℕ → MPT}

lemma live {S : Schema} (h : S.Legal V θ) (i : ℕ) (m : i ∈ S.lhs.uses) {a : ATm}
    (e : (a, .var 2) ∈ (S.holes i).explicit := by simp [s_m2mixL, s_m2mixR, s_m2andL, s_m2andR]) :
    (θ i).concl (a.at V) ≠ none := by
  rw [((h.2 i m).1 _ e)]; simp

theorem linear_rule : ∀ S ∈ linear, ∀ (V : Val) (θ : ℕ → MPT), S.Legal V θ →
    FRule (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  simp only [linear, List.forall_mem_cons, List.forall_mem_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;> intro V θ h
  · exact .o2 (.inl ⟨rfl, rfl⟩) -- o2a
  · exact .o2 (.inr ⟨rfl, rfl⟩) -- o2b
  · exact .ww -- ww
  · exact .wun fun i => h.1 _ (.head _) (List.mem_singleton.mp i) -- wun_or0
  · exact .wun fun i => h.1 _ (.head _) (List.mem_singleton.mp i) -- wun_or1
  · exact .wun fun i => (List.mem_cons.mp i).elim (h.1 _ (.head _)) fun i => h.1 _ (.tail _ (.head _)) (List.mem_singleton.mp i) -- wun_or2
  · exact .wun fun i => (List.mem_cons.mp i).elim (h.1 _ (.head _)) fun i => h.1 _ (.tail _ (.head _)) (List.mem_singleton.mp i) -- wun_ctr
  · exact .wmixL -- wmixL
  · exact .wmixR -- wmixR
  · exact .wandL (h.1 _ (List.mem_singleton.mpr rfl)) -- wandL
  · exact .wandR (h.1 _ (List.mem_singleton.mpr rfl)) -- wandR
  · exact .o4 -- o4
  · exact .o3a -- o3a
  · exact .o3b -- o3b
  · exact .o3c -- o3c
  · exact .o3d -- o3d
  · exact .m2un -- m2un_or0
  · exact .m2un -- m2un_or1
  · exact .m2un -- m2un_or2
  · exact .m2un -- m2un_ctr
  · exact .m2side (h.1 _ (List.mem_singleton.mpr rfl)) -- m2side_or0
  · exact .m2side (h.1 _ (List.mem_singleton.mpr rfl)) -- m2side_or1
  · exact .m2side (h.1 _ (List.mem_singleton.mpr rfl)) -- m2side_or2
  · exact .m2side (h.1 _ (List.mem_singleton.mpr rfl)) -- m2side_ctr
  · exact .m2wk (h.1 _ (List.mem_singleton.mpr rfl)) -- m2wk
  · exact .m2and -- m2and
  · exact .m2mixL (live h 0 (by decide)) -- m2mixL
  · exact .m2mixR (live h 1 (by decide)) -- m2mixR
  · exact .m2andL (live h 0 (by decide)) (h.1 _ (List.mem_singleton.mpr rfl)) -- m2andL
  · exact .m2andR (live h 1 (by decide)) (h.1 _ (List.mem_singleton.mpr rfl)) -- m2andR
  · exact .m2comm -- m2comm
  · exact .m2idem -- m2idem
  · exact .m3 -- m3
  · exact .m1R -- m1R
  · exact .m1L -- m1L
  · exact .flip -- flip
  · exact .exch -- exch
  · exact .absorb -- absorb
  · exact .m6R -- m6R
  · exact .m6L -- m6L

/-! ## Every rule of `FRule` is an application -/

def mk (xs : List Addr) (As : List Formula) (ns : List ℕ) : Val :=
  ⟨fun i => xs.getD i [], fun i => As.getD i (.lit 0 false), fun i => ns.getD i 0⟩

def fil (ts : List MPT) : ℕ → MPT := fun i => ts.getD i .star

lemma fits_free {Γ : ASeq} : HoleSeq.Fits V ⟨[], true⟩ Γ :=
  ⟨fun _ m => (nomatch m), fun k => nomatch k⟩

lemma fits_occ {i j : ℕ} {a : ATm} {Γ : ASeq} (h : j = i → Γ (a.at V) = some (V.form 2)) :
    (withOcc i a j).Fits V Γ := by
  refine ⟨fun e m => ?_, fun k => nomatch k⟩
  simp only [withOcc] at m
  split_ifs at m with q
  · obtain rfl := List.mem_singleton.mp m; exact h q
  · cases m

variable {p q : MPT}

lemma root_of {S : Schema} (V : Val) (θ : ℕ → MPT) (m : S ∈ linear) (k : S.Legal V θ)
    (g : MGood (S.lhs.fill V θ)) : ∃ T ∈ linear, T.Root (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  have l := (linear_rule S m V θ k).law g
  exact ⟨S, m, V, θ, k, rfl, rfl, g, ⟨l.1, by rw [l.2.1]; exact g.2⟩, l.2.1.symm⟩

theorem rule_root (m : FRule p q) (h : MGood p) : ∃ S ∈ linear, S.Root p q := by
  cases m with
  | @o2 x A p d e b =>
    rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact root_of (S := s_o2a) (mk [x] [A] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
    · exact root_of (S := s_o2b) (mk [x] [A] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @ww x y A B p => exact root_of (S := s_ww) (mk [x, y] [A, B] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @wun x y A r p b =>
    cases r with
    | or₀ B => exact root_of (S := s_wun_or0) (mk [x, y] [A, B] []) (fil [p]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact fun e => b (List.mem_singleton.mpr e), fun _ _ => fits_free⟩ h
    | or₁ B => exact root_of (S := s_wun_or1) (mk [x, y] [A, B] []) (fil [p]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact fun e => b (List.mem_singleton.mpr e), fun _ _ => fits_free⟩ h
    | or₂ => exact root_of (S := s_wun_or2) (mk [x, y] [A] []) (fil [p]) (by simp [linear]) ⟨fun _ k => by
        rcases List.mem_cons.mp k with rfl | k
        · exact fun e => b (List.mem_cons.mpr (.inl e))
        · obtain rfl := List.mem_singleton.mp k
          exact fun e => b (List.mem_cons_of_mem _ (List.mem_singleton.mpr e)), fun _ _ => fits_free⟩ h
    | ctr => exact root_of (S := s_wun_ctr) (mk [x, y] [A] []) (fil [p]) (by simp [linear]) ⟨fun _ k => by
        rcases List.mem_cons.mp k with rfl | k
        · exact fun e => b (List.mem_cons.mpr (.inl e))
        · obtain rfl := List.mem_singleton.mp k
          exact fun e => b (List.mem_cons_of_mem _ (List.mem_singleton.mpr e)), fun _ _ => fits_free⟩ h
  | @wmixL x A p q => exact root_of (S := s_wmixL) (mk [x] [A] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @wmixR x A p q => exact root_of (S := s_wmixR) (mk [x] [A] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @wandL x y A p q b => exact root_of (S := s_wandL) (mk [x, y] [A] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact b, fun _ _ => fits_free⟩ h
  | @wandR x y A p q b => exact root_of (S := s_wandR) (mk [x, y] [A] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact b, fun _ _ => fits_free⟩ h
  | @o4 x A B p q => exact root_of (S := s_o4) (mk [x] [A, B] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @o3a x A p => exact root_of (S := s_o3a) (mk [x] [A] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @o3b x A p => exact root_of (S := s_o3b) (mk [x] [A] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @o3c x A B p => exact root_of (S := s_o3c) (mk [x] [A, B] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @o3d x A B p => exact root_of (S := s_o3d) (mk [x] [A, B] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m2un x r p =>
    cases r with
    | or₀ B => exact root_of (S := s_m2un_or0) (mk [x] [B, B] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
    | or₁ B => exact root_of (S := s_m2un_or1) (mk [x] [B, B] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
    | or₂ => exact root_of (S := s_m2un_or2) (mk [x] [] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
    | ctr => exact root_of (S := s_m2un_ctr) (mk [x] [] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m2side x y r p n =>
    cases r with
    | or₀ B => exact root_of (S := s_m2side_or0) (mk [x, y] [B, B] []) (fil [p]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
    | or₁ B => exact root_of (S := s_m2side_or1) (mk [x, y] [B, B] []) (fil [p]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
    | or₂ => exact root_of (S := s_m2side_or2) (mk [x, y] [] []) (fil [p]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
    | ctr => exact root_of (S := s_m2side_ctr) (mk [x, y] [] []) (fil [p]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
  | @m2wk x y A p n => exact root_of (S := s_m2wk) (mk [x, y] [A] []) (fil [p]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
  | @m2and x p q => exact root_of (S := s_m2and) (mk [x] [] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m2mixL y p q a =>
    obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_of (S := s_m2mixL) (mk [[], y] [F, F, F] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m2mixR y p q a =>
    obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_of (S := s_m2mixR) (mk [[], y] [F, F, F] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m2andL x y p q a n =>
    obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_of (S := s_m2andL) (mk [x, y] [F, F, F] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m2andR x y p q a n =>
    obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_of (S := s_m2andR) (mk [x, y] [F, F, F] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m2comm x y p => exact root_of (S := s_m2comm) (mk [x, y] [] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m2idem x p => exact root_of (S := s_m2idem) (mk [x] [] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m3 x A p => exact root_of (S := s_m3) (mk [x] [A] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m1R x A p q => exact root_of (S := s_m1R) (mk [x] [A] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m1L x B p q => exact root_of (S := s_m1L) (mk [x] [B] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @flip x y n => exact root_of (S := s_flip) (mk [x, y] [] [n]) (fil []) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @exch a b x y m n => exact root_of (S := s_exch) (mk [a, b, x, y] [] [m, n]) (fil []) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @absorb x y n p => exact root_of (S := s_absorb) (mk [x, y] [] [n]) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m6R x p q => exact root_of (S := s_m6R) (mk [x] [] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m6L x p q => exact root_of (S := s_m6L) (mk [x] [] []) (fil [p, q]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h

/-! ## The presentation -/

lemma step_edge (m : Weak.Marked.FStep p q) : MGood p → Edge linear p q := by
  induction m with
  | rule m h =>
    intro _
    obtain ⟨S, k, m⟩ := rule_root m h
    exact .scheme k ⟨.hole, _, _, m, rfl, rfl⟩
  | perm m => exact fun _ => .perm .hole m
  | ctx C _ ih =>
    intro h
    cases ih (Weak.Marked.Context.good h) with
    | scheme k m =>
      obtain ⟨D, l, r, m, rfl, rfl⟩ := m
      refine .scheme k ⟨Weak.Marked.Raw.comp C D, l, r, m, ?_, ?_⟩ <;>
        exact (Weak.Marked.Raw.plug_comp _ _ _).symm
    | perm D m =>
      rw [← Weak.Marked.Raw.plug_comp, ← Weak.Marked.Raw.plug_comp]; exact .perm _ m

/-- An edge of the family is a step of `FStep`. -/
lemma edge_step (m : Edge linear p q) : Weak.Marked.FStep p q := by
  cases m with
  | scheme k m =>
    obtain ⟨C, _, _, ⟨V, θ, l, rfl, rfl, g, -, -⟩, rfl, rfl⟩ := m
    exact .ctx C (.rule (linear_rule _ k V θ l) g)
  | perm C m => exact .ctx C (.perm m)

/-- Each scheme is sound, for the marked semantics with forced erasures. -/
theorem linear_sound : ∀ S ∈ linear, S.Sound := by
  rintro S k _ _ ⟨V, θ, l, rfl, rfl, g, -, -⟩
  exact ((linear_rule S k V θ l).law g).2.2

/-- **G9a.** The finite family presents equality of combinatorial proofs without `∗`. -/
theorem linear_presents : Presents linear := by
  intro Γ p q hp hq
  rw [Weak.Marked.Free.star_free_complete hp hq]
  have map {e e' : MPT → MPT → Prop} (f : ∀ a b, MGood a → e a b → e' a b) {a b : MPT}
      (k : MixFree.PathIn (Weak.Marked.Free.FreeVertex Γ) e a b) :
      MixFree.PathIn (Weak.Marked.Free.FreeVertex Γ) e' a b := by
    obtain ⟨ha, hb, k⟩ := k
    refine ⟨ha, hb, ?_⟩
    generalize (⟨a, ha⟩ : Subtype (Weak.Marked.Free.FreeVertex Γ)) = x at k
    generalize (⟨b, hb⟩ : Subtype (Weak.Marked.Free.FreeVertex Γ)) = y at k
    induction k with
    | rel a b m => exact .rel _ _ (f _ _ a.2.1.good m)
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  exact ⟨map fun _ _ g m => step_edge m g, map fun _ _ _ m => edge_step m⟩

/-- **Conjecture E∗ is false**: a finite family of sound linear schemes without `∗`
presents equality of combinatorial proofs. -/
theorem conjecture_e_star_false :
    ∃ 𝓜 : List Schema, (∀ S ∈ 𝓜, S.Linear ∧ S.StarFree ∧ S.Sound ∧ S.Bounded 4) ∧ Presents 𝓜 :=
  ⟨linear, fun S k => ⟨linear_linear S k, linear_starFree S k, linear_sound S k,
    linear_bounded S k⟩, linear_presents⟩

/-- The answer for schemes that may omit a hole without a context variable. -/
theorem deletion_presents :
    ∃ 𝓜 : List Schema, (∀ S ∈ 𝓜, S.Deletion ∧ S.StarFree ∧ S.Sound ∧ S.Bounded 4) ∧ Presents 𝓜 :=
  ⟨linear, fun S k => ⟨(linear_linear S k).deletion, linear_starFree S k, linear_sound S k,
    linear_bounded S k⟩, linear_presents⟩

/-- **Question Q1 has a positive answer**: marks and bounded excision suffice without `∗`. -/
theorem question_q1 :
    ∃ 𝓜 : List Schema, (∀ S ∈ 𝓜, S.Excision ∧ S.StarFree ∧ S.Sound ∧ S.Bounded 4) ∧ Presents 𝓜 :=
  ⟨linear, fun S k => ⟨(linear_linear S k).deletion.excision, linear_starFree S k,
    linear_sound S k, linear_bounded S k⟩, linear_presents⟩

end PWS.LKStar.Syn
