import ProofsWithoutSyntax.LKStarG11TopMFCanon

/-! # A finite linear family without `∗` when `⊤` can be contracted

`linear` has the 40 schemes of G9a and three for a marked truth axiom. `mixless` adds the
three schemes of G10 for conjunctions with both principal inputs weakened, and one that absorbs a
dead truth axiom there. `wide_answer` answers the question left open by G10. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Syn

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Marked (MPT MGood MProves Copies dropCopy mMixes)
open PWS.LKStar.Units.Structural.Weak.Marked.Free (FRule)
open PWS.LKStar.Units.Structural.Weak.Marked.FreeMF (GStep Walk)

namespace Top

open PWS.LKStar.Units.Structural.Weak.Marked (Context) in
def comp : Context → Context → Context
  | .hole, D => D
  | .wk x A C, D => .wk x A (comp C D)
  | .un r x C, D => .un r x (comp C D)
  | .andL x C q, D => .andL x (comp C D) q
  | .andR x p C, D => .andR x p (comp C D)
  | .mixL C q, D => .mixL (comp C D) q
  | .mixR p C, D => .mixR p (comp C D)
  | .mark x C, D => .mark x (comp C D)

open PWS.LKStar.Units.Structural.Weak.Marked (Context) in
lemma plug_comp (C D : Context) (t : MPT) : (comp C D).plug t = C.plug (D.plug t) := by
  induction C <;> simp_all [comp, Context.plug]

end Top

variable {p q : MPT}

lemma Edge.mono {𝓜 𝓝 : List Schema} (h : 𝓜 ⊆ 𝓝) (m : Edge 𝓜 p q) : Edge 𝓝 p q := by
  cases m with
  | scheme k m => exact .scheme (h k) m
  | perm C m => exact .perm C m

open Top in
lemma Edge.context {𝓜 : List Schema} (C : Weak.Marked.Context) (m : Edge 𝓜 p q) :
    Edge 𝓜 (C.plug p) (C.plug q) := by
  cases m with
  | scheme k m =>
    obtain ⟨D,l,r,m,rfl,rfl⟩ := m
    refine .scheme k ⟨comp C D,l,r,m,?_,?_⟩ <;>
      exact (plug_comp _ _ _).symm
  | perm D m =>
    rw [← plug_comp,← plug_comp]; exact .perm _ m


namespace Top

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

def s_exchT : Schema :=
  ⟨.wk (v 0) .top (.mark (v 1) (.ax (v 1) (v 2) 0)),
    .wk (v 1) (.lit 0 false) (.wk (v 2) (.lit 0 true) (.mark (v 0) (.one (v 0)))),
    [], free⟩
def s_exchTT : Schema :=
  ⟨.wk (v 0) .top (.mark (v 1) (.one (v 1))),
    .wk (v 1) .top (.mark (v 0) (.one (v 0))),
    [], free⟩
def s_absorbT : Schema :=
  ⟨.mix (.mark (v 0) (.one (v 0))) (.hole 0 []),
    .wk (v 0) .top (.hole 0 []),
    [], free⟩

/-- The family. -/
def linear : List Schema :=
  [s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr, s_wmixL,
    s_wmixR, s_wandL, s_wandR, s_o4, s_o3a, s_o3b, s_o3c, s_o3d,
    s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr, s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr,
    s_m2wk, s_m2and, s_m2mixL, s_m2mixR, s_m2andL, s_m2andR, s_m2comm, s_m2idem,
    s_m3, s_m1R, s_m1L, s_flip, s_exch, s_absorb, s_m6R, s_m6L, s_exchT, s_exchTT, s_absorbT]

/-! ## The classes -/

theorem linear_length : linear.length = 43 := rfl

theorem linear_linear : ∀ S ∈ linear, S.Linear := by
  simp only [linear, List.forall_mem_cons, List.forall_mem_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;>
    (refine ⟨⟨by decide, by decide, by decide, ?_⟩, by decide, by decide⟩
     intro h m e i
     simp [Frame.holes, s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr, s_wmixL, s_wmixR, s_wandL, s_wandR, s_o4, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr, s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2mixL, s_m2mixR, s_m2andL, s_m2andR, s_m2comm, s_m2idem, s_m3, s_m1R, s_m1L, s_flip, s_exch, s_absorb, s_m6R, s_m6L, s_exchT, s_exchTT, s_absorbT] at m
     try (rcases m with rfl | rfl)
     all_goals simp_all)

theorem linear_starFree : ∀ S ∈ linear, S.StarFree := by
  simp only [linear, List.forall_mem_cons, List.forall_mem_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;> simp [Schema.StarFree, Frame.StarFree, s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr, s_wmixL, s_wmixR, s_wandL, s_wandR, s_o4, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr, s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2mixL, s_m2mixR, s_m2andL, s_m2andR, s_m2comm, s_m2idem, s_m3, s_m1R, s_m1L, s_flip, s_exch, s_absorb, s_m6R, s_m6L, s_exchT, s_exchTT, s_absorbT]

theorem linear_bounded : ∀ S ∈ linear, S.Bounded 4 := by
  simp only [linear, List.forall_mem_cons, List.forall_mem_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;>
    (refine ⟨by decide, by decide, fun i => ?_⟩
     simp only [s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr, s_wmixL, s_wmixR, s_wandL, s_wandR, s_o4, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr, s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2mixL, s_m2mixR, s_m2andL, s_m2andR, s_m2comm, s_m2idem, s_m3, s_m1R, s_m1L, s_flip, s_exch, s_absorb, s_m6R, s_m6L, s_exchT, s_exchTT, s_absorbT]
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ k => nomatch k⟩ <;> intro V θ h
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
  · exact .exchT -- exchT
  · exact .exchTT -- exchTT
  · exact .absorbT -- absorbT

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
  | @exchT a x y n => exact root_of (S := s_exchT) (mk [a, x, y] [] [n]) (fil []) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @exchTT a b => exact root_of (S := s_exchTT) (mk [a, b] [] []) (fil []) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @absorbT x p => exact root_of (S := s_absorbT) (mk [x] [] []) (fil [p]) (by simp [linear]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h

/-! ## The presentation -/

lemma step_edge (m : Weak.Marked.Free.FStep p q) : MGood p → Edge linear p q := by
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
      refine .scheme k ⟨comp C D, l, r, m, ?_, ?_⟩ <;>
        exact (plug_comp _ _ _).symm
    | perm D m =>
      rw [← plug_comp, ← plug_comp]; exact .perm _ m

/-- An edge of the family is a step of `FStep`. -/
lemma edge_step (m : Edge linear p q) : Weak.Marked.Free.FStep p q := by
  cases m with
  | scheme k m =>
    obtain ⟨C, _, _, ⟨V, θ, l, rfl, rfl, g, -, -⟩, rfl, rfl⟩ := m
    exact .ctx C (.rule (linear_rule _ k V θ l) g)
  | perm C m => exact .ctx C (.perm m)

/-- Each scheme is sound, for the marked semantics with forced erasures. -/
theorem linear_sound : ∀ S ∈ linear, S.Sound := by
  rintro S k _ _ ⟨V, θ, l, rfl, rfl, g, -, -⟩
  exact ((linear_rule S k V θ l).law g).2.2

/-- **G11-a, with Mix.** When `⊤` can be contracted the finite family presents equality of combinatorial proofs without `∗`. -/
theorem linear_presents (wid : pol.wide = true) : Presents linear := by
  intro Γ p q hp hq
  rw [Weak.Marked.Free.star_free_complete wid hp hq]
  have map {e e' : MPT → MPT → Prop} (f : ∀ a b, MGood a → e a b → e' a b) {a b : MPT}
      (k : LKStar.MixFree.PathIn (FreeVertex Γ) e a b) :
      LKStar.MixFree.PathIn (FreeVertex Γ) e' a b := by
    obtain ⟨ha, hb, k⟩ := k
    refine ⟨ha, hb, ?_⟩
    generalize (⟨a, ha⟩ : Subtype (FreeVertex Γ)) = x at k
    generalize (⟨b, hb⟩ : Subtype (FreeVertex Γ)) = y at k
    induction k with
    | rel a b m => exact .rel _ _ (f _ _ a.2.1.good m)
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  exact ⟨map fun _ _ g m => step_edge m g, map fun _ _ _ m => edge_step m⟩

/-- `W_x(A∧B)` passes a conjunction with weakened inputs. -/
def s_exchange : Schema :=
  ⟨.wk (v 0) (.conj (.var 0) (.var 1))
      (.and (v 1) (.wk (c 0 1) (.var 2) (.hole 0 [])) (.wk (c 1 1) (.var 3) (.hole 1 []))),
    .wk (v 1) (.conj (.var 2) (.var 3))
      (.and (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])) (.wk (c 1 0) (.var 1) (.hole 1 []))),
    [], free⟩

/-- The two premises of such a conjunction can be exchanged. -/
def s_swap : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])) (.wk (c 1 0) (.var 1) (.hole 1 [])),
    .and (v 0) (.wk (c 0 0) (.var 0) (.hole 1 [])) (.wk (c 1 0) (.var 1) (.hole 0 [])),
    [], free⟩

/-- A dead axiom in one premise is absorbed. -/
def s_drop : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) (.mark (v 1) (.ax (v 1) (v 2) 0)))
      (.wk (c 1 0) (.var 1) (.hole 0 [])),
    .wk (v 0) (.conj (.var 0) (.var 1))
      (.wk (v 1) (.lit 0 false) (.wk (v 2) (.lit 0 true) (.hole 0 []))),
    [], free⟩

/-- A dead truth axiom in one premise is absorbed. -/
def s_dropT : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) (.mark (v 1) (.one (v 1))))
      (.wk (c 1 0) (.var 1) (.hole 0 [])),
    .wk (v 0) (.conj (.var 0) (.var 1)) (.wk (v 1) .top (.hole 0 [])),
    [], free⟩

def mixless : List Schema := s_dropT :: s_exchange :: s_swap :: s_drop :: linear

theorem mixless_length : mixless.length = 47 := rfl

theorem mixless_linear : ∀ S ∈ mixless, S.Linear := by
  simp only [mixless, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,linear_linear⟩ <;>
    (refine ⟨⟨by decide,by decide,by decide,?_⟩,by decide,by decide⟩
     intro h m e i
     simp [Frame.holes,s_exchange,s_swap,s_drop,s_dropT] at m
     try (rcases m with rfl | rfl)
     all_goals simp_all)

theorem mixless_starFree : ∀ S ∈ mixless, S.StarFree := by
  simp only [mixless, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,linear_starFree⟩ <;>
    simp [Schema.StarFree,Frame.StarFree,s_exchange,s_swap,s_drop,s_dropT]

theorem mixless_bounded : ∀ S ∈ mixless, S.Bounded 5 := by
  simp only [mixless, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,fun S k => ?_⟩
  iterate 4 exact ⟨by decide,by decide,fun _ => Nat.zero_le _⟩
  obtain ⟨a,b,d⟩ := linear_bounded S k
  exact ⟨by omega,by omega,fun i => by have := d i; omega⟩

variable {V : Val} {θ : ℕ → MPT} {p q : MPT}

theorem mixless_step : ∀ S ∈ mixless, ∀ (V : Val) (θ : ℕ → MPT), S.Legal V θ →
    MGood (S.lhs.fill V θ) → GStep (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  simp only [mixless, List.forall_mem_cons]
  exact ⟨fun _ _ _ h => .absorbT h,fun _ _ _ h => .exchange h,fun _ _ _ h => .swap h,fun _ _ _ h => .absorb h,
    fun S k V θ l h => .free (.rule (linear_rule S k V θ l) h)⟩

theorem mixless_sound : ∀ S ∈ mixless, S.Sound := by
  rintro S k _ _ ⟨V,θ,l,rfl,rfl,g,-,-⟩
  exact ((mixless_step S k V θ l g).law g).2.2

lemma root_mixless {S : Schema} (V : Val) (θ : ℕ → MPT) (m : S ∈ mixless) (k : S.Legal V θ)
    (g : MGood (S.lhs.fill V θ)) : Edge mixless (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  have l := (mixless_step S m V θ k g).law g
  exact .scheme m ⟨.hole,_,_,⟨V,θ,k,rfl,rfl,g,⟨l.1,by rw [l.2.1]; exact g.2⟩,l.2.1.symm⟩,rfl,rfl⟩

lemma gstep_edge (m : GStep p q) : MGood p → Edge mixless p q := by
  have leg {S : Schema} {V : Val} {θ : ℕ → MPT} (a : S.conds = []) (b : S.holes = free) :
      S.Legal V θ := ⟨by simp [a],fun _ _ => by rw [b]; exact fits_free⟩
  induction m with
  | free m => exact fun h => (step_edge m h).mono fun _ k => by simp [mixless,k]
  | @exchange x y A B D E p q h =>
    exact fun _ => root_mixless (S:=s_exchange) (mk [x,y] [A,B,D,E] []) (fil [p,q])
      (by simp [mixless]) (leg rfl rfl) h
  | @swap x A B p q h =>
    exact fun _ => root_mixless (S:=s_swap) (mk [x] [A,B] []) (fil [p,q])
      (by simp [mixless]) (leg rfl rfl) h
  | @absorb x a b A B n p h =>
    exact fun _ => root_mixless (S:=s_drop) (mk [x,a,b] [A,B] [n]) (fil [p])
      (by simp [mixless]) (leg rfl rfl) h
  | @absorbT x a A B p h =>
    exact fun _ => root_mixless (S:=s_dropT) (mk [x,a] [A,B] []) (fil [p])
      (by simp [mixless]) (leg rfl rfl) h
  | ctx C _ i => exact fun h => (i (Weak.Marked.Context.good h)).context C

lemma edge_law (m : Edge mixless p q) : Weak.Marked.Law p q := by
  cases m with
  | scheme k m =>
    obtain ⟨C,_,_,⟨V,θ,l,rfl,rfl,g,-,-⟩,rfl,rfl⟩ := m
    exact ((mixless_step _ k V θ l g).law).context C
  | perm C m => exact (Weak.Marked.law_rot m).context C

/-- Paths of the family are sound, with or without Mix. -/
lemma path_sound {P : MPT → Prop} (h : ∀ t, P t → MGood t)
    (k : LKStar.MixFree.PathIn P (Edge mixless) p q) : Weak.Marked.Iso p q := by
  obtain ⟨ha,hb,k⟩ := k
  suffices ∀ a b : Subtype P, Relation.EqvGen (fun a b : Subtype P => Edge mixless a.val b.val)
      a b → Weak.Marked.Iso a.val b.val from this _ _ k
  intro a b k
  induction k with
  | rel a _ m => exact (edge_law m (h _ a.2)).2.2
  | refl => exact Weak.Marked.Iso.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- The larger family still presents equality when Mix is allowed. -/
theorem mixless_presents (wid : pol.wide = true) : Presents mixless := by
  intro Γ p q hp hq
  refine ⟨fun e => ((linear_presents wid Γ p q hp hq).mp e).map _root_.id (fun _ h => h)
    fun m => m.mono fun _ k => by simp [mixless,k],fun k => ?_⟩
  exact (path_sound (fun _ h => h.1.good) k).ordinary hp.good hq.good

/-- A vertex without Mix and without `∗`. -/
def MixlessVertex (Γ : ASeq) (t : MPT) : Prop :=
  FreeVertex Γ t ∧ mMixes t = 0

lemma walk_path {Γ : ASeq} (e : Walk p q) (h : MixlessVertex Γ p) :
    LKStar.MixFree.PathIn (MixlessVertex Γ) (Edge mixless) p q := by
  have inv {a b : MPT} (s : GStep a b ∧ mMixes a = mMixes b) :
      MixlessVertex Γ a ↔ MixlessVertex Γ b := by
    obtain ⟨w,c⟩ := s.1.structural
    simp only [MixlessVertex,FreeVertex,MProves,w,c,s.2,s.1.starFree]
  obtain ⟨ha,hb,k⟩ := LKStar.MixFree.PathIn.of_eqvGen e (fun {_ _} s => inv s) h
  refine ⟨ha,hb,?_⟩
  generalize (⟨p,ha⟩ : Subtype (MixlessVertex Γ)) = a at k
  generalize (⟨q,hb⟩ : Subtype (MixlessVertex Γ)) = b at k
  induction k with
  | rel a _ m => exact .rel _ _ (gstep_edge m.1 a.2.1.1.good)
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

/-- **G11-a, Mix-free.** When `⊤` can be contracted a finite linear family without `∗` presents equality of Mix-free proofs.** -/
theorem mixless_free_presents (wid : pol.wide = true) : FreePresents mixless := by
  intro Γ p q hp hq mp mq
  have a := Weak.Marked.embed_proves.mpr hp
  have b := Weak.Marked.embed_proves.mpr hq
  refine ⟨fun e => ?_,fun k => ?_⟩
  · have m := (Weak.Marked.mMixes_embed p).trans mp
    have i := ((Weak.Marked.theoremC hp hq).mp e).sound a.good
    exact walk_path (Weak.Marked.FreeMF.walk_of_iso wid a.good b.good (a.2.1.trans b.2.1.symm) i m
      ((Weak.Marked.mMixes_embed q).trans mq)) ⟨⟨a,Weak.Marked.Free.embed_starFree _⟩,m⟩
  · exact (path_sound (fun _ h => h.1.1.good) k).ordinary hp.good hq.good

/-- The answer to G11-a: with contraction of `⊤`, one finite family of sound linear schemes
without `∗` presents equality with Mix and, by Mix-free paths, without. -/
theorem wide_answer (wid : pol.wide = true) :
    ∃ 𝓜 : List Schema, (∀ S ∈ 𝓜, S.Linear ∧ S.StarFree ∧ S.Sound ∧ S.Bounded 5) ∧
      Presents 𝓜 ∧ FreePresents 𝓜 :=
  ⟨mixless,fun S k => ⟨mixless_linear S k,mixless_starFree S k,mixless_sound S k,
    mixless_bounded S k⟩,mixless_presents wid,mixless_free_presents wid⟩

/-- For the policy of LK*W in which every formula can be contracted. -/
theorem wide_instance : let _ : Policy := wide
    ∃ 𝓜 : List Schema, (∀ S ∈ 𝓜, S.Linear ∧ S.StarFree ∧ S.Sound ∧ S.Bounded 5) ∧
      Presents 𝓜 ∧ FreePresents 𝓜 :=
  @wide_answer wide rfl

end Top

end PWS.LKStar.Units.Structural.Syn
