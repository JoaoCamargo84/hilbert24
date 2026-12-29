import ProofsWithoutSyntax.LKStarG9RawSchemes

/-! # G9c: the raw transposition of `G5_OBSTRUCTION.md` §11 at width two

`single_sound` is the scheme `∧_y(W[A] ρ, h) ⇌ ∧_y(W[A] ρ, h⟨τ⟩)`, where `τ` exchanges two
addresses above the live conjunct. `RawWidth.width_two`: at width two the instance has two
good sides with conclusion `Σ^Y_2`, the combinatorial proofs agree, and `Clq` holds on
the left and fails on the right. `RawWidth.not_uniform`: `τ` does not commute with taking
children, so it is not a transport.
-/

namespace PWS.LKStar.Weak.Full.RawWidth

/-- No two tokens at the two conjuncts are equal or linked. -/
def apart (V : Multiset ((ℕ × Bool) × List Bool)) (E : Multiset ((ℕ × Bool) × (ℕ × Bool))) :
    Bool :=
  decide (∀ u ∈ V, ∀ v ∈ V, ¬ (u.2 = [false] ∧ v.2 = [true] ∧
    (u.1 = v.1 ∨ (u.1, v.1) ∈ E ∨ (v.1, u.1) ∈ E)))

def unlinked (o : Option (PWS.LKStar.Graph ℕ)) : Bool :=
  match o with
  | none => true
  | some g => apart g.vertices g.edges

end PWS.LKStar.Weak.Full.RawWidth

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Graph

variable {ι : Type} {p q t h ρ : FPT} {x y z a b : Addr} {A B : Formula}

namespace Raw

def deadWire (s : Bool) (σ : Addr → Addr) (x : Addr) (A : Formula) (ρ h : FPT) :
    (dead s x A ρ (h.readdress σ)).Wire ≃ (dead s x A ρ h).Wire :=
  match s with
  | true => Equiv.sumCongr (Equiv.refl ρ.Wire) (FPT.readdressWire σ h)
  | false => Equiv.sumCongr (FPT.readdressWire σ h) (Equiv.refl ρ.Wire)

/-- **Soundness of the raw exchange under one dead conjunction.** -/
theorem single_sound {s : Bool} (g : FGood (dead s x A ρ h))
    (g' : FGood (dead s x A ρ (h.readdress (swap a b))))
    (m : (dead s x A ρ h).MarkFree) (m' : (dead s x A ρ (h.readdress (swap a b))).MarkFree)
    (c : (dead s x A ρ h).concl = (dead s x A ρ (h.readdress (swap a b))).concl)
    (ha : live s :: x <:+ a) (hb : live s :: x <:+ b) :
    Iso (dead s x A ρ h) (dead s x A ρ (h.readdress (swap a b))) := by
  let S : Set Addr := {w | live s :: x <:+ w}
  obtain ⟨gh, l, -⟩ := FGood.dead_parts g
  have up : ∀ y ∈ S, ∀ d : ℕ, d :: y ∈ S := fun y m d => List.IsSuffix.trans m (List.suffix_cons _ _)
  have into : ∀ y ∈ S, swap a b y ∈ S := by
    intro y m
    unfold swap
    split_ifs
    · exact hb
    · exact ha
    · exact m
  have fix : ∀ y, y ∉ S → swap a b y = y := fun y n =>
    swap_of_ne (by rintro rfl; exact n ha) (by rintro rfl; exact n hb)
  have out : ∀ y, h.Principals y → y ∉ S → ∀ d : ℕ, d :: y ∉ S := by
    rintro y p n d k
    rcases List.suffix_cons_iff.mp k with e | e
    · obtain ⟨-, rfl⟩ := List.cons.inj e
      have := gh.eq_of_occurs l (FPT.occurs_of_principals p) (List.suffix_cons _ _)
      simp at this
    · exact n e
  have hj := (deadWire s (swap a b) x A ρ h).injective
  have gx : (dead s x A ρ h).concl x ≠ none := by
    cases s
    · exact FGood.and_self (t₁ := h) (t₂ := .wk (1::x) A ρ) g
    · exact FGood.and_self (t₁ := .wk (0::x) A ρ) (t₂ := h) g
  refine iso_dead (x := x) (l := id) (j := deadWire s (swap a b) x A ρ h) g g' m m' c
    Function.injective_id hj ?_ ?_ (fun K v => (dead_valid g Function.injective_id v).1)
    (fun K v => (dead_valid g' hj v).1)
  · rw [Set.range_id, (deadWire s (swap a b) x A ρ h).surjective.range_eq]
  intro z n
  by_cases k : (dead s x A ρ h).concl z = none
  · rw [(lax_none g.1).mpr k, (lax_none g'.1).mpr (c ▸ k)]
  have sfx : ¬ x <:+ z := fun e => n (g.2 x z gx k e).symm
  have hz : z ∉ S := fun e => sfx ((List.suffix_cons _ _).trans e)
  have n0 : z ≠ 0::x := by rintro rfl; exact sfx (List.suffix_cons _ _)
  have n1 : z ≠ 1::x := by rintro rfl; exact sfx (List.suffix_cons _ _)
  cases s
  · have := lax_moved up into fix h out (id ∘ Sum.inl : h.Wire → (dead false x A ρ h).Wire) z hz
    change lax (.and x h (.wk (1::x) A ρ)) _ z =
      lax (.and x (h.readdress (swap a b)) (.wk (1::x) A ρ)) _ z
    simp only [lax, andOp, n, n0, n1, ↓reduceIte]
    exact congrArg₂ Option.or this.symm rfl
  · have := lax_moved up into fix h out (id ∘ Sum.inr : h.Wire → (dead true x A ρ h).Wire) z hz
    change lax (.and x (.wk (0::x) A ρ) h) _ z =
      lax (.and x (.wk (0::x) A ρ) (h.readdress (swap a b))) _ z
    simp only [lax, andOp, n, n0, n1, ↓reduceIte]
    exact congrArg₂ Option.or rfl this.symm

end Raw

namespace RawWidth

open Raw

/-- The address of `Y`. -/
def c₀ : Addr := [1, 1, 1, 0]
/-- The two exchanged leaves, `0::2::a` and `0::3::a`. -/
def i₀ : Addr := 0 :: 2 :: c₀
def j₀ : Addr := 0 :: 3 :: c₀

def upper : FPT := .and (2::c₀) (.wk j₀ (.lit 4 false) (.ax i₀ [3] 4)) (.ax (1::2::c₀) [4] 5)
def body : FPT := .and (3::c₀) upper (.wk (1::3::c₀) (.lit 5 false) .star)
def hole : FPT :=
  .un (.or₁ (.lit 2 false)) [1, 0] (.un (.or₁ (.lit 3 false)) [1, 1, 0] (.un .ctr c₀ body))
def side : FPT := .ax [1] [2] 0

/-- The proof on the left of the scheme. -/
def σ : FPT := Raw.dead true [0] (.lit 1 false) side hole
/-- The same proof with `i₀` and `j₀` exchanged in the hole. -/
def σ' : FPT := Raw.dead true [0] (.lit 1 false) side (hole.readdress (swap i₀ j₀))

/-- `τ` does not commute with taking children. -/
theorem not_uniform : swap i₀ j₀ (0 :: 2 :: c₀) ≠ 0 :: swap i₀ j₀ (2 :: c₀) := by decide

lemma separate {p q : FPT} (d : Disjoint (candidates p) (candidates q)) :
    Disj p.concl q.concl := by
  intro z
  by_cases e : p.concl z = none
  · exact .inl e
  exact .inr (by by_contra n; exact Finset.disjoint_left.mp d (covered e) (covered n))

/-- The exchanged hole, written out. -/
def hole' : FPT :=
  .un (.or₁ (.lit 2 false)) [1, 0] (.un (.or₁ (.lit 3 false)) [1, 1, 0] (.un .ctr c₀
    (.and (3::c₀) (.and (2::c₀) (.wk i₀ (.lit 4 false) (.ax j₀ [3] 4)) (.ax (1::2::c₀) [4] 5))
      (.wk (1::3::c₀) (.lit 5 false) .star))))

lemma hole_eq : hole.readdress (swap i₀ j₀) = hole' := by
  simp only [hole, hole', body, upper, FPT.readdress]
  congr <;> decide

lemma eq_of_table {Γ Δ : ASeq} (S : Finset Addr) (h : ∀ z, Γ z ≠ none → z ∈ S)
    (k : ∀ z, Δ z ≠ none → z ∈ S) (e : ∀ z ∈ S, Γ z = Δ z) : Γ = Δ := by
  funext z
  by_cases m : z ∈ S
  · exact e z m
  · rw [not_not.mp (mt (h z) m), not_not.mp (mt (k z) m)]

set_option maxHeartbeats 4000000 in
lemma good : FGood σ := by
  constructor
  · simp only [σ, Raw.dead, hole, body, upper, side, ↓reduceIte, FPT.WF]
    repeat' first | apply And.intro | apply separate | decide
  · have root (z : Addr) (m : σ.concl z ≠ none) : z.length = 1 := by
      have test : ∀ u ∈ candidates σ, σ.concl u ≠ none → u.length = 1 := by decide
      exact test _ (covered m) m
    intro u v hu hv d
    exact d.eq_of_length ((root u hu).trans (root v hv).symm)

set_option maxHeartbeats 4000000 in
lemma good' : FGood σ' := by
  rw [σ', hole_eq]
  constructor
  · simp only [Raw.dead, hole', side, ↓reduceIte, FPT.WF]
    repeat' first | apply And.intro | apply separate | decide
  · let τ := Raw.dead true [0] (.lit 1 false) side hole'
    have root (z : Addr) (m : τ.concl z ≠ none) : z.length = 1 := by
      have test : ∀ u ∈ candidates τ, τ.concl u ≠ none → u.length = 1 := by decide
      exact test _ (covered m) m
    intro u v hu hv d
    exact d.eq_of_length ((root u hu).trans (root v hv).symm)

set_option maxHeartbeats 4000000 in
lemma concl_eq : σ.concl = SigmaY 2 := by
  refine eq_of_table (candidates σ ∪ candidates (piY 2))
    (fun _ m => Finset.mem_union_left _ (covered m))
    (fun _ m => Finset.mem_union_right _ (covered m)) (by decide)

set_option maxHeartbeats 4000000 in
lemma concl_eq' : σ'.concl = SigmaY 2 := by
  rw [σ', hole_eq]
  refine eq_of_table (candidates (Raw.dead true [0] (.lit 1 false) side hole') ∪ candidates (piY 2))
    (fun _ m => Finset.mem_union_left _ (covered m))
    (fun _ m => Finset.mem_union_right _ (covered m)) (by decide)

lemma markFree : σ.MarkFree ∧ σ'.MarkFree := by
  rw [σ', hole_eq]
  simp [σ, Raw.dead, hole, hole', body, upper, side, FPT.MarkFree]

theorem iso : Iso σ σ' :=
  single_sound good good' markFree.1 markFree.2 (concl_eq.trans concl_eq'.symm)
    (by decide) (by decide)

/-- The hole carries the clique. -/
theorem hole_clique : Clq 2 hole := by
  have k : RootClq upper (2::c₀) (Yform 2) := by
    refine ⟨by decide, ?_⟩
    refine hasClq_and_root (F₀ := .lit 4 false) (F₁ := .lit 5 false) ?_ (hasClq_ax _)
    obtain ⟨g, K, e, k⟩ := hasClq_ax (a := i₀) (b := [3]) (n := 4)
      (fun _ => (Sum.inl () : upper.Wire))
    refine ⟨g, K, ?_, k⟩
    change addRoot j₀ empty (lax (.ax i₀ [3] 4) (fun _ => (Sum.inl () : upper.Wire))) i₀ = _
    exact (ite_eq_right (by decide)).trans e
  have k₂ := cc_of_full k
  exact cc_plug (.un (.or₁ (.lit 2 false)) [1, 0]
    (.un (.or₁ (.lit 3 false)) [1, 1, 0] (.un .ctr c₀ (.andL (3::c₀) .hole
      (.wk (1::3::c₀) (.lit 5 false) .star))))) k₂

/-- The left side carries the clique. -/
theorem clique : Clq 2 σ :=
  cc_plug (.andR [0] (.wk [0, 0] (.lit 1 false) side) .hole) hole_clique

/-- A full clique over a binary conjunction has a token at each conjunct, and the two are
equal or linked. -/
lemma pair_of_clique {g : Graph ι} {m n : ℕ} {β γ : Bool} {K}
    (k : FullClique g (.conj (.lit m β) (.lit n γ)) [] K) :
    ∃ u v, (u, [false]) ∈ g.vertices ∧ (v, [true]) ∈ g.vertices ∧
      (u = v ∨ (u, v) ∈ g.edges ∨ (v, u) ∈ g.edges) := by
  obtain ⟨u, hu, mu⟩ := k.1 [false] trivial
  obtain ⟨v, hv, mv⟩ := k.1 [true] trivial
  refine ⟨u, v, mu, mv, ?_⟩
  by_cases e : u = v
  · exact .inl e
  · exact .inr (k.2.2 u hu v hv e)

lemma not_full {t : FPT} (j : t.Wire → ℕ)
    (h : ∀ z ∈ candidates t, t.concl z = some (Yform 2) → unlinked (lax t j z) = true) :
    ¬ RootFull t (Yform 2) := by
  rintro ⟨z, hz, c⟩
  have l := h z (covered (by rw [hz]; simp)) hz
  obtain ⟨g, K, e, k⟩ := c.rename j
  obtain ⟨u, v, mu, mv, r⟩ := pair_of_clique (m := 4) (n := 5) (β := false) (γ := false) k
  have e' : lax t j z = some g := e
  rw [e'] at l
  simp only [unlinked, apart, decide_eq_true_eq] at l
  exact l _ mu _ mv ⟨rfl, rfl, r⟩

def low : FPT := .and (2::c₀) (.wk i₀ (.lit 4 false) (.ax j₀ [3] 4)) (.ax (1::2::c₀) [4] 5)
def mid : FPT := .and (3::c₀) low (.wk (1::3::c₀) (.lit 5 false) .star)

def lowJ : low.Wire → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
def midJ : mid.Wire → ℕ := Sum.elim lowJ (fun e => Empty.elim e)
def allJ : (Raw.dead true [0] (.lit 1 false) side hole').Wire → ℕ :=
  Sum.elim (fun _ => 2) midJ

/-- **The right side has no clique**: the conjunction at `2::a` now consumes the
weakening and the one at `3::a` the axiom. -/
theorem no_clique : ¬ Clq 2 σ' := by
  rw [σ', hole_eq]
  intro h
  have leaf {t : FPT} (j : t.Wire → ℕ)
      (h : ∀ z ∈ candidates t, t.concl z ≠ some (Yform 2)) : ¬ RootFull t (Yform 2) :=
    not_full j fun z m e => (h z m e).elim
  have ax {a b : Addr} {n : ℕ} (h : ∀ z ∈ candidates (.ax a b n),
      (FPT.ax a b n).concl z ≠ some (Yform 2)) : ¬ CarriesClique (.ax a b n) (Yform 2) :=
    fun c => leaf (fun _ => 0) h (cc_ax c)
  rcases cc_and h with h | h | h
  · exact absurd h (leaf allJ (by decide))
  · rcases cc_wk h with h | h
    · exact absurd h (leaf (fun _ => 0) (by decide))
    · exact ax (by decide) h
  rcases cc_un h with h | h
  · exact absurd h (leaf midJ (by decide))
  rcases cc_un h with h | h
  · exact absurd h (leaf midJ (by decide))
  rcases cc_un h with h | h
  · exact absurd h (not_full midJ (by decide))
  rcases cc_and h with h | h | h
  · exact absurd h (not_full midJ (by decide))
  · rcases cc_and h with h | h | h
    · exact absurd h (not_full lowJ (by decide))
    · rcases cc_wk h with h | h
      · exact absurd h (leaf (fun _ => 0) (by decide))
      · exact ax (by decide) h
    · exact ax (by decide) h
  · rcases cc_wk h with h | h
    · exact absurd h (leaf (fun _ => 0) (by decide))
    · obtain ⟨z, k⟩ := cc_star h
      exact not_full_star k

/-- **The raw transposition at width two.** One bounded sound raw move changes `Clq`. -/
theorem width_two : FProves σ (SigmaY 2) ∧ FProves σ' (SigmaY 2) ∧ σ.MarkFree ∧
    σ'.MarkFree ∧ Iso σ σ' ∧ Clq 2 σ ∧ ¬ Clq 2 σ' :=
  ⟨⟨good.1, concl_eq, concl_eq ▸ good.2⟩, ⟨good'.1, concl_eq', concl_eq' ▸ good'.2⟩,
    markFree.1, markFree.2, iso, clique, no_clique⟩

end RawWidth

end PWS.LKStar.Weak.Full
