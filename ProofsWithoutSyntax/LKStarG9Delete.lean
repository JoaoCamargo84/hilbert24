import ProofsWithoutSyntax.LKStarG9Family

/-! # G9b: deletion of a branch with one conclusion

`deleteS` is `∧_x(W[A]_{0::x} ρ, h) ⇌ W[A∧B]_x ρ`, where `h` proves the single occurrence
`B` at `1::x`. It is sound in every marked context (`delete_sound`), it belongs to
`Deletion` and it is not `Linear`. `killing_collected` and `killing_path` treat the family
`∧_x(W[E]_{0::x} ax(d,d̄), τ)` of the goal, for every formula `B` and every proof `τ` of
`B`: the family `linear` joins it to its collected proof.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Graph
open PWS.LKStar.Weak.Marked

variable {t p q ρ h τ : MPT} {x y z d e : Addr} {A B E : Formula} {n : ℕ} {Γ : ASeq}

/-- A marked proof of one occurrence has the drawing of a weakening over `∗`. -/
theorem mark_single (g : MGood t) (hy : t.concl y = some B)
    (only : ∀ z, t.concl z ≠ none → z = y) : Iso (.mark y t) (.wk y B .star) := by
  have gm : MGood (.mark y t) := ⟨⟨g.1, by simp [hy]⟩, g.2⟩
  let r : MPT := .wk y B .star
  have empties (K : Set t.Wire) (v : Accept (.mark y t) id K) (w) : w ∉ K := by
    intro i
    obtain ⟨z, m⟩ := end_exists g.1 id w true
    obtain rfl := only z (has_end_here g.1 m)
    exact v.2 (u := (w, true)) (Or.inr m) i
  let j : r.Wire → t.Wire := fun u => Empty.elim u
  refine ⟨_, id, j, Function.injective_id, fun u => Empty.elim u, ?_⟩
  have P := pool_valid t.concl (lax t id) (forced (.mark y t) id)
  funext w
  change (lax t id w).map (keep (pool t.concl (lax t id) (forced (.mark y t) id))) =
    (lax r j w).map (keep (pool r.concl (lax r j) (forced r j)))
  by_cases o : w = y
  · subst o
    obtain ⟨F, G, a⟩ := slot_of g.1 id (x := w) (by simp [hy])
    have e : lax r j w = some empty := by simp [r, lax, Weak.addRoot]
    rw [a.2, e, Option.map_some, Option.map_some, keep_empty]
    congr 1
    refine (Graph.mk.injEq _ _ _ _).mpr ⟨?_, ?_⟩
    · by_contra hv
      obtain ⟨⟨u, s⟩, hu⟩ := Multiset.exists_mem_of_ne_zero hv
      exact empties _ P u.1 (keep_record.mp hu).2
    · by_contra he
      obtain ⟨⟨u, v⟩, hu⟩ := Multiset.exists_mem_of_ne_zero he
      exact empties _ P u.1 (keep_edge.mp hu).2.1
  · have n : t.concl w = none := by
      by_contra k; exact o (only w k)
    have e : lax r j w = none := by simp [r, lax, Weak.addRoot, o]
    rw [(lax_none g.1).mpr n, e]; rfl

/-- The deletion move. -/
def deleteS : Schema :=
  ⟨.and (v 0) (.wk (c 0 0) (.var 0) (.hole 0 [])) (.hole 1 []),
    .wk (v 0) (.conj (.var 0) (.var 1)) (.hole 0 []), [],
    fun i => if i = 1 then ⟨[(c 1 0, .var 1)], false⟩ else ⟨[], true⟩⟩

/-- **Soundness of the deletion move**, with marks allowed in `ρ` and `h`. -/
theorem delete_iso (g : MGood (.and x (.wk (0::x) A ρ) h)) (hB : h.concl (1::x) = some B)
    (only : ∀ z, h.concl z ≠ none → z = 1::x) :
    MGood (.wk x (.conj A B) ρ) ∧
      (MPT.and x (.wk (0::x) A ρ) h).concl = (MPT.wk x (.conj A B) ρ).concl ∧
      Iso (.and x (.wk (0::x) A ρ) h) (.wk x (.conj A B) ρ) := by
  have L₁ := (Rule.m1R (x := x) (A := A) (p := ρ) (q := h)).law g
  have g₁ : MGood (.and x (.wk (0::x) A ρ) (.mark (1::x) h)) :=
    ⟨L₁.1, by rw [L₁.2.1]; exact g.2⟩
  have cc : (MPT.mark (1::x) h).concl = (MPT.wk (1::x) B .star).concl := by
    funext z
    by_cases e : z = 1::x
    · subst e; simpa [MPT.concl, Weak.addRoot] using hB
    · have : h.concl z = none := by by_contra k; exact e (only z k)
      simp [MPT.concl, Weak.addRoot, e, this]
  let C : Context := .andR x (.wk (0::x) A ρ) .hole
  have wk : MGood (.wk (1::x) B .star) := ⟨⟨trivial, rfl⟩, by rw [← cc]; exact g₁.and.2.2⟩
  have g₂ : MGood (.and x (.wk (0::x) A ρ) (.wk (1::x) B .star)) :=
    (plug_good C cc (iff_of_true g₁.and.2.1 wk.1)).mp g₁
  have i₂ : Iso (.and x (.wk (0::x) A ρ) (.mark (1::x) h))
      (.and x (.wk (0::x) A ρ) (.wk (1::x) B .star)) :=
    (mark_single g.and.2 hB only).context C cc g₁ g₂
  have c₂ : (MPT.and x (.wk (0::x) A ρ) (.mark (1::x) h)).concl =
      (MPT.and x (.wk (0::x) A ρ) (.wk (1::x) B .star)).concl := plug_concl C cc
  have e : Travel (.and x (.wk (0::x) A ρ) (.wk (1::x) B .star)) (.wk x (.conj A B) ρ) :=
    (Travel.single .o4).trans (Travel.single .m5R).wk
  have k := e g₂
  exact ⟨k.good g₂, (L₁.2.1.symm.trans c₂).trans k.structural.2,
    (L₁.2.2.trans i₂).trans (k.sound g₂)⟩

theorem delete_sound : deleteS.Sound := by
  rintro _ _ ⟨V, θ, l, rfl, rfl, g, -, -⟩
  have f := l.2 1 (by decide)
  refine (delete_iso (B := V.form 1) g (f.1 _ (List.mem_singleton.mpr rfl)) fun z k => ?_).2.2
  obtain ⟨e, m, rfl⟩ := f.2 rfl z k
  obtain rfl := List.mem_singleton.mp m
  rfl

theorem delete_starFree : deleteS.StarFree := by
  simp [Schema.StarFree, Frame.StarFree, deleteS]

theorem delete_deletion : deleteS.Deletion := by
  refine ⟨⟨by decide, by decide, by decide, ?_⟩, by decide, ?_⟩
  · intro h m e i
    simp only [deleteS, Frame.holes, List.mem_singleton] at m
    subst m; cases i
  · intro i m k
    have : i = 0 ∨ i = 1 := by simpa [deleteS, Frame.uses, Frame.holes] using m
    rcases this with rfl | rfl
    · decide
    · cases k

theorem delete_not_linear : ¬ deleteS.Linear := fun h =>
  absurd (h.2.2 (show 1 ∈ deleteS.lhs.uses by decide)) (by decide)

/-! ## The killing conjunction -/

/-- `∧_x(W[E]_{0::x} ax(d,e), τ)`. -/
def killing (x d e : Addr) (E : Formula) (n : ℕ) (τ : Weak.WPT) : Weak.WPT :=
  .and x (.wk (0::x) E (.ax d e n)) τ

/-- For every `B` and every proof `τ` of `B` alone, the dead branch can be deleted. -/
theorem killing_collected {τ : Weak.WPT} (g : Weak.WGood (killing x d e E n τ))
    (hB : τ.concl (1::x) = some B) (only : ∀ z, τ.concl z ≠ none → z = 1::x) :
    Weak.WGood (.wk x (.conj E B) (.ax d e n)) ∧
      (killing x d e E n τ).concl = (Weak.WPT.wk x (.conj E B) (.ax d e n)).concl ∧
      Weak.HubIso (killing x d e E n τ) (.wk x (.conj E B) (.ax d e n)) := by
  have k := delete_iso (x := x) (A := E) (B := B) (ρ := .ax d e n) (h := embed τ)
    ((embed_good (killing x d e E n τ)).mpr g) (by rwa [embed_concl]) (by rwa [embed_concl])
  have g' : Weak.WGood (.wk x (.conj E B) (.ax d e n)) := (embed_good _).mp k.1
  have c := k.2.1
  refine ⟨g', ?_, Iso.ordinary (p := killing x d e E n τ) (q := .wk x (.conj E B) (.ax d e n))
    k.2.2 g g'⟩
  rw [← embed_concl, ← embed_concl]; exact c

/-- **The candidate invariant fails.** Schemes of size at most four, linear and without
`∗`, remove a dead branch of any size. -/
theorem killing_path {τ : Weak.WPT} (g : Weak.WGood (killing x d e E n τ))
    (hB : τ.concl (1::x) = some B) (only : ∀ z, τ.concl z ≠ none → z = 1::x) :
    MixFree.PathIn (Free.FreeVertex (killing x d e E n τ).concl) (Edge linear)
      (embed (killing x d e E n τ)) (embed (.wk x (.conj E B) (.ax d e n))) := by
  obtain ⟨g', c, i⟩ := killing_collected g hB only
  exact (linear_presents _ _ _ ⟨g.1, rfl, g.2⟩ ⟨g'.1, c.symm, g.2⟩).mp i

/-! ## The readdressing in O2 is transport -/

/-- `dropCopy` commutes with taking children above every root of the hole, and it keeps
the roots distinct. So `s_o2a` and `s_o2b` transport whole derivations. -/
theorem o2_transport {k m : ℕ} (b : Copies k m) (g : MGood (.un .ctr x (.wk (k::x) A p))) :
    (∀ z, p.concl z ≠ none → ∀ l, dropCopy x m (l ++ z) = l ++ dropCopy x m z) ∧
      ∀ z w, p.concl z ≠ none → p.concl w ≠ none → dropCopy x m z = dropCopy x m w → z = w := by
  obtain ⟨S, -, -⟩ := only_copy b g
  have hp := g.un.wk
  have out {z} (hz : p.concl z ≠ none) (n : z ≠ m::x) (l : Addr) : ¬ x <:+ l ++ z := by
    intro e
    rcases List.suffix_or_suffix_of_suffix e (List.suffix_append l z) with e | e
    · exact n (S.only z hz e)
    · exact n (hp.2 _ _ hz S.main (e.trans (List.suffix_cons _ _)))
  have at_root : dropCopy x m (m::x) = x := drop_append x m []
  constructor
  · intro z hz l
    by_cases e : z = m::x
    · subst e; rw [drop_append, at_root]
    · rw [drop_out (out hz e l), drop_out (z := z) (out hz e [])]
  · intro z w hz hw e
    by_cases i : z = m::x <;> by_cases j : w = m::x
    · rw [i, j]
    · subst i; rw [at_root, drop_out (z := w) (out hw j [])] at e
      exact (out hw j [] (e ▸ List.suffix_refl _)).elim
    · subst j; rw [at_root, drop_out (z := z) (out hz i [])] at e
      exact (out hz i [] (e ▸ List.suffix_refl _)).elim
    · rwa [drop_out (z := z) (out hz i []), drop_out (z := w) (out hw j [])] at e

end PWS.LKStar.Syn
