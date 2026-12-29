import ProofsWithoutSyntax.LKStarG9RawWidth

/-! # G9c: the three cases of Lemma N2 for raw schemes

A raw scheme of size at most `s` is applied between mark-free proofs of `Σ^Y_s`.

* **Explicit redex.** `Raw.redex_case`: a clique that a side carries in its frame, and not
  inside a hole, is carried by the other side. Raw substitution does not affect this case.
* **Context.** `Raw.context_case`: if the clique passes across the redex, it passes
  across the redex in every context.
* **Hole.** `Raw.step_loss` and `Raw.step_loss_back`: if a step loses the clique, then a raw
  copy of a hole has lost it, or in a backward step the hole itself. `RawWidth.hole_lost`:
  this happens.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Graph

variable {F : Formula} {s : ℕ} {σ σ' : FPT}

/-- The derivation that a raw hole copy stands for. -/
def OT.rawRead (θ : ℕ → FPT) (h : ℕ × Option (Addr → Addr)) : FPT := (OT.hole h.1 h.2).rawFill θ

namespace Raw

lemma part {θ : ℕ → FPT} {L : OT} {h : ℕ × Option (Addr → Addr)} (m : h ∈ L.holes) :
    ∃ E : Context, L.rawFill θ = E.plug (OT.rawRead θ h) := by
  induction L with
  | hole i f => obtain rfl := List.mem_singleton.mp m; exact ⟨.hole, rfl⟩
  | ax | ident | star => simp [OT.holes] at m
  | un r x L ih => obtain ⟨E, e⟩ := ih m; exact ⟨.un r x E, by simp [OT.rawFill, Context.plug, e]⟩
  | wk x A L ih => obtain ⟨E, e⟩ := ih m; exact ⟨.wk x A E, by simp [OT.rawFill, Context.plug, e]⟩
  | and x L₁ L₂ i₁ i₂ =>
    rcases List.mem_append.mp m with m | m
    · obtain ⟨E, e⟩ := i₁ m
      exact ⟨.andL x E (L₂.rawFill θ), by simp [OT.rawFill, Context.plug, e]⟩
    · obtain ⟨E, e⟩ := i₂ m
      exact ⟨.andR x (L₁.rawFill θ) E, by simp [OT.rawFill, Context.plug, e]⟩
  | mix L₁ L₂ i₁ i₂ =>
    rcases List.mem_append.mp m with m | m
    · obtain ⟨E, e⟩ := i₁ m
      exact ⟨.mixL E (L₂.rawFill θ), by simp [OT.rawFill, Context.plug, e]⟩
    · obtain ⟨E, e⟩ := i₂ m
      exact ⟨.mixR (L₁.rawFill θ) E, by simp [OT.rawFill, Context.plug, e]⟩

/-- `frame_witness` for raw filling: a witness lies in a hole copy or in the frame. -/
theorem frame_witness (L : OT) (θ : ℕ → FPT) (hw : (L.rawFill θ).WF)
    (hc : CarriesClique (L.rawFill θ) F) :
    (∃ h ∈ L.holes, CarriesClique (OT.rawRead θ h) F) ∨ Deep (L.rawFill θ) F L.rules := by
  induction L with
  | hole i f => exact .inl ⟨(i, f), List.mem_singleton_self _, hc⟩
  | ax => exact .inr (deep_of_root (cc_ax hc) _)
  | ident => exact .inr (deep_of_root (cc_ident hc) _)
  | star =>
    obtain ⟨z, h⟩ := cc_star hc
    exact absurd h not_full_star
  | un r x L ih =>
    rcases cc_un hc with h | h
    · exact .inr (deep_of_root h _)
    · rcases ih hw.1 h with h | d
      · exact .inl h
      · exact .inr (deep_un hw d)
  | wk x A L ih =>
    rcases cc_wk hc with h | h
    · exact .inr (deep_of_root h _)
    · rcases ih hw.1 h with h | d
      · exact .inl h
      · exact .inr ((deep_wk hw d).mono (by simp [OT.rules]))
  | and x L₁ L₂ i₁ i₂ =>
    rcases cc_and hc with h | h | h
    · exact .inr (deep_of_root h _)
    · rcases i₁ hw.1 h with ⟨hl, m, k⟩ | d
      · exact .inl ⟨hl, List.mem_append_left _ m, k⟩
      · exact .inr ((deep_andL hw d).mono (by simp only [OT.rules]; omega))
    · rcases i₂ hw.2.1 h with ⟨hl, m, k⟩ | d
      · exact .inl ⟨hl, List.mem_append_right _ m, k⟩
      · exact .inr ((deep_andR hw d).mono (by simp only [OT.rules]; omega))
  | mix L₁ L₂ i₁ i₂ =>
    rcases cc_mix hc with h | h | h
    · exact .inr (deep_of_root h _)
    · rcases i₁ hw.1 h with ⟨hl, m, k⟩ | d
      · exact .inl ⟨hl, List.mem_append_left _ m, k⟩
      · exact .inr ((deep_mixL hw d).mono (by simp only [OT.rules]; omega))
    · rcases i₂ hw.2.1 h with ⟨hl, m, k⟩ | d
      · exact .inl ⟨hl, List.mem_append_right _ m, k⟩
      · exact .inr ((deep_mixR hw d).mono (by simp only [OT.rules]; omega))

/-- **The explicit redex.** `a` is a frame of at most `s` rules with raw holes, and `b` is
any proof with the same conclusion and combinatorial proof. Either `b` carries the clique
or a hole copy of `a` does. Both sides of a scheme can be read as `a`. -/
theorem redex_case (hs : 2 ≤ s) {L : OT} {θ : ℕ → FPT} {b : FPT} (rl : L.rules ≤ s)
    (ga : FGood (L.rawFill θ)) (gb : FGood b) (ma : (L.rawFill θ).MarkFree) (mb : b.MarkFree)
    (iso : Iso (L.rawFill θ) b) (ia : Inh (SigmaY s) (L.rawFill θ)) (ib : Inh (SigmaY s) b)
    (hab : (L.rawFill θ).concl = b.concl) (hc : Clq s (L.rawFill θ)) :
    Clq s b ∨ ∃ h ∈ L.holes, Clq s (OT.rawRead θ h) := by
  rcases frame_witness L θ ga.1 hc with h | d
  · exact .inr h
  · exact .inl (caseR hs ga gb ma mb iso ia ib hab (d.mono rl))

/-- **The context.** A sound replacement that keeps the clique at the redex keeps it in every
context. How the two sides were built does not matter. -/
theorem context_case (C : Context) {a b : FPT} (h : FProves (C.plug a) (SigmaY s))
    (h' : FProves (C.plug b) (SigmaY s)) (ma : a.MarkFree) (mb : b.MarkFree) (iso : Iso a b)
    (hab : a.concl = b.concl) (t : Clq s a → Clq s b) : Clq s (C.plug a) → Clq s (C.plug b) :=
  (context_trans (Yform_posConj s) C h.good h'.good hab
    ⟨t, fun _ _ hF => rootClq_transfer (Context.good h.good) ma mb iso (inh_of_plug C h) hab
      hF.2⟩).1

/-- **Forward steps.** A step that loses the clique has a raw copy of a hole that lost it. -/
theorem step_loss (hs : 2 ≤ s) {S : RawScheme} (hS : S.size ≤ s) (st : S.Step σ σ')
    (h : FProves σ (SigmaY s)) (h' : FProves σ' (SigmaY s)) (k : σ.MarkFree) (k' : σ'.MarkFree)
    (c : Clq s σ) (n : ¬ Clq s σ') :
    ∃ (t : FPT) (f : Addr → Addr), Set.InjOn f {w | t.Occurs w} ∧ Clq s t ∧
      ¬ Clq s (t.readdress f) := by
  obtain ⟨π, θ, C, hf, rfl, rfl, g, g', e⟩ := st
  have e := plug_concl_cancel C g.1 g'.1 e
  have ga := Context.good g
  have gb := Context.good g'
  obtain ⟨kC, ma⟩ := Context.markFree_plug.mp k
  have mb := (Context.markFree_plug.mp k').2
  have iso := S.sound π θ .hole trivial hf ga gb e
  by_contra H
  refine n (context_case C h h' ma mb iso e (fun hc => ?_) c)
  rcases redex_case hs ((S.lhs_rules π).trans hS) ga gb ma mb iso (inh_of_plug C h)
    (inh_of_plug C h') e hc with r | ⟨⟨i, f⟩, m, r⟩
  · exact r
  obtain rfl : f = none := (S.lhs_inPlace π).2 _ m
  have mi : i ∈ (S.lhs π).idx := List.mem_map.mpr ⟨_, m, rfl⟩
  by_cases ri : i ∈ (S.rhs π).idx
  · obtain ⟨⟨i', f'⟩, m', rfl⟩ := List.mem_map.mp ri
    obtain ⟨E, eE⟩ := part (θ := θ) m'
    rw [eE]
    refine cc_plug E ?_
    cases f' with
    | none => exact r
    | some f =>
      by_contra q
      exact H ⟨θ i', f, S.raw_map π θ hf _ _ m', r, q⟩
  · exfalso
    have w := S.width_fill π θ hf i mi fun v => ri (S.linear π i mi v)
    obtain ⟨E, eE⟩ := part (θ := θ) m
    have ia := inh_of_plug C h
    rw [eE] at ga ia
    have := width_of_clq (by omega) (Context.good ga) (ia.sub (rootSub_plug E ga.1)) r
    exact absurd (this.trans (w.trans ((S.explicit_le π i).trans hS))) (by omega)

/-- **Backward steps.** If the reverse of a step loses the clique, a raw copy of a hole
carries it and the hole does not. -/
theorem step_loss_back (hs : 2 ≤ s) {S : RawScheme} (hS : S.size ≤ s) (st : S.Step σ' σ)
    (h : FProves σ (SigmaY s)) (h' : FProves σ' (SigmaY s)) (k : σ.MarkFree) (k' : σ'.MarkFree)
    (c : Clq s σ) (n : ¬ Clq s σ') :
    ∃ (t : FPT) (f : Addr → Addr), Set.InjOn f {w | t.Occurs w} ∧ ¬ Clq s t ∧
      Clq s (t.readdress f) := by
  obtain ⟨π, θ, C, hf, rfl, rfl, g', g, e⟩ := st
  have e := plug_concl_cancel C g'.1 g.1 e
  have ga := Context.good g
  have gb := Context.good g'
  have ma := (Context.markFree_plug.mp k).2
  have mb := (Context.markFree_plug.mp k').2
  have iso := (S.sound π θ .hole trivial hf gb ga e).symm
  by_contra H
  refine n (context_case C h h' ma mb iso e.symm (fun hc => ?_) c)
  rcases redex_case hs ((S.rhs_rules π).trans hS) ga gb ma mb iso (inh_of_plug C h)
    (inh_of_plug C h') e.symm hc with r | ⟨⟨i, f⟩, m, r⟩
  · exact r
  have r' : Clq s (θ i) := by
    cases f with
    | none => exact r
    | some f =>
      by_contra q
      exact H ⟨θ i, f, S.raw_map π θ hf _ _ m, q, r⟩
  obtain ⟨⟨i', f'⟩, m', e'⟩ := List.mem_map.mp (S.rhs_idx π i (List.mem_map.mpr ⟨_, m, rfl⟩))
  simp only at e'
  subst e'
  obtain rfl : f' = none := (S.lhs_inPlace π).2 _ m'
  obtain ⟨E, eE⟩ := part (θ := θ) m'
  rw [eE]
  exact cc_plug E r'

end Raw

/-- **The hole.** The loss does happen: the hole of `RawWidth.width_two` carries the clique
and its raw copy does not. -/
theorem RawWidth.hole_lost : Clq 2 RawWidth.hole ∧
    ¬ Clq 2 (RawWidth.hole.readdress (Raw.swap RawWidth.i₀ RawWidth.j₀)) :=
  ⟨RawWidth.hole_clique, fun h => RawWidth.no_clique (cc_plug (.andR [0] _ .hole) h)⟩

end PWS.LKStar.Weak.Full
