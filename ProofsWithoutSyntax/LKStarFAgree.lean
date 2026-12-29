import ProofsWithoutSyntax.LKStarFCollect

/-! # Full excision agrees with LK*W excision

On an embedded LK*W proof `ofW w`, the excision defined directly on full proofs
computes exactly `Weak.excise w`, its core `excCore` is the embedded `Weak.core w`, and
`gc (ofW w) = ofW (Weak.gc w)`. The labels of the surviving wires do not affect
which subproof is kept.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

/-- LK* proofs as full proofs. -/
def ofPT (u : PT) : FPT := ofW (strong u)

@[simp] lemma ofPT_ax (x y : Addr) (n : ℕ) : ofPT (.ax x y n) = .ax x y n := rfl
@[simp] lemma ofPT_un (r : URule) (x : Addr) (u : PT) : ofPT (.un r x u) = .un r x (ofPT u) := rfl
@[simp] lemma ofPT_and (x : Addr) (u v : PT) : ofPT (.and x u v) = .and x (ofPT u) (ofPT v) := rfl
@[simp] lemma ofPT_mix (u v : PT) : ofPT (.mix u v) = .mix (ofPT u) (ofPT v) := rfl

lemma ofPT_concl {u : PT} (h : u.WF) : (ofPT u).concl = u.concl := by
  rw [ofPT, ofW_concl ((strong_wf u).mpr h), strong_concl]

lemma ofPT_readdress (σ : Addr → Addr) (u : PT) : ofPT (u.readdress σ) = (ofPT u).readdress σ := by
  rw [ofPT, strong_readdress, ofW_readdress]; rfl

lemma bound_ofPT (u : PT) : bound (ofPT u) = Weak.bound u := by
  induction u <;> simp [bound, Weak.bound, *]

lemma promote_ofPT (u : PT) (x : Addr) (c : ℕ) : promote (ofPT u) x c = Weak.promote u x c := by
  simp [promote, Weak.promote, bound_ofPT]

section Agree

variable {A B : Part κ} {a b : Weak.Part ι}

lemma Part.proof_none {P : Part κ} (h : P.proof = none) : P = .zero := by
  cases P <;> simp_all [Part.proof]

lemma concl_agree (e : A.proof = a.proof.map ofPT) (ok : a.OK) : A.concl = a.concl := by
  cases a with
  | zero => rw [Part.proof_none e]; rfl
  | tree u j =>
    cases A with
    | zero => simp [Part.proof, Weak.Part.proof] at e
    | tree U J =>
      simp only [Part.proof, Weak.Part.proof, Option.map_some, Option.some.injEq] at e
      subst U
      exact ofPT_concl ok.1

lemma unary_agree (e : A.proof = a.proof.map ofPT) (r : URule) (x : Addr) :
    (A.unary r x).proof = (a.unary r x).proof.map ofPT := by
  cases a <;> cases A <;> simp_all [Part.proof, Weak.Part.proof, Part.unary, Weak.Part.unary]

lemma rise_agree (e : A.proof = a.proof.map ofPT) (x : Addr) (c : ℕ) :
    (A.rise x c).proof = (a.rise x c).proof.map ofPT := by
  cases a <;> cases A <;> simp_all [Part.proof, Weak.Part.proof, Part.rise, Weak.Part.rise]
  subst_vars
  rw [promote_ofPT, ofPT_readdress]

lemma join_agree (e : A.proof = a.proof.map ofPT) (d : B.proof = b.proof.map ofPT) :
    (A.join B).proof = (a.join b).proof.map ofPT := by
  cases a <;> cases A <;> cases b <;> cases B <;>
    simp_all [Part.proof, Weak.Part.proof, Part.join, Weak.Part.join]

lemma pair_agree (e : A.proof = a.proof.map ofPT) (d : B.proof = b.proof.map ofPT) (x : Addr) :
    (A.pair x B).proof = (a.pair x b).proof.map ofPT := by
  cases a <;> cases A <;> cases b <;> cases B <;>
    simp_all [Part.proof, Weak.Part.proof, Part.pair, Weak.Part.pair]

lemma rebuild_agree (e : A.proof = a.proof.map ofPT) (ok : a.OK) (r : URule) (x : Addr)
    (Γ : ASeq) : (A.rebuild r x Γ).proof = (a.rebuild r x Γ).proof.map ofPT := by
  have c := concl_agree e ok
  cases r <;> simp only [Part.rebuild, Weak.Part.rebuild, c] <;> split_ifs <;>
    first | exact e | exact unary_agree e _ _ | exact rise_agree e _ _

end Agree

/-- **Agreement of excision on LK*W proofs**, for any labellings. -/
theorem prune_ofW : ∀ {w : WPT}, WGood w → ∀ {f : w.Wire → ι}, Function.Injective f →
    ∀ (f' : (ofW w).Wire → κ) (S : Set Addr),
      (prune (ofW w) f' S).proof = (Weak.prune w f S).proof.map ofPT
  | .ax x y n, _, f, _, f', S => by
    simp only [ofW_ax, prune, Weak.prune]
    split_ifs <;> rfl
  | .wk x A w, h, f, hf, f', S => prune_ofW h.wk hf f' S
  | .un r x w, h, f, hf, f', S => by
    have i := prune_ofW h.un hf f' (pull S r x)
    have l := Weak.prune_result h.un hf (pull S r x)
    change ((prune (ofW w) f' (pull S r x)).rebuild r x (ofW w).concl).proof = _
    rw [ofW_concl h.un.1]
    exact rebuild_agree i l.ok r x _
  | .mix p q, h, f, hf, f', S =>
    join_agree (prune_ofW h.mix.1 (hf.comp Sum.inl_injective) (f' ∘ Sum.inl) S)
      (prune_ofW h.mix.2 (hf.comp Sum.inr_injective) (f' ∘ Sum.inr) S)
  | .and x p q, h, f, hf, f', S => by
    have hl := hf.comp (Sum.inl_injective (α := p.Wire) (β := q.Wire))
    have hr := hf.comp (Sum.inr_injective (α := p.Wire) (β := q.Wire))
    have i₁ := prune_ofW h.and.1 hl (f' ∘ Sum.inl) (force S (0::x) (x ∈ S))
    have i₂ := prune_ofW h.and.2 hr (f' ∘ Sum.inr) (force S (1::x) (x ∈ S))
    have i₃ := prune_ofW h.and.1 hl (f' ∘ Sum.inl) (force S (0::x) True)
    have i₄ := prune_ofW h.and.2 hr (f' ∘ Sum.inr) (force S (1::x) True)
    have c₁ := concl_agree i₁ (Weak.prune_result h.and.1 hl _).ok
    have c₂ := concl_agree i₂ (Weak.prune_result h.and.2 hr _).ok
    change (if (prune (ofW p) (f' ∘ Sum.inl) (force S (0::x) (x ∈ S))).concl (0::x) = none then
        (prune (ofW p) (f' ∘ Sum.inl) (force S (0::x) (x ∈ S))).join
          (prune (ofW q) (f' ∘ Sum.inr) (force S (1::x) True))
      else if (prune (ofW q) (f' ∘ Sum.inr) (force S (1::x) (x ∈ S))).concl (1::x) = none then
        (prune (ofW p) (f' ∘ Sum.inl) (force S (0::x) True)).join
          (prune (ofW q) (f' ∘ Sum.inr) (force S (1::x) (x ∈ S)))
      else (prune (ofW p) (f' ∘ Sum.inl) (force S (0::x) (x ∈ S))).pair x
          (prune (ofW q) (f' ∘ Sum.inr) (force S (1::x) (x ∈ S)))).proof = _
    simp only [Weak.prune, c₁, c₂]
    split_ifs
    · exact join_agree i₁ i₄
    · exact join_agree i₃ i₂
    · exact pair_agree i₁ i₂ x

theorem excise_ofW {w : WPT} (h : WGood w) (S : Set Addr) :
    excise (ofW w) S = (Weak.excise w S).map ofPT :=
  prune_ofW h Function.injective_id _root_.id S

theorem core_ofW {w : WPT} (h : WGood w) : excCore (ofW w) = ofPT (Weak.core w) := by
  have e := excise_ofW h ∅
  rw [← ε, ← Weak.ε, Weak.ε_core, ε_core (ofW_ordinary w)] at e
  exact Option.some.inj e

lemma ofW_restore (Γ : ASeq) (l : List Addr) (w : WPT) :
    ofW (Weak.restore Γ l w) = restore Γ l (ofW w) := by
  induction l generalizing w with
  | nil => rfl
  | cons z l ih => exact ih (Weak.put Γ z w)

/-- Garbage collection agrees with LK*W garbage collection. -/
theorem gc_ofW {w : WPT} (h : WGood w) : gc (ofW w) = ofW (Weak.gc w) := by
  have cw := ofW_concl h.1
  have cc : (excCore (ofW w)).concl = (Weak.core w).concl := by
    rw [core_ofW h]; exact ofPT_concl (Weak.core_proves h).1
  have ds : deadSet (ofW w) = Weak.deadSet w := by
    ext z
    rw [mem_dead, Weak.mem_dead, cw, cc]
  rw [gc, Weak.gc, ofW_restore, dead, Weak.dead, ds, cw, core_ofW h]
  rfl

end PWS.LKStar.Weak.Full
