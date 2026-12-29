import ProofsWithoutSyntax.LKStarFCollect

/-! # Structural facts about full excision

Three facts about `prune` used by Proposition G_F:

* the surviving subproof does not depend on the wire labels (`prune_label`);
* only the dead addresses that occur in the tree matter (`prune_local`);
* excision commutes with a readdressing that is injective and uniform on a
  set of addresses closed under prepending digits (`prune_readdress`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

/-! ## Independence of the labels -/

section Labels

variable {A A' : Part ι} {B B' : Part κ}

lemma Part.proof_eq_none {P : Part ι} (h : P.proof = none) : P = .zero := by
  cases P <;> simp_all [Part.proof]

lemma concl_of_proof (e : A.proof = B.proof) : A.concl = B.concl := by
  cases A <;> cases B <;> simp_all [Part.proof, Part.concl]

lemma unary_proof (e : A.proof = B.proof) (r : URule) (x : Addr) :
    (A.unary r x).proof = (B.unary r x).proof := by
  cases A <;> cases B <;> simp_all [Part.proof, Part.unary]

lemma rise_proof (e : A.proof = B.proof) (x : Addr) (c : ℕ) :
    (A.rise x c).proof = (B.rise x c).proof := by
  cases A <;> cases B <;> simp_all [Part.proof, Part.rise]

lemma join_proof (e : A.proof = B.proof) (d : A'.proof = B'.proof) :
    (A.join A').proof = (B.join B').proof := by
  cases A <;> cases B <;> cases A' <;> cases B' <;> simp_all [Part.proof, Part.join]

lemma pair_proof (e : A.proof = B.proof) (d : A'.proof = B'.proof) (x : Addr) :
    (A.pair x A').proof = (B.pair x B').proof := by
  cases A <;> cases B <;> cases A' <;> cases B' <;> simp_all [Part.proof, Part.pair]

lemma rebuild_proof (e : A.proof = B.proof) (r : URule) (x : Addr) (Γ : ASeq) :
    (A.rebuild r x Γ).proof = (B.rebuild r x Γ).proof := by
  have c := concl_of_proof e
  cases r <;> simp only [Part.rebuild, c] <;> split_ifs <;>
    first | exact e | exact unary_proof e _ _ | exact rise_proof e _ _

end Labels

/-- The subproof kept by excision does not depend on the labels of the wires. -/
theorem prune_label : ∀ (t : FPT) (f : t.Wire → ι) (g : t.Wire → κ) (S : Set Addr),
    (prune t f S).proof = (prune t g S).proof
  | .ax x y n, f, g, S => by simp only [prune]; split_ifs <;> rfl
  | .ident x y A, f, g, S => by simp only [prune]; split_ifs <;> rfl
  | .star, _, _, _ => rfl
  | .mark _ t, f, g, S => prune_label t f g S
  | .wk _ _ t, f, g, S => prune_label t f g S
  | .un r x t, f, g, S => rebuild_proof (prune_label t f g _) r x _
  | .mix p q, f, g, S => join_proof (prune_label p _ _ S) (prune_label q _ _ S)
  | .and x p q, f, g, S => by
    have e₁ := prune_label p (f ∘ Sum.inl) (g ∘ Sum.inl) (force S (0::x) (x ∈ S))
    have e₂ := prune_label q (f ∘ Sum.inr) (g ∘ Sum.inr) (force S (1::x) (x ∈ S))
    have e₃ := prune_label p (f ∘ Sum.inl) (g ∘ Sum.inl) (force S (0::x) True)
    have e₄ := prune_label q (f ∘ Sum.inr) (g ∘ Sum.inr) (force S (1::x) True)
    simp only [prune, concl_of_proof e₁, concl_of_proof e₂]
    split_ifs
    · exact join_proof e₁ e₄
    · exact join_proof e₃ e₂
    · exact pair_proof e₁ e₂ x

/-! ## Locality in the dead set -/

/-- Excision reads the dead set only at addresses that occur in the tree. -/
theorem prune_local : ∀ (t : FPT) (f : t.Wire → ι) {S S' : Set Addr},
    (∀ z, t.Occurs z → (z ∈ S ↔ z ∈ S')) → prune t f S = prune t f S'
  | .ax x y n, f, S, S', h => by
    simp only [prune, h x (.inl rfl), h y (.inr rfl)]
  | .ident x y A, f, S, S', h => by
    simp only [prune, h x (.inl rfl), h y (.inr rfl)]
  | .star, _, _, _, _ => rfl
  | .mark _ t, f, S, S', h => prune_local t f h
  | .wk _ _ t, f, S, S', h => prune_local t f fun z hz => h z (.inr hz)
  | .un r x t, f, S, S', h => by
    have e : prune t f (pull S r x) = prune t f (pull S' r x) := by
      apply prune_local t f
      intro z hz
      simp only [pull, Set.mem_ofPred_eq]
      split_ifs
      · exact h x (.inl rfl)
      · exact h z (.inr hz)
    simp only [prune, e]
  | .mix p q, f, S, S', h => by
    simp only [prune]
    rw [prune_local p _ fun z hz => h z (.inl hz), prune_local q _ fun z hz => h z (.inr hz)]
  | .and x p q, f, S, S', h => by
    have hx : (x ∈ S) = (x ∈ S') := propext (h x (.inl rfl))
    have fl : ∀ D : Prop, prune p (f ∘ Sum.inl) (force S (0::x) D) =
        prune p (f ∘ Sum.inl) (force S' (0::x) D) := fun D => by
      apply prune_local p
      intro z hz
      simp only [force, Set.mem_ofPred_eq]
      split_ifs
      · exact Iff.rfl
      · exact h z (.inr (.inl hz))
    have fr : ∀ D : Prop, prune q (f ∘ Sum.inr) (force S (1::x) D) =
        prune q (f ∘ Sum.inr) (force S' (1::x) D) := fun D => by
      apply prune_local q
      intro z hz
      simp only [force, Set.mem_ofPred_eq]
      split_ifs
      · exact Iff.rfl
      · exact h z (.inr (.inr hz))
    simp only [prune, hx, fl, fr]

lemma force_empty_false (z : Addr) : force ∅ z False = ∅ := by
  ext w; simp [force]

lemma pull_empty (r : URule) (x : Addr) : pull ∅ r x = ∅ := by
  ext w; simp [pull]

/-- A dead address that does not occur in the tree changes nothing. -/
lemma prune_force_absent {t : FPT} (f : t.Wire → ι) {z : Addr} (n : ¬ t.Occurs z) (D : Prop) :
    prune t f (force ∅ z D) = prune t f ∅ := by
  apply prune_local t f
  intro w hw
  have : w ≠ z := fun e => n (e ▸ hw)
  simp [force, this]

/-- A weakened address does not occur in the premise. -/
lemma FGood.not_occurs_wk {z : Addr} {A : Formula} {q : FPT} (h : FGood (.wk z A q)) :
    ¬ q.Occurs z := by
  intro o
  obtain ⟨y, hy, yz⟩ := FPT.exists_root h.1.1 o
  have ne : y ≠ z := fun e => hy (e ▸ h.1.2)
  have h1 : (FPT.wk z A q).concl y ≠ none := by simpa [FPT.concl, addRoot, ne] using hy
  have h2 : (FPT.wk z A q).concl z ≠ none := by simp [FPT.concl, addRoot]
  exact ne (h.2 y z h1 h2 yz)

/-! ## Readdressing -/

lemma readdress_comp (σ τ : Addr → Addr) (t : FPT) :
    (t.readdress σ).readdress τ = t.readdress (τ ∘ σ) := by
  induction t <;> simp_all [FPT.readdress]

lemma readdress_id' (t : FPT) : t.readdress _root_.id = t := by
  induction t <;> simp_all [FPT.readdress]

lemma readdress_occ {σ τ : Addr → Addr} {t : FPT} (o : t.Ordinary)
    (h : ∀ z, t.Occurs z → σ z = τ z) : t.readdress σ = t.readdress τ := by
  induction t with
  | ax x y n => simp [FPT.readdress, h x (.inl rfl), h y (.inr rfl)]
  | ident x y A => simp [FPT.readdress, h x (.inl rfl), h y (.inr rfl)]
  | un r x t ih =>
    simp [FPT.readdress, h x (.inl rfl), ih o fun z hz => h z (.inr hz)]
  | and x p q ihp ihq =>
    simp [FPT.readdress, h x (.inl rfl), ihp o.1 fun z hz => h z (.inr (.inl hz)),
      ihq o.2 fun z hz => h z (.inr (.inr hz))]
  | mix p q ihp ihq =>
    simp [FPT.readdress, ihp o.1 fun z hz => h z (.inl hz), ihq o.2 fun z hz => h z (.inr hz)]
  | wk x A t ih => simp [FPT.readdress, h x (.inl rfl), ih o fun z hz => h z (.inr hz)]
  | star => exact o.elim
  | mark _ _ _ => exact o.elim

lemma occurs_readdress (σ : Addr → Addr) {t : FPT} {z : Addr} (h : (t.readdress σ).Occurs z) :
    ∃ w, t.Occurs w ∧ σ w = z := by
  induction t with
  | ax x y n =>
    rcases h with rfl | rfl
    · exact ⟨x, .inl rfl, rfl⟩
    · exact ⟨y, .inr rfl, rfl⟩
  | ident x y A =>
    rcases h with rfl | rfl
    · exact ⟨x, .inl rfl, rfl⟩
    · exact ⟨y, .inr rfl, rfl⟩
  | un r x t ih =>
    rcases h with rfl | h
    · exact ⟨x, .inl rfl, rfl⟩
    · obtain ⟨w, hw, e⟩ := ih h; exact ⟨w, .inr hw, e⟩
  | and x p q ihp ihq =>
    rcases h with rfl | h | h
    · exact ⟨x, .inl rfl, rfl⟩
    · obtain ⟨w, hw, e⟩ := ihp h; exact ⟨w, .inr (.inl hw), e⟩
    · obtain ⟨w, hw, e⟩ := ihq h; exact ⟨w, .inr (.inr hw), e⟩
  | mix p q ihp ihq =>
    rcases h with h | h
    · obtain ⟨w, hw, e⟩ := ihp h; exact ⟨w, .inl hw, e⟩
    · obtain ⟨w, hw, e⟩ := ihq h; exact ⟨w, .inr hw, e⟩
  | wk x A t ih =>
    rcases h with rfl | h
    · exact ⟨x, .inl rfl, rfl⟩
    · obtain ⟨w, hw, e⟩ := ih h; exact ⟨w, .inr hw, e⟩
  | star => exact h.elim
  | mark _ t ih => exact ih h

/-- Rising a sole contraction copy is readdressing by `dropCopy`. -/
lemma rise_drop {r : FPT} {f : r.Wire → ι} {S : Set Addr} {a : Part ι} {x : Addr} {c : ℕ}
    (l : Result r f S a) (h : FGood (.un .ctr x r)) (n : a.concl (c::x) ≠ none)
    (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) :
    (a.rise x c).proof = a.proof.map (·.readdress (dropCopy x c)) := by
  have s := l.sole h n d
  cases a with
  | zero => rfl
  | tree u j =>
    simp only [Part.rise, Part.proof, Option.map_some, Option.some.injEq]
    exact (readdress_drop ⟨l.ok.1, l.inc h.un⟩ s).symm

/-- Occurrences in the surviving subproof. -/
def Occ (C : Set Addr) (a : Part ι) : Prop := ∀ u, a.proof = some u → ∀ z, u.Occurs z → z ∈ C

lemma Occ.zero (C : Set Addr) : Occ C (.zero : Part ι) := fun _ e => by cases e

section Closed

variable {C : Set Addr} (hC : ∀ y ∈ C, ∀ d : ℕ, d :: y ∈ C)
include hC

lemma mem_append_of_closed (l : Addr) {y : Addr} (hy : y ∈ C) : l ++ y ∈ C := by
  induction l with
  | nil => exact hy
  | cons d l ih => exact hC _ ih d

omit hC in
lemma Occ.unary {a : Part ι} (o : Occ C a) {x : Addr} (hx : x ∈ C) (r : URule) :
    Occ C (a.unary r x) := by
  intro u e z hz
  cases a with
  | zero => cases e
  | tree v j =>
    simp only [Part.unary, Part.proof, Option.some.injEq] at e
    subst e
    rcases hz with rfl | hz
    · exact hx
    · exact o v rfl z hz

lemma Occ.drop {a : Part ι} (o : Occ C a) {x : Addr} (hx : x ∈ C) (c : ℕ) {P : Part ι}
    (e : P.proof = a.proof.map (·.readdress (dropCopy x c))) : Occ C P := by
  intro u eu z hz
  rw [e] at eu
  cases hv : a.proof with
  | none => rw [hv] at eu; cases eu
  | some v =>
    rw [hv, Option.map_some, Option.some.injEq] at eu
    subst eu
    obtain ⟨w, hw, rfl⟩ := occurs_readdress _ hz
    by_cases m : c :: x <:+ w
    · obtain ⟨l, rfl⟩ := m
      rw [drop_append]
      exact mem_append_of_closed hC l hx
    · simp only [dropCopy, m, ite_false]
      exact o v hv w hw

omit hC in
lemma Occ.join {a b : Part ι} (oa : Occ C a) (ob : Occ C b) : Occ C (a.join b) := by
  intro u e z hz
  cases a <;> cases b <;> simp only [Part.join, Part.proof, Option.some.injEq,
    reduceCtorEq] at e
  · subst e; exact ob _ rfl z hz
  · subst e; exact oa _ rfl z hz
  · subst e
    rcases hz with hz | hz
    · exact oa _ rfl z hz
    · exact ob _ rfl z hz

omit hC in
lemma Occ.pair {a b : Part ι} (oa : Occ C a) (ob : Occ C b) {x : Addr} (hx : x ∈ C) :
    Occ C (a.pair x b) := by
  intro u e z hz
  cases a <;> cases b <;> simp only [Part.pair, Part.proof, Option.some.injEq,
    reduceCtorEq] at e
  subst e
  rcases hz with rfl | hz | hz
  · exact hx
  · exact oa _ rfl z hz
  · exact ob _ rfl z hz

lemma Occ.rebuild {t : FPT} {f : t.Wire → ι} {S : Set Addr} {a : Part ι}
    (l : Result t f S a) {r : URule} {x : Addr} (h : FGood (.un r x t)) (hx : x ∈ C)
    (o : Occ C a) (Γ : ASeq) : Occ C (a.rebuild r x Γ) := by
  cases r with
  | ctr =>
    simp only [Part.rebuild]
    by_cases h₁ : a.concl (2::x) = none <;> by_cases h₂ : a.concl (3::x) = none <;>
      simp only [h₁, h₂, ↓reduceIte]
    · exact o
    · exact o.drop hC hx 3 (rise_drop l h h₂ (by simp [Inputs, URule.digits, h₁]))
    · exact o.drop hC hx 2 (rise_drop l h h₁ (by simp [Inputs, URule.digits, h₂]))
    · exact o.unary hx _
  | _ => simp only [Part.rebuild]; split_ifs <;> first | exact o | exact o.unary hx _

/-- Excision only uses addresses of a closed set containing the occurrences. -/
theorem prune_occ : ∀ (t : FPT), FGood t → ∀ {f : t.Wire → ι}, Function.Injective f →
    ∀ (S : Set Addr), (∀ z, t.Occurs z → z ∈ C) → Occ C (prune t f S)
  | .ax x y n, _, f, _, S, ht => by
    simp only [prune]
    split_ifs
    · exact Occ.zero C
    · rintro u e z hz
      simp only [Part.proof, Option.some.injEq] at e
      subst e
      exact ht z hz
  | .ident x y A, _, f, _, S, ht => by
    simp only [prune]
    split_ifs
    · exact Occ.zero C
    · rintro u e z hz
      simp only [Part.proof, Option.some.injEq] at e
      subst e
      exact ht z hz
  | .star, _, _, _, _, _ => Occ.zero C
  | .mark _ t, h, f, hf, S, ht => prune_occ t h.mark hf S ht
  | .wk _ _ t, h, f, hf, S, ht => prune_occ t h.wk hf S fun z hz => ht z (.inr hz)
  | .un r x t, h, f, hf, S, ht =>
    Occ.rebuild hC (prune_result h.un hf _) h (ht x (.inl rfl))
      (prune_occ t h.un hf _ fun z hz => ht z (.inr hz)) _
  | .mix p q, h, f, hf, S, ht =>
    Occ.join (prune_occ p h.mix.1 (hf.comp Sum.inl_injective) S fun z hz => ht z (.inl hz))
      (prune_occ q h.mix.2 (hf.comp Sum.inr_injective) S fun z hz => ht z (.inr hz))
  | .and x p q, h, f, hf, S, ht => by
    have op := fun S => prune_occ p h.and.1 (hf.comp Sum.inl_injective) S
      fun z hz => ht z (.inr (.inl hz))
    have oq := fun S => prune_occ q h.and.2 (hf.comp Sum.inr_injective) S
      fun z hz => ht z (.inr (.inr hz))
    simp only [prune]
    split_ifs
    · exact (op _).join (oq _)
    · exact (op _).join (oq _)
    · exact (op _).pair (oq _) (ht x (.inl rfl))

end Closed

/-! ## Uniform readdressing -/

/-- `σ` is injective on `C`, commutes with prepending a digit there, and `C` is
closed under prepending digits. -/
structure Uni (σ : Addr → Addr) (C : Set Addr) : Prop where
  inj : Set.InjOn σ C
  cons : ∀ y ∈ C, ∀ d : ℕ, σ (d :: y) = d :: σ y
  closed : ∀ y ∈ C, ∀ d : ℕ, d :: y ∈ C

namespace Uni

variable {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C)
include U

lemma mem_append (l : Addr) {y : Addr} (hy : y ∈ C) : l ++ y ∈ C :=
  mem_append_of_closed U.closed l hy

lemma append (l : Addr) {y : Addr} (hy : y ∈ C) : σ (l ++ y) = l ++ σ y := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [List.cons_append, U.cons _ (U.mem_append l hy), ih, List.cons_append]

lemma eq_iff {y z : Addr} (hy : y ∈ C) (hz : z ∈ C) : σ y = σ z ↔ y = z :=
  ⟨fun e => U.inj hy hz e, congrArg σ⟩

lemma mem_inputs_iff {x z : Addr} (hx : x ∈ C) (hz : z ∈ C) (r : URule) :
    σ z ∈ Inputs r (σ x) ↔ z ∈ Inputs r x := by
  simp only [Inputs, mem_inputs]
  constructor
  · rintro ⟨d, hd, e⟩
    exact ⟨d, hd, (U.eq_iff hz (U.closed x hx d)).mp (by rw [U.cons x hx d]; exact e)⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, U.cons x hx d⟩

/-- Readdressing transports the conclusion. -/
lemma concl (t : FPT) (ht : ∀ z, t.Occurs z → z ∈ C) {z : Addr} (hz : z ∈ C) :
    (t.readdress σ).concl (σ z) = t.concl z := by
  induction t generalizing z with
  | ax p q n =>
    simp only [FPT.readdress, FPT.concl, axOp, U.eq_iff hz (ht p (.inl rfl)),
      U.eq_iff hz (ht q (.inr rfl))]
  | ident p q A =>
    simp only [FPT.readdress, FPT.concl, axOp, U.eq_iff hz (ht p (.inl rfl)),
      U.eq_iff hz (ht q (.inr rfl))]
  | un r x t ih =>
    have hx := ht x (.inl rfl)
    have ih' : ∀ {z}, z ∈ C → (t.readdress σ).concl (σ z) = t.concl z :=
      fun hz => ih (fun w hw => ht w (.inr hw)) hz
    have hin : ∀ d ∈ r.digits, (t.readdress σ).concl (d :: σ x) = t.concl (d :: x) :=
      fun d _ => by rw [← U.cons x hx d]; exact ih' (U.closed x hx d)
    have m := U.mem_inputs_iff hx hz r
    simp only [Inputs] at m
    simp only [FPT.readdress, FPT.concl, unOp, U.eq_iff hz hx, m, ih' hz,
      URule.fseq_shift r hin]
  | and x p q ihp ihq =>
    have hx := ht x (.inl rfl)
    have ip : ∀ {z}, z ∈ C → (p.readdress σ).concl (σ z) = p.concl z :=
      fun hz => ihp (fun w hw => ht w (.inr (.inl hw))) hz
    have iq : ∀ {z}, z ∈ C → (q.readdress σ).concl (σ z) = q.concl z :=
      fun hz => ihq (fun w hw => ht w (.inr (.inr hw))) hz
    have h0 : (p.readdress σ).concl (0 :: σ x) = p.concl (0 :: x) := by
      rw [← U.cons x hx 0]; exact ip (U.closed x hx 0)
    have h1 : (q.readdress σ).concl (1 :: σ x) = q.concl (1 :: x) := by
      rw [← U.cons x hx 1]; exact iq (U.closed x hx 1)
    have e0 : σ z = 0 :: σ x ↔ z = 0 :: x := by
      rw [← U.cons x hx 0]; exact U.eq_iff hz (U.closed x hx 0)
    have e1 : σ z = 1 :: σ x ↔ z = 1 :: x := by
      rw [← U.cons x hx 1]; exact U.eq_iff hz (U.closed x hx 1)
    simp only [FPT.readdress, FPT.concl, andOp, andSeq, andV, U.eq_iff hz hx, e0, e1, h0, h1,
      ip hz, iq hz]
  | mix p q ihp ihq =>
    simp only [FPT.readdress, FPT.concl, mixOp, ihp (fun w hw => ht w (.inl hw)) hz,
      ihq (fun w hw => ht w (.inr hw)) hz]
  | wk x A t ih =>
    simp only [FPT.readdress, FPT.concl, addRoot, U.eq_iff hz (ht x (.inl rfl)),
      ih (fun w hw => ht w (.inr hw)) hz]
  | star => rfl
  | mark _ t ih => exact ih ht hz

/-- `σ` commutes with dropping a contraction copy at an address of `C`. -/
lemma drop_comm {x z : Addr} (hx : x ∈ C) (hz : z ∈ C) (c : ℕ) :
    dropCopy (σ x) c (σ z) = σ (dropCopy x c z) := by
  have hc := U.closed x hx c
  by_cases m : c :: x <:+ z
  · obtain ⟨l, rfl⟩ := m
    rw [U.append l hc, U.cons x hx c, drop_append, drop_append, U.append l hx]
  · have n : ¬ c :: σ x <:+ σ z := by
      rintro ⟨l, e⟩
      apply m
      refine ⟨l, U.inj (U.mem_append l hc) hz ?_⟩
      rw [U.append l hc, U.cons x hx c, e]
    simp [dropCopy, m, n]

lemma readdress_drop_comm {u : FPT} (o : u.Ordinary) (hu : ∀ z, u.Occurs z → z ∈ C)
    {x : Addr} (hx : x ∈ C) (c : ℕ) :
    (u.readdress σ).readdress (dropCopy (σ x) c) = (u.readdress (dropCopy x c)).readdress σ := by
  rw [readdress_comp, readdress_comp]
  exact readdress_occ o fun z hz => U.drop_comm hx (hu z hz) c

end Uni

section Transport

variable {σ : Addr → Addr} {C : Set Addr}

/-- The readdressed part is the transport of the original part. -/
def Tr (σ : Addr → Addr) (A : Part κ) (a : Part ι) : Prop :=
  A.proof = a.proof.map (·.readdress σ)

variable {A B : Part κ} {a b : Part ι}

lemma Tr.concl (U : Uni σ C) (e : Tr σ A a) (o : Occ C a) {z : Addr} (hz : z ∈ C) :
    A.concl (σ z) = a.concl z := by
  cases a with
  | zero =>
    rw [Part.proof_eq_none e]; rfl
  | tree u j =>
    cases A with
    | zero => simp [Tr, Part.proof] at e
    | tree U' J =>
      simp only [Tr, Part.proof, Option.map_some, Option.some.injEq] at e
      subst e
      exact U.concl u (o u rfl) hz

lemma Tr.unary (e : Tr σ A a) (r : URule) (x : Addr) : Tr σ (A.unary r (σ x)) (a.unary r x) := by
  cases a <;> cases A <;> simp_all [Tr, Part.proof, Part.unary, FPT.readdress]

lemma Tr.join (e : Tr σ A a) (d : Tr σ B b) : Tr σ (A.join B) (a.join b) := by
  cases a <;> cases A <;> cases b <;> cases B <;>
    simp_all [Tr, Part.proof, Part.join, FPT.readdress]

lemma Tr.pair (e : Tr σ A a) (d : Tr σ B b) (x : Addr) : Tr σ (A.pair (σ x) B) (a.pair x b) := by
  cases a <;> cases A <;> cases b <;> cases B <;>
    simp_all [Tr, Part.proof, Part.pair, FPT.readdress]

lemma Tr.rise (U : Uni σ C) (e : Tr σ A a) (o : Occ C a) (pa : a.Plain) {x : Addr} (hx : x ∈ C)
    (c : ℕ) {t : FPT} {f : t.Wire → ι} {S : Set Addr} {t' : FPT} {f' : t'.Wire → κ}
    {S' : Set Addr} (l : Result t f S a) (l' : Result t' f' S' A)
    (h : FGood (.un .ctr x t)) (h' : FGood (.un .ctr (σ x) t'))
    (n : a.concl (c::x) ≠ none) (d : ∀ z ∈ Inputs .ctr x, z ≠ c::x → a.concl z = none) :
    Tr σ (A.rise (σ x) c) (a.rise x c) := by
  have cd : ∀ k : ℕ, A.concl (k :: σ x) = a.concl (k :: x) := fun k => by
    rw [← U.cons x hx k]; exact e.concl U o (U.closed x hx k)
  have n' : A.concl (c :: σ x) ≠ none := by rw [cd]; exact n
  have d' : ∀ z ∈ Inputs .ctr (σ x), z ≠ c :: σ x → A.concl z = none := by
    intro z hz ne
    obtain ⟨k, hk, rfl⟩ := mem_inputs.mp hz
    rw [cd]
    exact d _ (mem_inputs.mpr ⟨k, hk, rfl⟩) fun q => ne (by rw [List.cons.inj q |>.1])
  unfold Tr
  rw [rise_drop l' h' n' d', rise_drop l h n d, e]
  cases a with
  | zero => rfl
  | tree u j =>
    simp only [Part.proof, Option.map_some, Option.some.injEq]
    exact U.readdress_drop_comm pa (o u rfl) hx c

lemma Tr.rebuild (U : Uni σ C) (e : Tr σ A a) (o : Occ C a) (pa : a.Plain) {x : Addr}
    (hx : x ∈ C) {r : URule} {t : FPT} {f : t.Wire → ι} {S : Set Addr} {t' : FPT}
    {f' : t'.Wire → κ} {S' : Set Addr} (l : Result t f S a) (l' : Result t' f' S' A)
    (h : FGood (.un r x t)) (h' : FGood (.un r (σ x) t')) {Γ Γ' : ASeq}
    (hΓ : ∀ k : ℕ, Γ' (k :: σ x) = Γ (k :: x)) :
    Tr σ (A.rebuild r (σ x) Γ') (a.rebuild r x Γ) := by
  have cd : ∀ k : ℕ, A.concl (k :: σ x) = a.concl (k :: x) := fun k => by
    rw [← U.cons x hx k]; exact e.concl U o (U.closed x hx k)
  cases r with
  | ctr =>
    simp only [Part.rebuild, cd]
    by_cases h₁ : a.concl (2::x) = none <;> by_cases h₂ : a.concl (3::x) = none <;>
      simp only [h₁, h₂, ↓reduceIte]
    · exact e
    · exact e.rise U o pa hx 3 l l' h h' h₂ (by simp [Inputs, URule.digits, h₁])
    · exact e.rise U o pa hx 2 l l' h h' h₁ (by simp [Inputs, URule.digits, h₂])
    · exact e.unary _ x
  | _ =>
    simp only [Part.rebuild, cd, hΓ]
    split_ifs <;> first | exact e | exact e.unary _ x

lemma Tr.andPart {A A' B B' : Part κ} {a a' b b' : Part ι} {x : Addr}
    (eA : Tr σ A a) (eA' : Tr σ A' a') (eB : Tr σ B b) (eB' : Tr σ B' b')
    (c₀ : A.concl (0 :: σ x) = a.concl (0 :: x)) (c₁ : B.concl (1 :: σ x) = b.concl (1 :: x)) :
    Tr σ (if A.concl (0 :: σ x) = none then A.join B'
        else if B.concl (1 :: σ x) = none then A'.join B else A.pair (σ x) B)
      (if a.concl (0 :: x) = none then a.join b'
        else if b.concl (1 :: x) = none then a'.join b else a.pair x b) := by
  rw [c₀, c₁]
  split_ifs
  · exact eA.join eB'
  · exact eA'.join eB
  · exact eA.pair eB x

/-- **Excision commutes with uniform readdressing.** -/
theorem prune_readdress (U : Uni σ C) : ∀ (t : FPT), FGood t → FGood (t.readdress σ) →
    (∀ z, t.Occurs z → z ∈ C) → ∀ {f : t.Wire → ι} {f' : (t.readdress σ).Wire → κ},
    Function.Injective f → Function.Injective f' → ∀ {S S' : Set Addr},
    (∀ z ∈ C, z ∈ S ↔ σ z ∈ S') → Tr σ (prune (t.readdress σ) f' S') (prune t f S)
  | .ax x y n, _, _, ht, f, f', _, _, S, S', hS => by
    simp only [Tr, FPT.readdress, prune, hS x (ht x (.inl rfl)), hS y (ht y (.inr rfl))]
    split_ifs <;> rfl
  | .ident x y A, _, _, ht, f, f', _, _, S, S', hS => by
    simp only [Tr, FPT.readdress, prune, hS x (ht x (.inl rfl)), hS y (ht y (.inr rfl))]
    split_ifs <;> rfl
  | .star, _, _, _, _, _, _, _, _, _, _ => rfl
  | .mark _ t, h, h', ht, f, f', hf, hf', S, S', hS =>
    prune_readdress U t h.mark h'.mark ht hf hf' hS
  | .wk _ _ t, h, h', ht, f, f', hf, hf', S, S', hS =>
    prune_readdress U t h.wk h'.wk (fun z hz => ht z (.inr hz)) hf hf' hS
  | .un r x t, h, h', ht, f, f', hf, hf', S, S', hS => by
    have hx := ht x (.inl rfl)
    have ht' : ∀ z, t.Occurs z → z ∈ C := fun z hz => ht z (.inr hz)
    have hP : ∀ z ∈ C, z ∈ pull S r x ↔ σ z ∈ pull S' r (σ x) := by
      intro z hz
      simp only [pull, Set.mem_ofPred_eq, U.mem_inputs_iff hx hz r]
      split_ifs
      · exact hS x hx
      · exact hS z hz
    have e := prune_readdress U t h.un h'.un ht' hf hf' hP
    have hΓ : ∀ k : ℕ, (t.readdress σ).concl (k :: σ x) = t.concl (k :: x) := fun k => by
      rw [← U.cons x hx k]; exact U.concl t ht' (U.closed x hx k)
    exact e.rebuild U (prune_occ U.closed t h.un hf _ ht') (prune_plain _ _ _) hx
      (prune_result h.un hf _) (prune_result h'.un hf' _) h h' hΓ
  | .mix p q, h, h', ht, f, f', hf, hf', S, S', hS =>
    (prune_readdress U p h.mix.1 h'.mix.1 (fun z hz => ht z (.inl hz))
        (hf.comp Sum.inl_injective) (hf'.comp Sum.inl_injective) hS).join
      (prune_readdress U q h.mix.2 h'.mix.2 (fun z hz => ht z (.inr hz))
        (hf.comp Sum.inr_injective) (hf'.comp Sum.inr_injective) hS)
  | .and x p q, h, h', ht, f, f', hf, hf', S, S', hS => by
    have hx := ht x (.inl rfl)
    have hp : ∀ z, p.Occurs z → z ∈ C := fun z hz => ht z (.inr (.inl hz))
    have hq : ∀ z, q.Occurs z → z ∈ C := fun z hz => ht z (.inr (.inr hz))
    have hF : ∀ (k : ℕ) (D D' : Prop), (D ↔ D') →
        ∀ z ∈ C, z ∈ force S (k :: x) D ↔ σ z ∈ force S' (k :: σ x) D' := by
      intro k D D' hD z hz
      have ek : σ z = k :: σ x ↔ z = k :: x := by
        rw [← U.cons x hx k]; exact U.eq_iff hz (U.closed x hx k)
      simp only [force, Set.mem_ofPred_eq, ek]
      split_ifs
      · exact hD
      · exact hS z hz
    have Ep := fun (D D' : Prop) (hD : D ↔ D') => prune_readdress U p h.and.1 h'.and.1 hp
      (hf.comp (Sum.inl_injective (β := q.Wire)))
      (hf'.comp (Sum.inl_injective (β := (q.readdress σ).Wire))) (hF 0 D D' hD)
    have Eq := fun (D D' : Prop) (hD : D ↔ D') => prune_readdress U q h.and.2 h'.and.2 hq
      (hf.comp (Sum.inr_injective (α := p.Wire)))
      (hf'.comp (Sum.inr_injective (α := (p.readdress σ).Wire))) (hF 1 D D' hD)
    have op := prune_occ U.closed p h.and.1 (hf.comp (Sum.inl_injective (β := q.Wire)))
      (force S (0::x) (x ∈ S)) hp
    have oq := prune_occ U.closed q h.and.2 (hf.comp (Sum.inr_injective (α := p.Wire)))
      (force S (1::x) (x ∈ S)) hq
    have c₀ := (Ep _ _ (hS x hx)).concl U op (U.closed x hx 0)
    have c₁ := (Eq _ _ (hS x hx)).concl U oq (U.closed x hx 1)
    rw [U.cons x hx 0] at c₀
    rw [U.cons x hx 1] at c₁
    exact Tr.andPart (Ep _ _ (hS x hx)) (Ep _ _ Iff.rfl) (Eq _ _ (hS x hx)) (Eq _ _ Iff.rfl) c₀ c₁

end Transport

end PWS.LKStar.Weak.Full
