import ProofsWithoutSyntax.LKStarG6MFTensors

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image
open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (WPT WProves WGood)

variable {V W ι κ : Type} {Γ : ASeq} {A B : Formula} {x y z : Addr}
  {G : SimpleGraph V} {P Q : V → Path → Prop} {D S : Set V}
  {N : NetAt ι} {t : PT} {p : WPT} {X Y : Annals Γ}

/-! ## The total number of tensors in a finite forest -/

open Perm (URule annotate unOp andOp mixOp andNet andV ann_none)

def mass : Option (Val ι) → ℕ
  | some v => tensorCount v.1 v.2
  | none => 0

def total (N : NetAt ι) : ℕ := ∑ᶠ z, mass (N z)

lemma finite_mass (t : PT) (f : t.Wire → ι) :
    Function.HasFiniteSupport (fun z => mass (Perm.annotate t f z)) := by
  apply (roots_finite t).subset
  intro z h b
  exact h (congrArg mass (ann_none b : Perm.annotate t f z = none))

def impulse (x : Addr) (n : ℕ) (z : Addr) := if z = x then n else 0

lemma impulse_fin (x : Addr) (n : ℕ) : Function.HasFiniteSupport (impulse x n) := by
  apply (Set.finite_singleton x).subset
  intro z h
  by_contra b
  exact h (ite_eq_right b)

lemma impulse_sum (x : Addr) (n : ℕ) : finsum (impulse x n) = n := by
  rw [finsum_eq_single (impulse x n) x (fun _ h => ite_eq_right h)]
  simp [impulse]

/-- Account for both consumed inputs by adding their weights back
to the output. For a single input take the second weight zero. -/
lemma move_mass {f g : Addr → ℕ} (hf : Function.HasFiniteSupport f)
    (hg : Function.HasFiniteSupport g) (x y z : Addr) (a b c : ℕ)
    (e : ∀ w, g w + impulse y a w + impulse z b w = f w + impulse x (a+b+c) w) :
    finsum g = finsum f + c := by
  have eq := finsum_congr e
  rw [finsum_add_distrib (f := fun w => g w + impulse y a w) (hg.add (impulse_fin y a))
      (impulse_fin z b), finsum_add_distrib hg (impulse_fin y a),
      finsum_add_distrib hf (impulse_fin x _),impulse_sum,impulse_sum,impulse_sum] at eq
  change finsum g + a + b = finsum f + (a+b+c) at eq
  omega

lemma mass_ctr {v w : Val ι} (h : Perm.ctrVal v w ≠ none) :
    mass (Perm.ctrVal v w) = mass (some v) + mass (some w) := by
  obtain ⟨A,s⟩ := v
  obtain ⟨B,t⟩ := w
  by_cases e : B = A
  · subst B
    cases A with
    | lit => simp only [Perm.ctrVal, ↓reduceDIte, Perm.plusTree,mass,tensorCount]; rfl
    | disj => simp [Perm.ctrVal,Perm.plusTree] at h
    | conj A B =>
      simp only [Perm.ctrVal, ↓reduceDIte, Perm.plusTree]
      change tensorCount (.conj A B) (ι := ι) (Expansion.plus s t) = _
      simp only [mass,tensorCount,Expansion.plus,Multiset.map_add,Multiset.sum_add]
  · simp [Perm.ctrVal,e] at h

lemma mass_un {r : URule} (b : r.net x N ≠ none) (n : N x = none)
    (hf : Function.HasFiniteSupport (fun z => mass (N z)))
    (hg : Function.HasFiniteSupport (fun z => mass (unOp r x (r.net x N) N z))) :
    total (unOp r x (r.net x N) N) = total N := by
  unfold total
  cases r with
  | or₀ B =>
    refine move_mass hf hg x (0::x) (0::x) (mass (N (0::x))) 0 0 ?_
    intro w
    by_cases e : w = x
    · subst w
      cases m : N (0::x) <;> simp [unOp,impulse,URule.net,m,n,mass,tensorCount]
    by_cases d : w = 0::x <;> simp [unOp,impulse,URule.digits,e,d,mass]
  | or₁ A =>
    refine move_mass hf hg x (1::x) (1::x) (mass (N (1::x))) 0 0 ?_
    intro w
    by_cases e : w = x
    · subst w
      cases m : N (1::x) <;> simp [unOp,impulse,URule.net,m,n,mass,tensorCount]
    by_cases d : w = 1::x <;> simp [unOp,impulse,URule.digits,e,d,mass]
  | or₂ =>
    refine move_mass hf hg x (0::x) (1::x) (mass (N (0::x))) (mass (N (1::x))) 0 ?_
    intro w
    by_cases e : w = x
    · subst w
      cases m : N (0::x) <;> cases k : N (1::x) <;>
        simp [unOp,impulse,URule.net,m,n,k,mass,tensorCount] at b ⊢
    by_cases d : w = 0::x
    · subst w; simp [unOp,impulse,URule.digits,mass]
    by_cases l : w = 1::x <;> simp [unOp,impulse,URule.digits,e,d,l,mass]
  | ctr =>
    refine move_mass hf hg x (2::x) (3::x) (mass (N (2::x))) (mass (N (3::x))) 0 ?_
    intro w
    by_cases e : w = x
    · subst w
      simp [unOp,impulse,n,show mass (ι := ι) none = 0 from rfl]
      cases m : N (2::x) <;> cases k : N (3::x) <;>
        simp [URule.net,m,k] at b ⊢
      exact mass_ctr b
    by_cases d : w = 2::x
    · subst w; simp [unOp,impulse,URule.digits,mass]
    by_cases l : w = 3::x <;> simp [unOp,impulse,URule.digits,e,d,l,mass]

lemma mass_mix {L R : NetAt ι} (d : Perm.Disj L R) (z : Addr) :
    mass (mixOp L R z) = mass (L z) + mass (R z) := by
  rcases d z with e|e <;> simp [mixOp,e,mass]

lemma mass_and {L R : NetAt ι} (d : Perm.Disj L R) (l : L (0::x) ≠ none)
    (r : R (1::x) ≠ none) (a : L x = none) (b : R x = none)
    (hf : Function.HasFiniteSupport (fun z => mass (L z)))
    (hk : Function.HasFiniteSupport (fun z => mass (R z)))
    (hg : Function.HasFiniteSupport (fun z => mass (andOp x (andNet x L R) L R z))) :
    total (andOp x (andNet x L R) L R) = total L + total R + 1 := by
  unfold total
  rw [← finsum_add_distrib hf hk]
  refine move_mass (f := fun z => mass (L z) + mass (R z)) (hf.add hk) hg
    x (0::x) (1::x) (mass (L (0::x))) (mass (R (1::x))) 1 ?_
  intro w
  by_cases e : w = x
  · subst w
    obtain ⟨v,v₀⟩ := Option.ne_none_iff_exists'.mp l
    obtain ⟨u,u₁⟩ := Option.ne_none_iff_exists'.mp r
    simp [andOp,andNet,andV,v₀,u₁,a,b,impulse,mass,Perm.andVal,tensorCount,
      Expansion.one,add_comm]
  by_cases i : w = 0::x
  · subst w
    simp [andOp,impulse,mass,(d _).resolve_left l]
  by_cases j : w = 1::x
  · subst w
    simp [andOp,impulse,mass,(d _).resolve_right r]
  simpa [andOp,impulse,e,i,j,mixOp] using mass_mix d w

lemma wires_finite (t : PT) : Finite t.Wire := by
  induction t with
  | ax => exact inferInstanceAs (Finite Unit)
  | un _ _ _ ih => exact ih
  | and _ p q i j | mix p q i j =>
    have ip : Finite p.Wire := i
    have iq : Finite q.Wire := j
    let _ := Fintype.ofFinite p.Wire
    let _ := Fintype.ofFinite q.Wire
    exact Finite.of_fintype (p.Wire ⊕ q.Wire)

/-- Each binary node is an actual tensor or Mix. Every unary rule
preserves the total, independently of the wire labelling. -/
theorem wire_balance (h : t.WF) (f : t.Wire → ι) :
    Nat.card t.Wire = 1 + total (Perm.annotate t f) + MixFree.mixes t := by
  induction t with
  | ax x y a =>
    have z : total (Perm.annotate (.ax x y a) f) = 0 := by
      refine Eq.trans ?_ (finsum_zero (α := Addr) (M := ℕ))
      apply finsum_congr
      intro w
      simp only [Perm.annotate, Perm.axOp]
      split_ifs <;> rfl
    rw [z]
    exact Nat.card_unique (α := Unit)
  | un r x t ih =>
    change t.Wire → ι at f
    have b : r.net x (Perm.annotate t f) ≠ none := by
      have e : (fun z => (Perm.annotate t f z).map Sigma.fst) = t.concl :=
        funext (Perm.fst_annotate t f)
      intro bad
      have m := congrArg (Option.map Sigma.fst) bad
      rw [Perm.fst_net,e] at m
      exact h.2.1 m
    have hu := mass_un b (ann_none h.2.2) (finite_mass t f) (finite_mass (.un r x t) f)
    change Nat.card t.Wire = 1 + total (unOp r x (r.net x (Perm.annotate t f)) (Perm.annotate t f)) + MixFree.mixes t
    rw [hu]
    exact ih h.1 f
  | mix p q ip iq =>
    let L := Perm.annotate p (f ∘ Sum.inl)
    let R := Perm.annotate q (f ∘ Sum.inr)
    have d : Perm.Disj L R := fun z => (h.2.2 z).imp ann_none ann_none
    have z : total (mixOp L R) = total L + total R :=
      (finsum_congr (mass_mix d)).trans
        (finsum_add_distrib (finite_mass p _) (finite_mass q _))
    have := wires_finite p
    have := wires_finite q
    change Nat.card (p.Wire ⊕ q.Wire) = 1 + total (mixOp L R) + _
    rw [Nat.card_sum,ip h.1 (f ∘ Sum.inl),iq h.2.1 (f ∘ Sum.inr),z,MixFree.mixes]
    unfold L R
    omega
  | and x p q ip iq =>
    let L := Perm.annotate p (f ∘ Sum.inl)
    let R := Perm.annotate q (f ∘ Sum.inr)
    obtain ⟨hp,hq,a,b,c,d,j⟩ := h
    have e : Perm.Disj L R := fun z => (j z).imp ann_none ann_none
    have z := mass_and e (mt Perm.annotate_eq_none.mp a) (mt Perm.annotate_eq_none.mp b)
      (ann_none c) (ann_none d) (finite_mass p _) (finite_mass q _) (finite_mass (.and x p q) f)
    have := wires_finite p
    have := wires_finite q
    change Nat.card (p.Wire ⊕ q.Wire) = 1 + total (andOp x (andNet x L R) L R) + _
    rw [Nat.card_sum,ip hp (f ∘ Sum.inl),iq hq (f ∘ Sum.inr),z,MixFree.mixes]
    unfold L R
    omega

end PWS.LKStar.Image
