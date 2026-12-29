import ProofsWithoutSyntax.LKStarUnitImageAddress
import ProofsWithoutSyntax.LKStarUnitImageTensors

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (impulse move_mass)

variable {V W ι κ : Type} {Γ : ASeq} {A B : Formula} {x y z : Addr}
  {G : SimpleGraph V} {P Q : V → Path → Prop} {D S : Set V}
  {N : NetAt ι} {t : PT}

/-! ## The total number of tensors in a finite forest -/

open PWS.LKStar.Units.Perm (URule annotate unOp andOp mixOp andNet andV ann_none)

def mass : Option (Val ι) → ℕ
  | some v => tensorCount v.1 v.2
  | none => 0

def total (N : NetAt ι) : ℕ := ∑ᶠ z, mass (N z)

lemma roots_finite (t : PT) : (rootsOf t.concl).Finite := by
  induction t with
  | one p => simp [rootsOf,Perm.PT.concl,Perm.oneOp]
  | ax p q n =>
    apply ((Set.finite_singleton p).insert q).subset
    intro z m
    by_contra b
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at b
    exact m (by simp [Perm.PT.concl,Perm.axOp,b.1,b.2])
  | un r x t ih =>
    apply (ih.insert x).subset
    intro z m
    by_contra b
    simp only [Set.mem_insert_iff,rootsOf,Set.mem_ofPred,ne_eq,not_or,not_not] at b
    exact m (by simp [Perm.PT.concl,unOp,b.1,b.2])
  | and x t u i j =>
    apply ((i.union j).insert x).subset
    intro z m
    by_contra b
    simp only [Set.mem_insert_iff,Set.mem_union,rootsOf,Set.mem_ofPred,ne_eq,not_or,not_not] at b
    exact m (by simp [Perm.PT.concl,andOp,b.1,b.2.1,b.2.2])
  | mix t u i j =>
    apply (i.union j).subset
    intro z m
    by_contra b
    simp only [Set.mem_union,rootsOf,Set.mem_ofPred,ne_eq,not_or,not_not] at b
    exact m (by simp [Perm.PT.concl,mixOp,b.1,b.2])

lemma finite_mass (t : PT) (f : t.Wire → ι) :
    Function.HasFiniteSupport (fun z => mass (Perm.annotate t f z)) := by
  apply (roots_finite t).subset
  intro z h b
  exact h (congrArg mass (ann_none b : Perm.annotate t f z = none))

lemma mass_ctr {v w : Val ι} (h : Perm.ctrVal v w ≠ none) :
    mass (Perm.ctrVal v w) = mass (some v) + mass (some w) := by
  obtain ⟨A,s⟩ := v
  obtain ⟨B,t⟩ := w
  by_cases e : B = A
  · subst B
    cases A with
    | lit => simp only [Perm.ctrVal, ↓reduceDIte, Perm.plusTree,mass,tensorCount]; rfl
    | disj | top | bot => simp [Perm.ctrVal,Perm.plusTree] at h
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
  | ax | one => exact inferInstanceAs (Finite Unit)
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
    Nat.card t.Wire = 1 + total (Perm.annotate t f) + Perm.mixes t := by
  induction t with
  | one x =>
    have z : total (Perm.annotate (.one x) f) = 0 := by
      refine Eq.trans ?_ (finsum_zero (α := Addr) (M := ℕ))
      apply finsum_congr
      intro w
      simp only [Perm.annotate, Perm.oneOp]
      split_ifs <;> rfl
    rw [z]
    exact Nat.card_unique (α := Unit)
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
    change Nat.card t.Wire = 1 + total (unOp r x (r.net x (Perm.annotate t f)) (Perm.annotate t f)) + Perm.mixes t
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
    rw [Nat.card_sum,ip h.1 (f ∘ Sum.inl),iq h.2.1 (f ∘ Sum.inr),z,Perm.mixes]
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
    rw [Nat.card_sum,ip hp (f ∘ Sum.inl),iq hq (f ∘ Sum.inr),z,Perm.mixes]
    unfold L R
    omega

end PWS.LKStar.Units.Image
