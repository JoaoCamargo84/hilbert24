import ProofsWithoutSyntax.LKStarShortestCore
import ProofsWithoutSyntax.LKStarG6MFMass

/-!
# Reading shortest lengths from a decoded expansion forest

The recursive score below uses only the shapes of the expansions.
Names of wires have no effect. The outer sum is over the addressed roots.
-/

noncomputable section
open scoped Classical
namespace PWS.LKStar.Shortest
open Perm Weak Image PWS.LKStar.Formula

variable {ι : Type} {t : PT} {x : Addr} {N : NetAt ι}
  {v w : Val ι} {Γ : ASeq} {X : Annals Γ}

/-- At a sum with m terms, m-1 contractions each contribute two units. -/
def score : (A : Formula) → Tree ι A → ℕ
  | .lit .., s => 2 * (s.terms.card - 1)
  | .disj A _, .left l => score A l + 1
  | .disj _ B, .right r => score B r + 1
  | .disj A B, .both l r => score A l + score B r + 2
  | .conj A B, s =>
    (s.terms.map fun t => score A t.1 + score B t.2 + 1).sum + 2 * (s.terms.card - 1)

def slot : Option (Val ι) → ℕ
  | none => 0
  | some a => score a.1 a.2

def forest (N : NetAt ι) := ∑ᶠ z, slot (N z)

lemma finite_slot (t : PT) (f : t.Wire → ι) :
    Function.HasFiniteSupport (fun z => slot (Perm.annotate t f z)) := by
  apply (roots_finite t).subset
  intro z h b
  exact h (congrArg slot (ann_none b : Perm.annotate t f z = none))

lemma plus_card {α : Type} (s t : Expansion α) :
    2 * ((s.terms + t.terms).card - 1) =
    2 * (s.terms.card - 1) + 2 * (t.terms.card - 1) + 2 := by
  have := Multiset.card_pos.mpr s.nonempty
  have := Multiset.card_pos.mpr t.nonempty
  rw [Multiset.card_add]
  omega

lemma slot_ctr (h : ctrVal v w ≠ none) :
    slot (ctrVal v w) = slot (some v) + slot (some w) + 2 := by
  obtain ⟨A,s⟩ := v
  obtain ⟨B,t⟩ := w
  by_cases e : B = A
  · subst B
    cases A with
    | lit =>
      simp only [ctrVal, ↓reduceDIte, plusTree,Option.map,slot,score,Expansion.plus]
      exact plus_card s t
    | disj => simp [ctrVal,plusTree] at h
    | conj A B =>
      simp only [ctrVal, ↓reduceDIte, plusTree,Option.map,slot,score,Expansion.plus,
        Multiset.map_add,Multiset.sum_add]
      have := plus_card s t
      omega
  · simp [ctrVal,e] at h

lemma slot_un {r : URule} (b : r.net x N ≠ none) (n : N x = none)
    (hf : Function.HasFiniteSupport (fun z => slot (N z)))
    (hg : Function.HasFiniteSupport (fun z => slot (unOp r x (r.net x N) N z))) :
    forest (unOp r x (r.net x N) N) = forest N + fee r := by
  unfold forest
  cases r with
  | or₀ B =>
    refine move_mass hf hg x (0::x) (0::x) (slot (N (0::x))) 0 1 ?_
    intro w
    by_cases e : w = x
    · subst w
      cases m : N (0::x) <;> simp [unOp,impulse,URule.net,m,n,slot,score] at b ⊢
    by_cases d : w = 0::x <;> simp [unOp,impulse,URule.digits,e,d,slot]
  | or₁ A =>
    refine move_mass hf hg x (1::x) (1::x) (slot (N (1::x))) 0 1 ?_
    intro w
    by_cases e : w = x
    · subst w
      cases m : N (1::x) <;> simp [unOp,impulse,URule.net,m,n,slot,score] at b ⊢
    by_cases d : w = 1::x <;> simp [unOp,impulse,URule.digits,e,d,slot]
  | or₂ =>
    refine move_mass hf hg x (0::x) (1::x) (slot (N (0::x))) (slot (N (1::x))) 2 ?_
    intro w
    by_cases e : w = x
    · subst w
      cases m : N (0::x) <;> cases k : N (1::x) <;>
        simp [unOp,impulse,URule.net,m,n,k,slot,score] at b ⊢
    by_cases d : w = 0::x
    · subst w; simp [unOp,impulse,URule.digits,slot]
    by_cases l : w = 1::x <;> simp [unOp,impulse,URule.digits,e,d,l,slot]
  | ctr =>
    refine move_mass hf hg x (2::x) (3::x) (slot (N (2::x))) (slot (N (3::x))) 2 ?_
    intro w
    by_cases e : w = x
    · subst w
      simp [unOp,impulse,n,show slot (ι := ι) none = 0 from rfl]
      cases m : N (2::x) <;> cases k : N (3::x) <;>
        simp [URule.net,m,k] at b ⊢
      exact slot_ctr b
    by_cases d : w = 2::x
    · subst w; simp [unOp,impulse,URule.digits,slot]
    by_cases l : w = 3::x <;> simp [unOp,impulse,URule.digits,e,d,l,slot]

lemma slot_mix {L R : NetAt ι} (d : Perm.Disj L R) (z : Addr) :
    slot (mixOp L R z) = slot (L z) + slot (R z) := by
  rcases d z with e|e <;> simp [mixOp,e,slot]

lemma slot_and {L R : NetAt ι} (d : Perm.Disj L R) (l : L (0::x) ≠ none)
    (r : R (1::x) ≠ none) (a : L x = none) (b : R x = none)
    (hf : Function.HasFiniteSupport (fun z => slot (L z)))
    (hk : Function.HasFiniteSupport (fun z => slot (R z)))
    (hg : Function.HasFiniteSupport (fun z => slot (andOp x (andNet x L R) L R z))) :
    forest (andOp x (andNet x L R) L R) = forest L + forest R + 1 := by
  unfold forest
  rw [← finsum_add_distrib hf hk]
  refine move_mass (f := fun z => slot (L z) + slot (R z)) (hf.add hk) hg
    x (0::x) (1::x) (slot (L (0::x))) (slot (R (1::x))) 1 ?_
  intro w
  by_cases e : w = x
  · subst w
    obtain ⟨v,v₀⟩ := Option.ne_none_iff_exists'.mp l
    obtain ⟨u,u₁⟩ := Option.ne_none_iff_exists'.mp r
    simp [andOp,andNet,andV,v₀,u₁,a,b,impulse,slot,Perm.andVal,score,
      Expansion.one,add_comm]
  by_cases i : w = 0::x
  · subst w
    simp [andOp,impulse,slot,(d _).resolve_left l]
  by_cases j : w = 1::x
  · subst w
    simp [andOp,impulse,slot,(d _).resolve_right r]
  simpa [andOp,impulse,e,i,j,mixOp] using slot_mix d w

/-- Labelling the axioms in any way yields the same total charge. -/
theorem score_proof (h : t.WF) (f : t.Wire → ι) :
    forest (Perm.annotate t f) = toll 0 (strong t) := by
  induction t with
  | ax x y a =>
    refine Eq.trans ?_ (finsum_zero (α := Addr) (M := ℕ))
    apply finsum_congr
    intro z
    simp only [Perm.annotate,axOp]
    split_ifs <;> simp [slot,score,Expansion.one]
  | un r x t ih =>
    change t.Wire → ι at f
    have b : r.net x (Perm.annotate t f) ≠ none := by
      have e : (fun z => (Perm.annotate t f z).map Sigma.fst) = t.concl :=
        funext (fst_annotate t f)
      intro bad
      have m := congrArg (Option.map Sigma.fst) bad
      rw [fst_net,e] at m
      exact h.2.1 m
    have hu := slot_un b (ann_none h.2.2) (finite_slot t f) (finite_slot (.un r x t) f)
    change forest (unOp r x (r.net x (Perm.annotate t f)) (Perm.annotate t f)) = _
    rw [hu,ih h.1 f]
    rfl
  | mix p q ip iq =>
    let L := Perm.annotate p (f ∘ Sum.inl)
    let R := Perm.annotate q (f ∘ Sum.inr)
    have d : Perm.Disj L R := fun z => (h.2.2 z).imp ann_none ann_none
    have z : forest (mixOp L R) = forest L + forest R :=
      (finsum_congr (slot_mix d)).trans
        (finsum_add_distrib (finite_slot p _) (finite_slot q _))
    change forest (mixOp L R) = _
    rw [z]
    unfold L R
    rw [ip h.1,iq h.2.1]
    rfl
  | and x p q ip iq =>
    let L := Perm.annotate p (f ∘ Sum.inl)
    let R := Perm.annotate q (f ∘ Sum.inr)
    obtain ⟨hp,hq,a,b,c,d,j⟩ := h
    have e : Perm.Disj L R := fun z => (j z).imp ann_none ann_none
    have z := slot_and e (mt annotate_eq_none.mp a) (mt annotate_eq_none.mp b)
      (ann_none c) (ann_none d) (finite_slot p _) (finite_slot q _) (finite_slot (.and x p q) f)
    change forest (andOp x (andNet x L R) L R) = _
    rw [z]
    unfold L R
    rw [ip hp,iq hq]
    rfl

/-- The formula is read from the input sequent and its expansion forest. -/
def price (Γ : ASeq) (N : NetAt ι) := width Γ + forest N - 1

theorem price_eq {u : WPT} (h : WProves u Γ) (f : (core u).Wire → ι) :
    price Γ (Perm.annotate (core u) f) = MixFree.nodes (gc u) := by
  have r (l : List Addr) (w : WPT) : toll 0 (restore u.concl l w) = toll 0 w := by
    induction l generalizing w with
    | nil => rfl
    | cons z l ih => exact ih (put u.concl z w)
  have eq : toll 0 (gc u) = toll 0 (strong (core u)) := r _ _
  rw [price,score_proof (core_proves h.good).1,← eq,toll_eq,Nat.zero_mul,Nat.add_zero,
    ← weak_account h.gc,Nat.add_sub_cancel]

/-- For *any* decoding of a given graph, the forest formula is attained and
bounds every representative, including those carrying unused axioms. -/
theorem forest_minimum [Finite ι] (hi : Incomp Γ) (hf : (rootsOf Γ).Finite)
    (d : Signing X ι) (r : Decodes d.C d.tips N) :
    IsLeast (weakLengths true X) (price Γ N) := by
  obtain ⟨t,f,h,m⟩ := sequentialize_all (d.ready hi r) r.used
  have sub (z) : t.concl z = none ∨ t.concl z = Γ z := by
    rw [h.2.1,targetOf]
    cases n : N z with
    | none => exact .inl rfl
    | some a => exact .inr (r.type n).symm
  obtain ⟨u,hu,k⟩ := restore_core hi hf h.1 sub
  subst t
  have i := iso_of_core hu rfl d f (m.symm ▸ r)
  rw [← m,price_eq hu,gc_size]
  exact weak_minimum hu i (.inl rfl)

/-- Every finite graph in the LK*W image has such an expansion.
No minimum over derivations occurs on the right of the price formula. -/
theorem decoded_minimum (hi : Incomp Γ) (hf : (rootsOf Γ).Finite) (j : JoinOK X) :
    ∃ (d : Signing X (Quotient X.colouring)) (N : NetAt (Quotient X.colouring)),
      Decodes d.C d.tips N ∧ IsLeast (weakLengths true X) (price Γ N) := by
  obtain ⟨d,N,_,r,_⟩ := (reconstruction X hi).mp j
  exact ⟨d,N,r,forest_minimum hi hf d r⟩

end PWS.LKStar.Shortest
