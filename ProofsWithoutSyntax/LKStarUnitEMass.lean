import ProofsWithoutSyntax.LKStarUnitDImage
import ProofsWithoutSyntax.LKStarUnitImageMass

/-! G7e. The component sum and the exact Mix count of the wide core.

Contraction of constants merges two copies of a leaf with no tensor in
it, so the G7c balance between colours, tensors and Mix is unchanged. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Wide

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Image
open PWS.LKStar.Units.Image (shape)

variable {ι : Type} {A : Formula}

def tensorCount : (A : Formula) → Tree ι A → ℕ
  | .lit .., _ | .top, _ => 0
  | .bot, u => nomatch u
  | .disj A _, .left l => tensorCount A l
  | .disj _ B, .right r => tensorCount B r
  | .disj A B, .both l r => tensorCount A l + tensorCount B r
  | .conj A B, s => (s.terms.map fun w =>
      1 + (tensorCount A w.1 + tensorCount B w.2)).sum

section
variable [Finite ι] {H : SimpleGraph (Token ι)} {g k : Graph ι}

/-- Every tensor witness contributes one induced component at its
occurrence. A merge adds their counts at every depth. -/
theorem count_extract {t : Tree ι A} (p : Piece H (extract A t)) :
    localJoins H (shape A) (recs (extract A t)) = tensorCount A t := by
  induction A with
  | lit | top => rfl
  | bot => exact Empty.elim t
  | disj A B ih ik =>
    cases t with
    | left a =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) closed_empty).mp p
      rw [shape,localJoins,down_left,down_right,ih l.left,count_empty,Nat.add_zero,tensorCount]
    | right b =>
      rw [extract] at p ⊢
      have l := (piece_fork closed_empty (extract_closed B b)).mp p
      rw [shape,localJoins,down_left,down_right,ik l.right,count_empty,Nat.zero_add,tensorCount]
    | both a b =>
      rw [extract] at p ⊢
      have l := (piece_fork (extract_closed A a) (extract_closed B b)).mp p
      rw [shape,localJoins,down_left,down_right,ih l.left,ik l.right,tensorCount]
  | conj A B ih ik =>
    rw [extract] at p ⊢
    rw [tensorCount,shape]
    refine count_collect (α := Tree ι A × Tree ι B)
      (fun w => (extract_closed A w.1).fork (extract_closed B w.2) true) _ ?_ p
    rintro ⟨a,b⟩ h
    have q := (piece_fork (extract_closed A a) (extract_closed B b)).mp h
    rw [count_tensor q (extract_nonempty A a) (extract_nonempty B b),ih q.left,ik q.right]

end

open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val PT URule annotate unOp andOp mixOp
  andNet andV ann_none)
open PWS.LKStar.Image (impulse move_mass)

variable {κ : Type} {Γ : ASeq} {B : Formula} {x y z : Addr} {N : NetAt ι} {t : PT}

/-- Number of occurrences of Mix anywhere in an addressed proof. -/
def mixes : PT → ℕ
  | .one _ | .ax .. => 0
  | .un _ _ p => mixes p
  | .and _ p q => mixes p + mixes q
  | .mix p q => mixes p + mixes q + 1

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
    | top => simp only [Perm.ctrVal, ↓reduceDIte, Perm.plusTree]; rfl
    | disj | bot => simp [Perm.ctrVal,Perm.plusTree] at h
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
    Nat.card t.Wire = 1 + total (Perm.annotate t f) + mixes t := by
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
    change Nat.card t.Wire = 1 + total (unOp r x (r.net x (Perm.annotate t f)) (Perm.annotate t f)) + mixes t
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
    rw [Nat.card_sum,ip h.1 (f ∘ Sum.inl),iq h.2.1 (f ∘ Sum.inr),z,mixes]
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
    rw [Nat.card_sum,ip hp (f ∘ Sum.inl),iq hq (f ∘ Sum.inr),z,mixes]
    unfold L R
    omega

open PWS.LKStar.Units.Image (Annals Signing Covers JoinOK joins pairs singles row)

variable {X : Annals Γ}

theorem Decodes.joins_eq [Finite ι] {d : Signing X ι} (r : Decodes d N) :
    joins X = total N := by
  apply finsum_congr
  intro z
  cases e : N z with
  | none =>
    have eq : Γ z = none := by rw [← r.target,targetOf,e]; rfl
    rw [eq]
    rfl
  | some a =>
    rw [r.type e]
    change localJoins X.C (shape a.1) (row X.h z) = _
    rw [(d.transfer z).count,← (r.exactAt e).eq]
    exact count_extract (r.exactAt e).piece

theorem strong_balance (ht : Perm.Proves t Γ) (h : Realizes t X) :
    pairs X + singles X = 1 + joins X + mixes t := by
  obtain ⟨ι,d,f,r⟩ := (realizes_iff ht).mp h
  have := wires_finite t
  have := Finite.of_surjective _ f.surjective
  rw [d.card,← Nat.card_congr f,wire_balance ht.1 f,r.joins_eq]

/-- The exact Mix count of a wide strong proof is read off the graph. -/
theorem strong_image_mixes_iff (hi : Perm.Incomp Γ) (X : Annals Γ) (k : ℕ) :
    (∃ t, Perm.Proves t Γ ∧ mixes t = k ∧ Realizes t X) ↔
    Covers X ∧ JoinOK X ∧ pairs X + singles X = 1 + joins X + k := by
  constructor
  · rintro ⟨t,h,rfl,r⟩
    obtain ⟨c,j⟩ := (strong_image_iff hi X).mp ⟨t,h,r⟩
    exact ⟨c,j,strong_balance h r⟩
  · rintro ⟨c,j,k⟩
    obtain ⟨t,h,r⟩ := (strong_image_iff hi X).mpr ⟨c,j⟩
    have b := strong_balance h r
    exact ⟨t,h,by omega,r⟩

end PWS.LKStar.Units.Structural.Wide
