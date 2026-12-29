import ProofsWithoutSyntax.LKStarHughesOrient
import ProofsWithoutSyntax.LKStarHughesSeparated

/-!
# When a Hughes result is a G8a result

Let both inputs pass through the cut literal. The hub of f1[f2] is Y inserted
into X, with extra copies of the couples that avoid the cut and lift alone.
Without such extras it is a result of G8a. With extras it can only be the
other orientation, and the conditions for that are determined here.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Ports (flip)

variable {Γ Δ Ω : ASeq} {i j : Addr} {x : ℕ} {s : Bool} {R : Addr → Prop} {κ : Type}

namespace Linking

variable {X : Linking Γ} {Y : Linking Δ} {U V : Linking Ω}

/-! ## Residual couples -/

/-- Some nonempty set of couples avoids the root i and lifts by itself. -/
def Residual (X : Linking Γ) (i : Addr) : Prop :=
  ∃ K : Set X.ι, K.Nonempty ∧ X.Lifts K ∧ ¬ X.Reaches K i

lemma rest_lifts {w : Within Γ Ω i} {L : Set {k | ∀ b, (X.loc (k,b)).1 ≠ i}} :
    (X.rest i w).Lifts L ↔ X.Lifts (Subtype.val '' L) := by
  refine carry_lifts.trans ⟨?_,?_⟩
  · intro h u m y a
    refine h m (fun e => ?_) a
    obtain ⟨k,_,q⟩ := m
    exact k.property u.2 (by rw [q]; exact a.1.trans e)
  · exact fun h u m y _ a => h m a

theorem residual_iff (w : Within Γ Ω i) : X.Residual i ↔ (X.rest i w).Lax := by
  rw [lax_iff]
  constructor
  · rintro ⟨K,⟨k,m⟩,h,n⟩
    have off (l) (m : l ∈ K) (b) : (X.loc (l,b)).1 ≠ i := fun e => n ⟨(l,b),m,e⟩
    refine ⟨({l | l.val ∈ K} : Set {k | ∀ b, (X.loc (k,b)).1 ≠ i}),⟨⟨k,off k m⟩,m⟩,
      rest_lifts.mpr ?_⟩
    convert h using 1
    ext l
    exact ⟨fun ⟨t,a,e⟩ => e ▸ a,fun a => ⟨⟨l,off l a⟩,a,rfl⟩⟩
  · rintro ⟨L,⟨k,m⟩,h⟩
    refine ⟨Subtype.val '' L,⟨k.val,k,m,rfl⟩,rest_lifts.mp h,?_⟩
    rintro ⟨u,⟨l,_,e⟩,r⟩
    exact l.property u.2 (by rw [e]; exact r)

lemma residual_extras (w : Within Γ Ω i) :
    X.Residual i ↔ 0 < Fintype.card (extras X i w).ι := by
  rw [residual_iff w,Fintype.card_pos_iff]
  exact ⟨fun ⟨k,m⟩ => ⟨⟨k,m⟩⟩,fun ⟨k⟩ => ⟨k.val,k.property⟩⟩

lemma loose_iff (h : Γ i = some (lit x s)) (k : X.ι) :
    k ∉ X.hits i s ↔ ∀ b, (X.loc (k,b)).1 ≠ i :=
  ⟨fun n b e => n (X.hits_complete h (k,b) e),fun h m => h s m⟩

/-- The loose couples lift alone if no edge joins them to a cut couple. -/
lemma loose_lifts (h : Γ i = some (lit x s)) (w : Within Γ Ω i) (l : X.Lifts Set.univ)
    (no : ∀ u v : Token X.ι, u.1 ∈ X.hits i s → v.1 ∉ X.hits i s → ¬ X.C.Adj u v) :
    (X.rest i w).Lifts Set.univ := by
  refine rest_lifts.mpr ?_
  rintro u ⟨k,_,e⟩ y a
  obtain ⟨v,_,c,d⟩ := l (Set.mem_univ u.1) a
  have n : u.1 ∉ X.hits i s := (loose_iff h _).mpr fun b => by rw [← e]; exact k.property b
  have m : v.1 ∉ X.hits i s := fun m => no v u m n c.symm
  exact ⟨v,⟨⟨v.1,(loose_iff h _).mp m⟩,trivial,rfl⟩,c,d⟩

lemma loose_card (h : Γ i = some (lit x s)) (w : Within Γ Ω i) :
    Fintype.card (X.rest i w).ι = X.loose i s :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun k => (loose_iff h k).symm)

/-- Cut couples and loose couples, when no edge joins them. -/
def parts (X : Linking Γ) (h : Γ i = some (lit x s)) (w : Within Γ Ω i)
    (no : ∀ u v : Token X.ι, u.1 ∈ X.hits i s → v.1 ∉ X.hits i s → ¬ X.C.Adj u v) :
    Halves X i (X.keep (X.hits i s)) i (X.rest i w) where
  e := Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · rintro (k|k) (l|l) e
      · exact congrArg _ (Subtype.ext e)
      · exact ((loose_iff h l.val).mpr l.property (Eq.subst (motive:=(· ∈ X.hits i s)) e
          k.property)).elim
      · exact ((loose_iff h k.val).mpr k.property (Eq.subst (motive:=(· ∈ X.hits i s)) e.symm
          l.property)).elim
      · exact congrArg _ (Subtype.ext e)
    · intro k
      by_cases m : k ∈ X.hits i s
      · exact ⟨.inl ⟨k,m⟩,rfl⟩
      · exact ⟨.inr ⟨k,(loose_iff h k).mp m⟩,rfl⟩)
  left := fun _ _ => Iff.rfl
  right := fun _ _ => Iff.rfl
  cross := fun u v => no (u.1.val,u.2) (v.1.val,v.2) u.1.property
    ((loose_iff h _).mpr v.1.property)
  port := fun _ => Iff.rfl
  over := fun _ _ => rfl
  free := fun u => u.1.property u.2
  keeps := fun _ => rfl

lemma empty_mix (V : Linking Ω) (h : IsEmpty U.ι) : (U.mix V).Iso V :=
  (mix_comm U V).trans (mix_empty V h)

lemma copies_empty [Fintype κ] (h : IsEmpty U.ι) : IsEmpty (copies κ U).ι :=
  ⟨fun k => h.false k.2⟩

/-! ## Counts of the extra parts -/

lemma tally_all (h : ∀ u, R (U.loc u).1) : U.tally R = 2 * Fintype.card U.ι := by
  unfold tally
  rw [Finset.sum_congr rfl fun u _ => ite_eq_left (h u)]
  simp [Token,mul_comm]

lemma tally_none (h : ∀ u, ¬ R (U.loc u).1) : U.tally R = 0 :=
  sum_zero fun u => ite_eq_right (h u)

lemma links_none (h : ∀ u, ¬ R (U.loc u).1) : U.links R = 0 :=
  sum_zero fun u => sum_zero fun _ => ite_eq_right fun a => h u a.2

lemma border_none (h : ∀ u, ¬ R (U.loc u).1) : U.border R = 0 :=
  sum_zero fun u => ite_eq_right fun a => h _ (a.1 u.2)

lemma border_closed (h : ∀ u, R (U.loc u).1) : U.border R = 0 :=
  sum_zero fun _ => ite_eq_right fun ⟨_,v,_,n⟩ => n (h (flip v))

lemma rest_own (w : Within Γ Ω i) (u : Token (X.rest i w).ι) :
    Own Γ i ((X.rest i w).loc u).1 := ⟨u.1.property u.2,(X.leaf (u.1.val,u.2)).live⟩

lemma extras_own (w : Within Γ Ω i) (u : Token (extras X i w).ι) :
    Own Γ i ((extras X i w).loc u).1 := rest_own w (u.1.val,u.2)

variable (g : Facing Γ Δ Ω i j x s)

/-- The hub of f1[f2] when every couple of X and Y lifts. -/
def first (X : Linking Γ) (Y : Linking Δ) (g : Facing Γ Δ Ω i j x s) : Linking Ω :=
  (X.insert Y g).mix ((copies (X.hits i s) (extras X i g.left)).mix (extras Y j g.right))

/-- Without extras the result is Y inserted into X. -/
theorem first_plain (a : ¬ X.Residual i) (b : ¬ Y.Residual j) :
    (first X Y g).Iso (X.insert Y g) := by
  rw [residual_extras g.left,not_lt,Nat.le_zero,Fintype.card_eq_zero_iff] at a
  rw [residual_extras g.right,not_lt,Nat.le_zero,Fintype.card_eq_zero_iff] at b
  exact (mix_congr (.refl _) (empty_mix _ (copies_empty a))).trans (mix_empty _ b)

/-- The result has the couples of Y inserted into X and all the extras. -/
theorem first_card : Fintype.card (first X Y g).ι = Fintype.card (X.insert Y g).ι +
    (X.through i s * Fintype.card (extras X i g.left).ι +
      Fintype.card (extras Y j g.right).ι) := by
  change Fintype.card ((X.insert Y g).ι ⊕ ((X.hits i s × (extras X i g.left).ι) ⊕
    (extras Y j g.right).ι)) = _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod]
  rfl

/-- With extras it is never the orientation that it extends. -/
theorem first_extends (hX : 0 < X.through i s) :
    (first X Y g).Iso (X.insert Y g) ↔ ¬ X.Residual i ∧ ¬ Y.Residual j := by
  refine ⟨fun e => ?_,fun h => first_plain g h.1 h.2⟩
  have k := e.card
  rw [first_card] at k
  rw [residual_extras g.left,residual_extras g.right]
  have a : X.through i s * Fintype.card (extras X i g.left).ι = 0 := by omega
  exact ⟨by have := (Nat.mul_eq_zero.mp a).resolve_left hX.ne'; omega,by omega⟩

/-! ## The exceptional case -/

/-- X has a loose couple, Y passes through the cut once more than X, the cut
couples of X have no edges, no loose part of Y lifts alone, and X passes
through the cut once or Y has only cut couples and no edges. -/
structure Crossed (X : Linking Γ) (Y : Linking Δ) (i j : Addr) (s : Bool) : Prop where
  loose : ∃ k, k ∉ X.hits i s
  count : Y.through j (!s) = X.through i s + 1
  free : ∀ u v : Token X.ι, u.1 ∈ X.hits i s → ¬ X.C.Adj u v
  clean : ¬ Y.Residual j
  once : X.through i s = 1 ∨ Y.Plain j (!s)

lemma keep_hits (X : Linking Γ) (k) : k ∈ (X.keep (X.hits i s)).hits i s := k.property

lemma keep_through (X : Linking Γ) :
    (X.keep (X.hits i s)).through i s = X.through i s :=
  Fintype.card_congr ⟨fun k => k.val,fun k => ⟨k,k.property⟩,fun _ => rfl,fun _ => rfl⟩

/-- Both results split off the same copies of the loose couples of X. -/
lemma crossed_split (l : X.Lifts Set.univ)
    (no : ∀ u v : Token X.ι, u.1 ∈ X.hits i s → v.1 ∉ X.hits i s → ¬ X.C.Adj u v)
    (count : Y.through j (!s) = X.through i s + 1) (clean : ¬ Y.Residual j) :
    ∃ W : Linking Ω, (first X Y g).Iso (((X.keep (X.hits i s)).insert Y g).mix W) ∧
      (Y.insert X g.swap).Iso ((Y.insert (X.keep (X.hits i s)) g.swap).mix W) := by
  have e₁ := insert_halves (X.parts g.first g.left no) (Halves.whole Y j) g g
  have e₂ := insert_halves (Halves.whole Y j) (X.parts g.first g.left no) g.swap g.swap
  have u := core_self (loose_lifts g.first g.left l no)
  rw [residual_extras g.right,not_lt,Nat.le_zero,Fintype.card_eq_zero_iff] at clean
  have ev : IsEmpty (void Ω).ι := inferInstance
  have ec : Fintype.card (Option (X.hits i s)) = Fintype.card (Y.hits j (!s)) := by
    rw [Fintype.card_option]; exact count.symm
  have more : (copies (Y.hits j (!s)) (X.rest i g.left)).Iso
      ((X.rest i g.left).mix (copies (X.hits i s) (X.rest i g.left))) :=
    (copies_congr (Fintype.equivOfCardEq ec).symm (.refl _)).trans (copies_option _)
  refine ⟨(X.rest i g.left).mix (copies (X.hits i s) (X.rest i g.left)),?_,?_⟩
  · refine (mix_congr (e₁.trans (mix_congr (.refl _) (empty_mix _ (copies_empty ev))))
      ((mix_congr (copies_congr (Equiv.refl _) u) (.refl _)).trans (mix_empty _ clean))).trans ?_
    exact mix_assoc _ _ _
  · exact e₂.trans (mix_congr (.refl _) ((mix_empty _ ev).trans more))

theorem crossed_iso (l : X.Lifts Set.univ) (hX : 0 < X.through i s) (h : Crossed X Y i j s) :
    (first X Y g).Iso (Y.insert X g.swap) := by
  obtain ⟨W,a,b⟩ := crossed_split g l (fun u v m _ => h.free u v m) h.count h.clean
  have turn : ((X.keep (X.hits i s)).insert Y g).Iso (Y.insert (X.keep (X.hits i s)) g.swap) := by
    refine orient g ?_ (.inr ⟨keep_hits X,fun u v => h.free (u.1.val,u.2) (v.1.val,v.2)
      u.1.property⟩) ?_ ?_
    · rw [keep_through]; exact h.once
    · rw [keep_through]; exact hX
    · rw [h.count]; omega
  exact a.trans ((mix_congr turn (.refl _)).trans b.symm)

lemma joined_zero (h : X.joined i s = 0) (u v : Token X.ι) (m : u.1 ∈ X.hits i s)
    (n : v.1 ∉ X.hits i s) : ¬ X.C.Adj u v := by
  intro a
  have k : Joined X i s v := ⟨n,u,a.symm,m⟩
  have q := Finset.sum_eq_zero_iff.mp h v (Finset.mem_univ v)
  rw [ite_eq_left k] at q
  exact one_ne_zero q

/-- With extras, f1[f2] is X inserted into Y exactly in the crossed case. -/
theorem crossed_iff (sep : Apart Γ Δ i j) (l : X.Lifts Set.univ) (hX : 0 < X.through i s)
    (hY : 0 < Y.through j (!s)) (some : X.Residual i ∨ Y.Residual j) :
    (first X Y g).Iso (Y.insert X g.swap) ↔ Crossed X Y i j s := by
  refine ⟨fun e => ?_,crossed_iso g l hX⟩
  have sep' : Apart Δ Γ j i := fun a b c d => sep c d a b
  have offX (u) : ¬ Own Δ j ((extras X i g.left).loc u).1 := fun h =>
    sep (extras_own g.left u).1 (extras_own g.left u).2 h.1 h.2
  have offY (u) : ¬ Own Γ i ((extras Y j g.right).loc u).1 := fun h =>
    sep h.1 h.2 (extras_own g.right u).1 (extras_own g.right u).2
  have ends : Y.ends j = Y.through j (!s) := ends_eq Y g.second
  have ends' : X.ends i = X.through i s := ends_eq X g.first
  -- tokens over the roots of X
  have TX := e.tally (Own Γ i)
  rw [first,tally_mix,tally_mix,tally_copies,tally_first g sep,tally_all (extras_own g.left),
    tally_none offY,tally_second g.swap sep',away_eq X g.first,ends] at TX
  -- tokens over the roots of Y
  have TY := e.tally (Own Δ j)
  rw [first,tally_mix,tally_mix,tally_copies,tally_second g sep,tally_all (extras_own g.right),
    tally_none offX,tally_first g.swap sep',away_eq Y g.second,ends'] at TY
  -- loose tokens of X joined to a cut couple
  have BX := e.border (Own Γ i)
  rw [first,border_mix,border_mix,border_copies,border_first g sep (ends ▸ hY),
    border_closed (extras_own g.left),border_none offY,border_second g.swap sep',
    Bool.not_not] at BX
  have some' := some
  rw [residual_extras g.left,residual_extras g.right] at some'
  change (2 * X.loose i s + X.through i s * Y.through j (!s)) + (X.through i s *
    (2 * Fintype.card (extras X i g.left).ι) + 0) =
      Y.through j (!s) * (2 * X.loose i s + X.through i s) at TX
  change X.through i s * (2 * Y.loose j (!s) + Y.through j (!s)) + (X.through i s * 0 +
    2 * Fintype.card (extras Y j g.right).ι) =
      2 * Y.loose j (!s) + Y.through j (!s) * X.through i s at TY
  change X.joined i s + (X.through i s * 0 + 0) = Y.through j (!s) * X.joined i s at BX
  have clean : ¬ Y.Residual j := by
    rw [residual_extras g.right]
    have k : X.through i s * (2 * Y.loose j (!s) + Y.through j (!s)) =
        2 * (X.through i s * Y.loose j (!s)) + Y.through j (!s) * X.through i s := by ring
    have := Nat.le_mul_of_pos_left (Y.loose j (!s)) hX
    omega
  have pos : 0 < Fintype.card (extras X i g.left).ι :=
    some'.resolve_right fun h => clean ((residual_extras g.right).mpr h)
  have grow : Y.through j (!s) * X.loose i s =
      X.loose i s + X.through i s * Fintype.card (extras X i g.left).ι := by
    have k : Y.through j (!s) * (2 * X.loose i s + X.through i s) =
        2 * (Y.through j (!s) * X.loose i s) + X.through i s * Y.through j (!s) := by ring
    have k' : X.through i s * (2 * Fintype.card (extras X i g.left).ι) =
        2 * (X.through i s * Fintype.card (extras X i g.left).ι) := by ring
    omega
  have more := Nat.mul_pos hX pos
  have two : 2 ≤ Y.through j (!s) := by
    by_contra n
    have : Y.through j (!s) = 1 := by omega
    rw [this] at grow
    omega
  have no := joined_zero (X:=X) (i:=i) (s:=s) (by
    have := Nat.mul_le_mul_right (X.joined i s) two
    omega)
  have size : Fintype.card (extras X i g.left).ι = X.loose i s :=
    (core_self (loose_lifts g.first g.left l no)).card.trans (loose_card g.first g.left)
  rw [size] at pos grow
  have count : Y.through j (!s) = X.through i s + 1 :=
    Nat.eq_of_mul_eq_mul_right pos (grow.trans (by ring))
  obtain ⟨W,a,b⟩ := crossed_split g l no count clean
  have e' := a.symm.trans (e.trans b)
  have T (R) : ((X.keep (X.hits i s)).insert Y g).tally R =
      (Y.insert (X.keep (X.hits i s)) g.swap).tally R := by
    have := e'.tally R
    rw [tally_mix,tally_mix] at this
    exact Nat.add_right_cancel this
  have E (R) : ((X.keep (X.hits i s)).insert Y g).links R =
      (Y.insert (X.keep (X.hits i s)) g.swap).links R := by
    have := e'.links R
    rw [links_mix,links_mix] at this
    exact Nat.add_right_cancel this
  have flat : (X.keep (X.hits i s)).Plain i s :=
    (plain_of_counts g sep hY (T _) (E _)).resolve_left (by omega)
  refine ⟨?_,count,?_,clean,?_⟩
  · obtain ⟨k⟩ := Fintype.card_pos_iff.mp pos
    exact ⟨k.val,k.property⟩
  · intro u v m c
    by_cases n : v.1 ∈ X.hits i s
    · exact flat.2 (⟨u.1,m⟩,u.2) (⟨v.1,n⟩,v.2) c
    · exact no u v m n c
  · have hX' : 0 < (X.keep (X.hits i s)).through i s := by rw [keep_through]; exact hX
    have q : (X.keep (X.hits i s)).through i s = 1 ∨ Y.Plain j (!s) := by
      cases s
      · exact plain_of_counts g.swap sep' hX' (T _).symm (E _).symm
      · exact plain_of_counts g.swap sep' hX' (T _).symm (E _).symm
    rwa [keep_through] at q

/-- When f1[f2] is a result of G8a. -/
theorem first_agrees (sep : Apart Γ Δ i j) (l : X.Lifts Set.univ) (hX : 0 < X.through i s)
    (hY : 0 < Y.through j (!s)) :
    (first X Y g).Iso (X.insert Y g) ∨ (first X Y g).Iso (Y.insert X g.swap) ↔
      (¬ X.Residual i ∧ ¬ Y.Residual j) ∨ Crossed X Y i j s := by
  by_cases some : X.Residual i ∨ Y.Residual j
  · rw [first_extends g hX,crossed_iff g sep l hX hY some]
  · have n := not_or.mp some
    exact iff_of_true (.inl ((first_extends g hX).mpr n)) (.inl n)

/-- In the crossed case the loose couples of X lift alone. -/
lemma Crossed.residual (h : Crossed X Y i j s) (e : Γ i = Option.some (lit x s))
    (w : Within Γ Ω i) (l : X.Lifts Set.univ) : X.Residual i := by
  rw [residual_extras w,(core_self (loose_lifts e w l fun u v m _ => h.free u v m)).card,
    loose_card e w]
  obtain ⟨k,n⟩ := h.loose
  exact Fintype.card_pos_iff.mpr ⟨⟨k,n⟩⟩

end Linking

end PWS.LKStar.Hughes
