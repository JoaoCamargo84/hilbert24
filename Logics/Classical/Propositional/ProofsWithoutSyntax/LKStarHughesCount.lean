import ProofsWithoutSyntax.LKStarHughesCopies

/-!
# Counting over the roots of one input

Three numbers are invariant under isomorphism and additive on disjoint
unions: the tokens over a set of roots, the edges over it, and the tokens of
couples inside the set that have an edge to a couple leaving it.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Ports (flip flip_flip)

variable {Γ Δ Ω : ASeq} {i j : Addr} {x : ℕ} {s : Bool} {R : Addr → Prop} {κ : Type}

namespace Linking

variable {X : Linking Γ} {Y : Linking Δ} {U V : Linking Ω}

/-- The tokens over R. -/
def tally (R : Addr → Prop) (U : Linking Ω) : ℕ :=
  ∑ u : Token U.ι, if R (U.loc u).1 then 1 else 0

/-- The edges over R, each counted from both ends. -/
def links (R : Addr → Prop) (U : Linking Ω) : ℕ :=
  ∑ u : Token U.ι, ∑ v : Token U.ι, if U.C.Adj u v ∧ R (U.loc u).1 then 1 else 0

/-- The tokens of couples inside R with an edge to a couple that leaves R. -/
def Edgy (R : Addr → Prop) (U : Linking Ω) (u : Token U.ι) : Prop :=
  (∀ b, R (U.loc (u.1,b)).1) ∧ ∃ v, U.C.Adj u v ∧ ¬ R (U.loc (flip v)).1

def border (R : Addr → Prop) (U : Linking Ω) : ℕ :=
  ∑ u : Token U.ι, if Edgy R U u then 1 else 0

/-! ## Invariance and additivity -/

lemma sum_iso (e : U.ι ≃ V.ι) (F : Token U.ι → ℕ) (G : Token V.ι → ℕ)
    (h : ∀ u, F u = G (e u.1,u.2)) : ∑ u, F u = ∑ u, G u :=
  Fintype.sum_equiv (e.prodCongr (Equiv.refl Bool)) F G h

lemma ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then 1 else 0 : ℕ) = if q then 1 else 0 := by
  by_cases k : p <;> simp [k,← h]

theorem Iso.tally (h : U.Iso V) (R : Addr → Prop) : U.tally R = V.tally R := by
  obtain ⟨e,_,b⟩ := h
  exact sum_iso e _ _ fun u => ite_iff (by rw [b])

theorem Iso.links (h : U.Iso V) (R : Addr → Prop) : U.links R = V.links R := by
  obtain ⟨e,a,b⟩ := h
  exact sum_iso e _ _ fun u => sum_iso e _ _ fun v => ite_iff (and_congr (a u v) (by rw [b]))

theorem Iso.border (h : U.Iso V) (R : Addr → Prop) : U.border R = V.border R := by
  obtain ⟨e,a,b⟩ := h
  refine sum_iso e _ _ fun u => ite_iff (and_congr ?_ ⟨?_,?_⟩)
  · exact forall_congr' fun t => by rw [← b (u.1,t)]
  · rintro ⟨v,g,n⟩
    refine ⟨(e v.1,v.2),(a u v).mp g,?_⟩
    change ¬ R (V.loc (e (flip v).1,(flip v).2)).1
    rwa [b]
  · rintro ⟨v,g,n⟩
    refine ⟨(e.symm v.1,v.2),(a u _).mpr (by rwa [e.apply_symm_apply]),?_⟩
    rw [← b]
    change ¬ R (V.loc (e (e.symm v.1),!v.2)).1
    rwa [e.apply_symm_apply]

lemma sum_mix (F : Token (U.mix V).ι → ℕ) : ∑ u, F u =
    (∑ u : Token U.ι, F (.inl u.1,u.2)) + ∑ u : Token V.ι, F (.inr u.1,u.2) := by
  let E : Token U.ι ⊕ Token V.ι ≃ Token (U.mix V).ι :=
    { toFun := Sum.elim (fun u => (.inl u.1,u.2)) (fun u => (.inr u.1,u.2))
      invFun := fun u => match u with
        | (.inl k,b) => .inl (k,b)
        | (.inr k,b) => .inr (k,b)
      left_inv := by rintro (u|u) <;> rfl
      right_inv := by rintro ⟨k|k,b⟩ <;> rfl }
  rw [← Fintype.sum_equiv E (fun u => F (E u)) F fun _ => rfl,Fintype.sum_sum_type]
  rfl

lemma sum_zero {α : Type} [Fintype α] {F : α → ℕ} (h : ∀ a, F a = 0) : ∑ a, F a = 0 :=
  Finset.sum_eq_zero fun a _ => h a

lemma tally_mix (R : Addr → Prop) : (U.mix V).tally R = U.tally R + V.tally R := sum_mix _

lemma links_mix (R : Addr → Prop) : (U.mix V).links R = U.links R + V.links R := by
  refine (sum_mix _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun u _ => (sum_mix _).trans ?_
    refine (congrArg₂ (· + ·) rfl (sum_zero fun v => ite_eq_right fun h => h.1.1)).trans ?_
    exact Nat.add_zero _
  · refine Finset.sum_congr rfl fun u _ => (sum_mix _).trans ?_
    refine (congrArg₂ (· + ·) (sum_zero fun v => ite_eq_right fun h => h.1.1) rfl).trans ?_
    exact Nat.zero_add _

lemma border_mix (R : Addr → Prop) : (U.mix V).border R = U.border R + V.border R := by
  refine (sum_mix _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun u _ => ite_iff (and_congr Iff.rfl ⟨?_,?_⟩)
    · rintro ⟨⟨k|k,b⟩,a,n⟩
      · exact ⟨(k,b),a,n⟩
      · exact a.1.elim
    · rintro ⟨v,a,n⟩; exact ⟨(.inl v.1,v.2),a,n⟩
  · refine Finset.sum_congr rfl fun u _ => ite_iff (and_congr Iff.rfl ⟨?_,?_⟩)
    · rintro ⟨⟨k|k,b⟩,a,n⟩
      · exact a.1.elim
      · exact ⟨(k,b),a,n⟩
    · rintro ⟨v,a,n⟩; exact ⟨(.inr v.1,v.2),a,n⟩

variable [Fintype κ]

lemma sum_copies (F : Token (copies κ U).ι → ℕ) :
    ∑ u, F u = ∑ k : κ, ∑ u : Token U.ι, F ((k,u.1),u.2) := by
  let E : κ × Token U.ι ≃ Token (copies κ U).ι :=
    { toFun := fun u => ((u.1,u.2.1),u.2.2)
      invFun := fun u => (u.1.1,(u.1.2,u.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv E (fun u => F (E u)) F fun _ => rfl,Fintype.sum_prod_type]
  rfl

lemma sum_same (n : ℕ) : ∑ _k : κ, n = Fintype.card κ * n := by simp

lemma tally_copies (R : Addr → Prop) :
    (copies κ U).tally R = Fintype.card κ * U.tally R :=
  (sum_copies _).trans (sum_same (κ:=κ) (U.tally R))

lemma links_copies (R : Addr → Prop) :
    (copies κ U).links R = Fintype.card κ * U.links R := by
  refine (sum_copies _).trans (.trans ?_ (sum_same (κ:=κ) (U.links R)))
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => (sum_copies _).trans ?_
  rw [Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun v _ => ite_iff (and_congr (and_iff_right rfl) Iff.rfl)
  · intro l _ n
    exact sum_zero fun v => ite_eq_right fun h => n h.1.1.symm
  · exact fun n => (n (Finset.mem_univ k)).elim

lemma border_copies (R : Addr → Prop) :
    (copies κ U).border R = Fintype.card κ * U.border R := by
  refine (sum_copies _).trans (.trans ?_ (sum_same (κ:=κ) (U.border R)))
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ite_iff ?_
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨⟨⟨l,v⟩,b⟩,⟨_,a⟩,n⟩; exact ⟨(v,b),a,n⟩
  · rintro ⟨v,a,n⟩; exact ⟨((k,v.1),v.2),⟨rfl,a⟩,n⟩

omit [Fintype κ]

/-! ## The roots of one input -/

/-- The roots of Γ other than i. -/
def Own (Γ : ASeq) (i : Addr) (z : Addr) : Prop := z ≠ i ∧ Γ z ≠ none

/-- The two contexts have no root in common. -/
abbrev Apart (Γ Δ : ASeq) (i j : Addr) : Prop :=
  ∀ {z}, z ≠ i → Γ z ≠ none → z ≠ j → Δ z ≠ none → False

/-- The tokens over the root i. -/
def ends (X : Linking Γ) (i : Addr) : ℕ :=
  ∑ u : Token X.ι, if (X.loc u).1 = i then 1 else 0

/-- The number of couples that avoid the literal root i. -/
def loose (X : Linking Γ) (i : Addr) (s : Bool) : ℕ :=
  Fintype.card {k // k ∉ X.hits i s}

lemma hits_or_loose (X : Linking Γ) (i : Addr) (s : Bool) :
    Fintype.card (X.hits i s) + X.loose i s = Fintype.card X.ι :=
  (Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.sumCompl (· ∈ X.hits i s))) :)

lemma ends_eq (X : Linking Γ) (h : Γ i = some (lit x s)) :
    X.ends i = Fintype.card (X.hits i s) := by
  unfold ends
  rw [Fintype.sum_prod_type,Fintype.card_subtype,Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  have off : (X.loc (k,!s)).1 ≠ i := fun e => by
    have := (X.over_literal h e).2
    cases s <;> cases this
  have on : (X.loc (k,s)).1 = i ↔ k ∈ X.hits i s := Iff.rfl
  rw [Fintype.sum_bool]
  cases s
  · exact (congrArg₂ (· + ·) (ite_eq_right off) (ite_iff on)).trans (Nat.zero_add _)
  · exact (congrArg₂ (· + ·) (ite_iff on) (ite_eq_right off)).trans (Nat.add_zero _)

/-- Tokens away from i. -/
lemma ends_add (X : Linking Γ) (i : Addr) :
    X.ends i + (∑ u : Token X.ι, if (X.loc u).1 ≠ i then 1 else 0) = 2 * Fintype.card X.ι := by
  unfold ends
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun u _ => show ((if (X.loc u).1 = i then 1 else 0) +
      if (X.loc u).1 ≠ i then 1 else 0 : ℕ) = 1 by
        by_cases e : (X.loc u).1 = i <;> simp [e]]
  simp [Token,mul_comm]

/-! ## Counting after an insertion -/

lemma sum_slots {S : Set X.ι} (F : Token (Slots X Y S) → ℕ) : ∑ w, F w =
    (∑ k : {k // k ∉ S}, ∑ b : Bool, F (.inl k,b)) + ∑ k : S, ∑ v : Token Y.ι, F (copy k v) := by
  let E : ({k // k ∉ S} × Bool) ⊕ (S × Token Y.ι) ≃ Token (Slots X Y S) :=
    { toFun := Sum.elim (fun k => (.inl k.1,k.2)) (fun k => copy k.1 k.2)
      invFun := fun u => match u with
        | (.inl k,b) => .inl (k,b)
        | (.inr (k,v),b) => .inr (k,(v,b))
      left_inv := by rintro (u|u) <;> rfl
      right_inv := by rintro ⟨k|k,b⟩ <;> rfl }
  rw [← Fintype.sum_equiv E (fun u => F (E u)) F fun _ => rfl,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

lemma sum_slots_all {S : Set X.ι} (all : ∀ k, k ∈ S) (F : Token (Slots X Y S) → ℕ) :
    ∑ w, F w = ∑ k : S, ∑ v : Token Y.ι, F (copy k v) := by
  rw [sum_slots,sum_zero fun k => (k.property (all k.val)).elim,Nat.zero_add]

variable (g : Facing Γ Δ Ω i j x s) (sep : Apart Γ Δ i j)
include sep

lemma over_first {w : Token (Slots X Y (X.hits i s))} {u : Token X.ι}
    (e : origin Y (X.hits i s) j w = .inl u) :
    Own Γ i ((X.insert Y g).loc w).1 ∧ ¬ Own Δ j ((X.insert Y g).loc w).1 := by
  have r : (X.insert Y g).loc w = X.loc u := graft_loc_left (h:=g.graft X) e
  have n : (X.loc u).1 ≠ i := fun k =>
    (g.graft X).origin_left e (X.hits_complete g.first u k) (X.over_literal g.first k).2
  rw [r]
  exact ⟨⟨n,(X.leaf u).live⟩,fun k => sep n (X.leaf u).live k.1 k.2⟩

lemma over_second {w : Token (Slots X Y (X.hits i s))} {k : X.hits i s} {v : Token Y.ι}
    (e : origin Y (X.hits i s) j w = .inr (k,v)) :
    Own Δ j ((X.insert Y g).loc w).1 ∧ ¬ Own Γ i ((X.insert Y g).loc w).1 := by
  have r : (X.insert Y g).loc w = Y.loc v := graft_loc_right (h:=g.graft X) e
  have n := (origin_right e).1
  rw [r]
  exact ⟨⟨n,(Y.leaf v).live⟩,fun k => sep k.1 k.2 n (Y.leaf v).live⟩

lemma own_copy (k : X.hits i s) (v : Token Y.ι) :
    (Own Γ i ((X.insert Y g).loc (copy k v)).1 ↔ (Y.loc v).1 = j) ∧
      (Own Δ j ((X.insert Y g).loc (copy k v)).1 ↔ (Y.loc v).1 ≠ j) := by
  by_cases e : (Y.loc v).1 = j
  · have o := over_first g sep (origin_moved k e)
    exact ⟨iff_of_true o.1 e,iff_of_false o.2 (not_not.mpr e)⟩
  · have o := over_second g sep (origin_kept k e)
    exact ⟨iff_of_false o.2 e,iff_of_true o.1 e⟩

lemma own_old (k : {k // k ∉ X.hits i s}) (b : Bool) :
    Own Γ i ((X.insert Y g).loc (.inl k,b)).1 ∧ ¬ Own Δ j ((X.insert Y g).loc (.inl k,b)).1 :=
  over_first (Y:=Y) g sep (u:=(k.val,b)) rfl

/-- Over the roots of X the insertion has the loose couples of X, and one
token for every pair of hits. -/
theorem tally_first : (X.insert Y g).tally (Own Γ i) =
    2 * X.loose i s + Fintype.card (X.hits i s) * Y.ends j := by
  refine (sum_slots _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
      ite_eq_left (own_old (Y:=Y) g sep k b).1).trans ?_
    simp [loose,mul_comm]
  · rw [← sum_same]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ =>
      ite_iff (own_copy g sep k v).1

/-- Over the roots of Y it has one copy of Y without the cut tokens per hit. -/
theorem tally_second : (X.insert Y g).tally (Own Δ j) =
    Fintype.card (X.hits i s) * ∑ v : Token Y.ι, if (Y.loc v).1 ≠ j then 1 else 0 := by
  refine (sum_slots _).trans (.trans (congrArg₂ (· + ·) ?_ ?_) (Nat.zero_add _))
  · exact sum_zero fun k => sum_zero fun b => ite_eq_right (own_old (Y:=Y) g sep k b).2
  · rw [← sum_same]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ =>
      ite_iff (own_copy g sep k v).2

/-- All edges of a coupling. -/
def edges (X : Linking Γ) : ℕ := ∑ u : Token X.ι, ∑ v : Token X.ι, if X.C.Adj u v then 1 else 0

omit sep in
lemma isolated (h : Γ i = some (lit x s)) {u v : Token X.ι} (e : (X.loc u).1 = i) :
    ¬ X.C.Adj u v := fun a => literal_isolated h e (X.hom a)

theorem links_second : (X.insert Y g).links (Own Δ j) =
    Fintype.card (X.hits i s) * Y.edges := by
  refine (sum_slots _).trans (.trans (congrArg₂ (· + ·) ?_ ?_) (Nat.zero_add _))
  · exact sum_zero fun k => sum_zero fun b => sum_zero fun w =>
      ite_eq_right fun h => (own_old (Y:=Y) g sep k b).2 h.2
  · rw [← sum_same]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
    refine (sum_slots _).trans (.trans (congrArg₂ (· + ·) ?_ ?_) (Nat.zero_add _))
    · refine sum_zero fun l => sum_zero fun b => ite_eq_right fun h => ?_
      have n := (own_copy g sep k v).2.mp h.2
      exact graft_adj_cross (h:=g.graft X) (w:=(.inl l,b)) (u:=(l.val,b)) rfl
        (origin_kept k n) h.1.symm
    · rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun w _ => ite_iff ?_
        constructor
        · rintro ⟨a,b⟩
          have n := (own_copy g sep k v).2.mp b
          by_cases m : (Y.loc w).1 = j
          · exact (graft_adj_cross (h:=g.graft X) (origin_moved k m) (origin_kept k n)
              a.symm).elim
          · exact ((graft_adj_right (h:=g.graft X) (origin_kept k n) (origin_kept k m)).mp a).2
        · intro a
          have n : (Y.loc v).1 ≠ j := fun e => isolated g.second e a
          have m : (Y.loc w).1 ≠ j := fun e => isolated g.second e a.symm
          exact ⟨(graft_adj_right (h:=g.graft X) (origin_kept k n) (origin_kept k m)).mpr ⟨rfl,a⟩,
            (own_copy g sep k v).2.mpr n⟩
      · intro l _ ne
        refine sum_zero fun w => ite_eq_right fun ⟨a,b⟩ => ?_
        have n := (own_copy g sep k v).2.mp b
        by_cases m : (Y.loc w).1 = j
        · exact graft_adj_cross (h:=g.graft X) (origin_moved l m) (origin_kept k n) a.symm
        · exact ne ((graft_adj_right (h:=g.graft X) (origin_kept k n)
            (origin_kept l m)).mp a).1.symm
      · exact fun n => (n (Finset.mem_univ k)).elim

/-- If every couple of X is a hit, each edge of X becomes one edge for every
pair of hits of Y. -/
theorem links_first (all : ∀ k, k ∈ X.hits i s) : (X.insert Y g).links (Own Γ i) =
    X.edges * (Y.ends j * Y.ends j) := by
  let top (k : X.ι) : X.hits i s := ⟨k,all k⟩
  have shape (k l : X.hits i s) (v w : Token Y.ι) :
      ((X.insert Y g).C.Adj (copy k v) (copy l w) ∧ Own Γ i ((X.insert Y g).loc (copy k v)).1) ↔
        ((Y.loc v).1 = j ∧ (Y.loc w).1 = j) ∧ X.C.Adj (k.val,!s) (l.val,!s) := by
    constructor
    · rintro ⟨a,b⟩
      have n := (own_copy g sep k v).1.mp b
      by_cases m : (Y.loc w).1 = j
      · have a := (graft_adj_left (h:=g.graft X) (origin_moved k n) (origin_moved l m)).mp a
        rw [(Y.over_literal g.second n).2,(Y.over_literal g.second m).2] at a
        exact ⟨⟨n,m⟩,a⟩
      · exact (graft_adj_cross (h:=g.graft X) (origin_moved k n) (origin_kept l m) a).elim
    · rintro ⟨⟨n,m⟩,a⟩
      refine ⟨(graft_adj_left (h:=g.graft X) (origin_moved k n) (origin_moved l m)).mpr ?_,
        (own_copy g sep k v).1.mpr n⟩
      rwa [(Y.over_literal g.second n).2,(Y.over_literal g.second m).2]
  have own (F : Token X.ι → Token X.ι → Prop) [∀ u v, Decidable (F u v)]
      (h : ∀ u v, F u v → u.2 = !s ∧ v.2 = !s) :
      (∑ u : Token X.ι, ∑ v : Token X.ι, if F u v then 1 else 0) =
        ∑ k : X.ι, ∑ l : X.ι, if F (k,!s) (l,!s) then 1 else 0 := by
    have half (G : Token X.ι → ℕ) (h : ∀ u, u.2 = s → G u = 0) :
        ∑ u : Token X.ι, G u = ∑ k : X.ι, G (k,!s) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool]
      have z := h (k,s) rfl
      cases s
      · exact (congrArg₂ (· + ·) rfl z).trans (Nat.add_zero _)
      · exact (congrArg₂ (· + ·) z rfl).trans (Nat.zero_add _)
    rw [half _ fun u e => sum_zero fun v => ite_eq_right fun r => by
      have := (h u v r).1; rw [e] at this; cases s <;> cases this]
    refine Finset.sum_congr rfl fun k _ => half _ fun v e => ite_eq_right fun r => ?_
    have := (h _ v r).2; rw [e] at this; cases s <;> cases this
  have sign {u v : Token X.ι} (a : X.C.Adj u v) : u.2 = !s := by
    by_contra n
    have e : u.2 = s := by cases h : u.2 <;> cases k : s <;> simp_all
    have m : (X.loc (u.1,s)).1 = i := all u.1
    rw [← e] at m
    exact isolated g.first m a
  have total : X.edges = ∑ k : X.ι, ∑ l : X.ι, if X.C.Adj (k,!s) (l,!s) then 1 else 0 :=
    own (fun u v => X.C.Adj u v) fun u v a => ⟨sign a,sign a.symm⟩
  have pairs : Y.ends j * Y.ends j = ∑ v : Token Y.ι, ∑ w : Token Y.ι,
      if (Y.loc v).1 = j ∧ (Y.loc w).1 = j then 1 else 0 := by
    unfold ends
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases a : (Y.loc v).1 = j <;> by_cases b : (Y.loc w).1 = j <;> simp [a,b]
  let E : X.ι ≃ X.hits i s := ⟨top,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  calc (X.insert Y g).links (Own Γ i)
      = ∑ k : X.hits i s, ∑ v : Token Y.ι, ∑ l : X.hits i s, ∑ w : Token Y.ι,
          if ((Y.loc v).1 = j ∧ (Y.loc w).1 = j) ∧ X.C.Adj (k.val,!s) (l.val,!s)
          then 1 else 0 := by
        refine (sum_slots_all all _).trans ?_
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
        refine (sum_slots_all all _).trans ?_
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w _ =>
          ite_iff (shape k l v w)
    _ = ∑ k : X.hits i s, ∑ l : X.hits i s, (if X.C.Adj (k.val,!s) (l.val,!s) then 1 else 0) *
          (Y.ends j * Y.ends j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [pairs,Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases a : X.C.Adj (k.val,!s) (l.val,!s) <;> simp [a]
    _ = X.edges * (Y.ends j * Y.ends j) := by
        rw [total,Finset.sum_mul]
        refine (Fintype.sum_equiv E _ _ fun k => ?_).symm
        rw [Finset.sum_mul]
        exact Fintype.sum_equiv E _ _ fun l => rfl

/-- The tokens of loose couples with an edge to a hit. -/
def Joined (X : Linking Γ) (i : Addr) (s : Bool) (u : Token X.ι) : Prop :=
  u.1 ∉ X.hits i s ∧ ∃ v : Token X.ι, X.C.Adj u v ∧ v.1 ∈ X.hits i s

def joined (X : Linking Γ) (i : Addr) (s : Bool) : ℕ :=
  ∑ u : Token X.ι, if Joined X i s u then 1 else 0

omit sep in
/-- The other end of a hit is over a different root. -/
lemma mate_off (h : Γ i = some (lit x s)) {u : Token X.ι} (e : (X.loc u).1 = i) :
    (X.loc (flip u)).1 ≠ i := by
  intro k
  have a := (X.over_literal h e).2
  have b := (X.over_literal h k).2
  change (!u.2) = s at b
  rw [a] at b
  cases s <;> cases b

omit sep in
lemma mate_of_hit {u : Token X.ι} (m : u.1 ∈ X.hits i s)
    (n : (X.loc u).1 ≠ i) : (X.loc (flip u)).1 = i := by
  have e : u.2 ≠ s := fun e => n (by
    have : (X.loc (u.1,s)).1 = i := m
    rwa [← e] at this)
  have : (!u.2) = s := by cases h : u.2 <;> cases k : s <;> simp_all
  change (X.loc (u.1,!u.2)).1 = i
  rw [this]
  exact m

/-- Over the roots of X, only the loose couples of X can meet the border. -/
theorem border_first (live : 0 < Y.ends j) :
    (X.insert Y g).border (Own Γ i) = X.joined i s := by
  obtain ⟨z,ez⟩ : ∃ z : Token Y.ι, (Y.loc z).1 = j := by
    by_contra n
    push Not at n
    have : Y.ends j = 0 := sum_zero fun v => ite_eq_right (n v)
    omega
  have sz := (Y.over_literal g.second ez).2
  have inner (k : {k // k ∉ X.hits i s}) (b : Bool) :
      Edgy (Own Γ i) (X.insert Y g) (.inl k,b) ↔ Joined X i s (k.val,b) := by
    constructor
    · rintro ⟨_,⟨l|⟨l,v⟩,c⟩,a,n⟩
      · exact (n (own_old (Y:=Y) g sep l (!c)).1).elim
      · refine ⟨k.property,(l.val,c),?_,l.property⟩
        by_cases m : (Y.loc (v,c)).1 = j
        · exact (graft_adj_left (h:=g.graft X) (w:=(.inl k,b)) (u:=(k.val,b)) rfl
            (origin_moved (v:=(v,c)) l m)).mp a
        · exact (graft_adj_cross (h:=g.graft X) (w:=(.inl k,b)) (u:=(k.val,b)) rfl
            (origin_kept (v:=(v,c)) l m) a).elim
    · rintro ⟨_,v,a,m⟩
      refine ⟨fun c => (own_old (Y:=Y) g sep k c).1,copy ⟨v.1,m⟩ z,?_,?_⟩
      · refine (graft_adj_left (h:=g.graft X) (w:=(.inl k,b)) (u:=(k.val,b)) rfl
          (origin_moved _ ez)).mpr ?_
        have n : (X.loc v).1 ≠ i := fun e => isolated g.first e a.symm
        have e : v.2 = z.2 := by
          rw [sz]
          by_contra q
          have : v.2 = s := by cases h : v.2 <;> cases k : s <;> simp_all
          have w : (X.loc (v.1,s)).1 = i := m
          rw [← this] at w
          exact n w
        rw [← e]
        exact a
      · change ¬ Own Γ i ((X.insert Y g).loc (copy ⟨v.1,m⟩ (flip z))).1
        exact fun h => mate_off g.second ez ((own_copy g sep _ _).1.mp h)
  have outer (k : X.hits i s) (v : Token Y.ι) :
      ¬ Edgy (Own Γ i) (X.insert Y g) (copy k v) := by
    rintro ⟨h,_⟩
    have a := (own_copy g sep k (v.1,v.2)).1.mp (h v.2)
    exact mate_off g.second a ((own_copy g sep k (v.1,!v.2)).1.mp (h (!v.2)))
  refine (sum_slots _).trans ((congrArg₂ (· + ·) rfl (sum_zero fun k => sum_zero fun v =>
    ite_eq_right (outer k v))).trans ((Nat.add_zero _).trans ?_))
  unfold joined
  rw [Fintype.sum_prod_type,← Fintype.sum_subtype_add_sum_subtype (fun k => k ∉ X.hits i s)]
  refine (Nat.add_zero _).symm.trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ite_iff (inner k b)
  · exact (sum_zero fun k => sum_zero fun b => ite_eq_right fun h => k.property h.1).symm

/-- Over the roots of Y the border is that of Y, once per hit. -/
theorem border_second : (X.insert Y g).border (Own Δ j) =
    Fintype.card (X.hits i s) * Y.joined j (!s) := by
  refine (sum_slots _).trans (.trans (congrArg₂ (· + ·) ?_ ?_) (Nat.zero_add _))
  · exact sum_zero fun k => sum_zero fun b => ite_eq_right fun h =>
      (own_old (Y:=Y) g sep k b).2 (h.1 b)
  · refine .trans ?_ (sum_same (κ:=X.hits i s) (Y.joined j (!s)))
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ite_iff ?_
    constructor
    · rintro ⟨h,w,a,n⟩
      have off (b) : (Y.loc (v.1,b)).1 ≠ j := (own_copy g sep k (v.1,b)).2.mp (h b)
      refine ⟨off _,?_⟩
      have o := origin_kept (X:=X) (S:=X.hits i s) k (off v.2)
      cases q : origin Y (X.hits i s) j w with
      | inl u => exact (graft_adj_cross (h:=g.graft X) q o a.symm).elim
      | inr u =>
        obtain ⟨l,u⟩ := u
        obtain ⟨m,rfl⟩ := origin_right q
        obtain ⟨rfl,a'⟩ := (graft_adj_right (h:=g.graft X) o q).mp a
        refine ⟨u,a',?_⟩
        have : (Y.loc (flip u)).1 = j := by
          by_contra r
          exact n ((own_copy g sep k (flip u)).2.mpr r)
        exact Y.hits_complete g.second (flip u) this
    · rintro ⟨n,w,a,m⟩
      have off (b) : (Y.loc (v.1,b)).1 ≠ j := fun e =>
        n (Y.hits_complete g.second (v.1,b) e)
      have r : (Y.loc w).1 ≠ j := fun e => isolated g.second e a.symm
      refine ⟨fun b => (own_copy g sep k (v.1,b)).2.mpr (off b),copy k w,?_,?_⟩
      · exact (graft_adj_right (h:=g.graft X) (origin_kept k (off v.2)) (origin_kept k r)).mpr
          ⟨rfl,a⟩
      · change ¬ Own Δ j ((X.insert Y g).loc (copy k (flip w))).1
        rw [(own_copy g sep k (flip w)).2]
        exact not_not.mpr (mate_of_hit m r)

end Linking

end PWS.LKStar.Hughes
