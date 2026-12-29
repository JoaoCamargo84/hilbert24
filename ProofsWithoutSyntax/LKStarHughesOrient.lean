import ProofsWithoutSyntax.LKStarHughesCount
import ProofsWithoutSyntax.LKStarHughesLiteral

/-!
# When the two orientations agree

Both inputs pass through the cut literal, X with m couples and Y with n.
Inserting Y into X and X into Y gives isomorphic couplings iff m = 1 or Y
has only cut couples and no edges, and n = 1 or X has only cut couples and
no edges.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Ports (flip)

variable {Γ Δ Ω : ASeq} {i j : Addr} {x : ℕ} {s : Bool}

namespace Linking

variable {X : Linking Γ} {Y : Linking Δ}

/-- Every couple passes through the cut literal, and there are no edges. -/
def Plain (X : Linking Γ) (i : Addr) (s : Bool) : Prop :=
  (∀ k, k ∈ X.hits i s) ∧ ∀ u v, ¬ X.C.Adj u v

/-- The number of couples through the literal root i. -/
def through (X : Linking Γ) (i : Addr) (s : Bool) : ℕ := Fintype.card (X.hits i s)

lemma through_one (h : X.through i s = 1) (k l : X.hits i s) : k = l :=
  Fintype.card_le_one_iff.mp h.le k l

lemma edges_zero (h : X.edges = 0) (u v : Token X.ι) : ¬ X.C.Adj u v := by
  intro a
  have p := (Finset.sum_eq_zero_iff.mp h) u (Finset.mem_univ u)
  have q := (Finset.sum_eq_zero_iff.mp p) v (Finset.mem_univ v)
  rw [ite_eq_left a] at q
  exact one_ne_zero q

lemma loose_zero (h : X.loose i s = 0) (k : X.ι) : k ∈ X.hits i s := by
  by_contra n
  exact (Fintype.card_eq_zero_iff.mp h).false ⟨k,n⟩

/-- Tokens of X away from i, by couples. -/
lemma away_eq (X : Linking Γ) (h : Γ i = some (lit x s)) :
    (∑ u : Token X.ι, if (X.loc u).1 ≠ i then 1 else 0) = 2 * X.loose i s + X.through i s := by
  have add := X.ends_add i
  have all := X.hits_or_loose i s
  rw [ends_eq X h] at add
  change X.through i s + _ = _ at add
  change X.through i s + _ = _ at all
  omega

lemma square_zero {n e : ℕ} (h : 2 ≤ n) (k : e * (n * n) = n * e) : e = 0 := by
  have a : e * (n * n) = n * (n * e) := by ring
  have b := Nat.mul_le_mul_right (n * e) h
  have c : n * e = 0 := by omega
  exact (Nat.mul_eq_zero.mp c).resolve_left (by omega)

variable (g : Facing Γ Δ Ω i j x s)

/-- Equal counts over the roots of X leave two cases. -/
theorem plain_of_counts (sep : Apart Γ Δ i j) (live : 0 < Y.through j (!s))
    (T : (X.insert Y g).tally (Own Γ i) = (Y.insert X g.swap).tally (Own Γ i))
    (E : (X.insert Y g).links (Own Γ i) = (Y.insert X g.swap).links (Own Γ i)) :
    Y.through j (!s) = 1 ∨ X.Plain i s := by
  have sep' : Apart Δ Γ j i := fun a b c d => sep c d a b
  rw [tally_first g sep,tally_second g.swap sep',ends_eq Y g.second,away_eq X g.first] at T
  change 2 * X.loose i s + X.through i s * Y.through j (!s) =
    Y.through j (!s) * (2 * X.loose i s + X.through i s) at T
  by_cases one : Y.through j (!s) = 1
  · exact .inl one
  have two : 2 ≤ Y.through j (!s) := by omega
  have k : Y.through j (!s) * (2 * X.loose i s + X.through i s) =
      2 * (Y.through j (!s) * X.loose i s) + X.through i s * Y.through j (!s) := by ring
  have l := Nat.mul_le_mul_right (X.loose i s) two
  have z : X.loose i s = 0 := by omega
  have all := loose_zero z
  rw [links_first g sep all,links_second g.swap sep',ends_eq Y g.second] at E
  exact .inr ⟨all,edges_zero (square_zero two E)⟩

/-- The two orientations agree if each side is used once or the opposite
input is plain. -/
theorem orient (a : X.through i s = 1 ∨ Y.Plain j (!s)) (b : Y.through j (!s) = 1 ∨ X.Plain i s)
    (hX : 0 < X.through i s) (hY : 0 < Y.through j (!s)) :
    (X.insert Y g).Iso (Y.insert X g.swap) := by
  let S := X.hits i s
  let T := Y.hits j (!s)
  let h₀ : S := (Fintype.card_pos_iff.mp hX).some
  let t₀ : T := (Fintype.card_pos_iff.mp hY).some
  let φ : Slots X Y S → Slots Y X T := fun w => match w with
    | .inl k => .inr (t₀,k.val)
    | .inr (h,v) => if m : v ∈ T then .inr (⟨v,m⟩,h.val) else .inl ⟨v,m⟩
  have φ_in (h : S) {v : Y.ι} (m : v ∈ T) : φ (.inr (h,v)) = .inr (⟨v,m⟩,h.val) := dite_eq_left m
  have φ_out (h : S) {v : Y.ι} (m : v ∉ T) : φ (.inr (h,v)) = .inl ⟨v,m⟩ := dite_eq_right m
  have inj : Function.Injective φ := by
    rintro (k|⟨h,v⟩) (l|⟨h',v'⟩) e
    · exact congrArg _ (Subtype.ext (congrArg Prod.snd (Sum.inr_injective e)))
    · by_cases m : v' ∈ T
      · rw [φ_in h' m] at e
        have r : k.val = h'.val := congrArg Prod.snd (Sum.inr_injective e)
        exact (k.property (r ▸ h'.property)).elim
      · rw [φ_out h' m] at e; cases e
    · by_cases m : v ∈ T
      · rw [φ_in h m] at e
        have r : h.val = l.val := congrArg Prod.snd (Sum.inr_injective e)
        exact (l.property (r ▸ h.property)).elim
      · rw [φ_out h m] at e; cases e
    · by_cases m : v ∈ T <;> by_cases m' : v' ∈ T
      · rw [φ_in h m,φ_in h' m'] at e
        have r := Prod.ext_iff.mp (Sum.inr_injective e)
        exact congrArg _ (Prod.ext (Subtype.ext r.2) (congrArg Subtype.val r.1))
      · rw [φ_in h m,φ_out h' m'] at e; cases e
      · rw [φ_out h m,φ_in h' m'] at e; cases e
      · rw [φ_out h m,φ_out h' m'] at e
        have r : v = v' := congrArg Subtype.val (Sum.inl_injective e)
        exact congrArg _ (Prod.ext (a.elim (fun a => through_one a h h')
          fun a => (m (a.1 v)).elim) r)
  have sur : Function.Surjective φ := by
    rintro (⟨v,m⟩|⟨t,k⟩)
    · exact ⟨.inr (h₀,v),φ_out h₀ m⟩
    · by_cases m : k ∈ S
      · exact ⟨.inr (⟨k,m⟩,t.val),φ_in ⟨k,m⟩ t.property⟩
      · have r : t₀ = t :=
          b.elim (fun b => through_one b t₀ t) fun b => (m (b.1 k)).elim
        exact ⟨.inl ⟨k,m⟩,congrArg (fun t => (.inr (t,k) : Slots Y X T)) r⟩
  have key (w : Token (Slots X Y S)) :
      (∃ u t, origin Y S j w = .inl u ∧ origin X T i (φ w.1,w.2) = .inr (t,u)) ∨
        ∃ h u, origin Y S j w = .inr (h,u) ∧ origin X T i (φ w.1,w.2) = .inl u := by
    rcases w with ⟨k|⟨h,v⟩,c⟩
    · exact .inl ⟨(k.val,c),t₀,rfl,origin_kept (X:=Y) (Y:=X) (v:=(k.val,c)) t₀
        fun e => k.property (X.hits_complete g.first (k.val,c) e)⟩
    · by_cases e : (Y.loc (v,c)).1 = j
      · have m : v ∈ T := Y.hits_complete g.second (v,c) e
        have sign : c = !s := (Y.over_literal g.second e).2
        refine .inl ⟨(h.val,c),⟨v,m⟩,origin_moved (v:=(v,c)) h e,?_⟩
        rw [φ_in h m]
        refine origin_kept (X:=Y) (Y:=X) (v:=(h.val,c)) ⟨v,m⟩ fun r => ?_
        have q : c = s := (X.over_literal g.first r).2
        rw [sign] at q
        cases s <;> cases q
      · refine .inr ⟨h,(v,c),origin_kept (v:=(v,c)) h e,?_⟩
        by_cases m : v ∈ T
        · rw [φ_in h m]
          have q : c = s := by
            by_contra n
            have r : c = !s := by cases c <;> cases s <;> simp_all
            exact e (r ▸ m)
          refine origin_moved (X:=Y) (Y:=X) (v:=(h.val,c)) ⟨v,m⟩ ?_
          rw [q]; exact h.property
        · rw [φ_out h m]; rfl
  refine ⟨Equiv.ofBijective φ ⟨inj,sur⟩,?_,?_⟩
  · intro (w : Token (Slots X Y S)) (w' : Token (Slots X Y S))
    change _ ↔ (Y.insert X g.swap).C.Adj (φ w.1,w.2) (φ w'.1,w'.2)
    rcases key w with ⟨u,t,e,f⟩|⟨h,u,e,f⟩ <;> rcases key w' with ⟨u',t',e',f'⟩|⟨h',u',e',f'⟩
    · refine (graft_adj_left (h:=g.graft X) e e').trans
        (.trans ?_ (graft_adj_right (h:=g.swap.graft Y) f f').symm)
      refine ⟨fun r => ⟨?_,r⟩,And.right⟩
      exact b.elim (fun b => through_one b t t') fun b => (b.2 _ _ r).elim
    · exact iff_of_false (graft_adj_cross (h:=g.graft X) e e')
        fun r => graft_adj_cross (h:=g.swap.graft Y) f' f r.symm
    · exact iff_of_false (fun r => graft_adj_cross (h:=g.graft X) e' e r.symm)
        (graft_adj_cross (h:=g.swap.graft Y) f f')
    · refine (graft_adj_right (h:=g.graft X) e e').trans
        (.trans ?_ (graft_adj_left (h:=g.swap.graft Y) f f').symm)
      refine ⟨And.right,fun r => ⟨?_,r⟩⟩
      exact a.elim (fun a => through_one a h h') fun a => (a.2 _ _ r).elim
  · intro (w : Token (Slots X Y S))
    change (Y.insert X g.swap).loc (φ w.1,w.2) = (X.insert Y g).loc w
    rcases key w with ⟨u,t,e,f⟩|⟨h,u,e,f⟩
    · exact (graft_loc_right (h:=g.swap.graft Y) f).trans (graft_loc_left (h:=g.graft X) e).symm
    · exact (graft_loc_left (h:=g.swap.graft Y) f).trans (graft_loc_right (h:=g.graft X) e).symm

/-- Exactly when Y inserted into X is X inserted into Y. -/
theorem orient_iff (sep : Apart Γ Δ i j) (hX : 0 < X.through i s) (hY : 0 < Y.through j (!s)) :
    (X.insert Y g).Iso (Y.insert X g.swap) ↔
      (X.through i s = 1 ∨ Y.Plain j (!s)) ∧ (Y.through j (!s) = 1 ∨ X.Plain i s) := by
  constructor
  · intro e
    have sep' : Apart Δ Γ j i := fun a b c d => sep c d a b
    refine ⟨?_,plain_of_counts g sep hY (e.tally _) (e.links _)⟩
    cases s
    · exact plain_of_counts g.swap sep' hX (e.symm.tally _) (e.symm.links _)
    · exact plain_of_counts g.swap sep' hX (e.symm.tally _) (e.symm.links _)
  · rintro ⟨a,b⟩
    exact orient g a b hX hY

end Linking

end PWS.LKStar.Hughes
