import ProofsWithoutSyntax.LKStarUnitECutRows
import ProofsWithoutSyntax.LKStarUnitEMass
import ProofsWithoutSyntax.LKStarUnitDMixFree

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq)

variable {ι : Type} {Γ : ASeq} {X : Annals Γ}

namespace Signing
variable (d : Signing X ι)

/-- Pairs are the colours named by a variable. -/
lemma pairs_eq : pairs X = Nat.card {i // (d.name i).isSome} := by
  have key (x : X.W) : (∃ a, (X.h x).label = .pos a) ↔
      (d.e x).2 = false ∧ (d.name (d.e x).1).isSome := by
    have m := (d.live _).mp (Set.mem_range_self (f := d.e) x)
    rw [d.label]
    cases n : d.name (d.e x).1 <;> cases b : (d.e x).2 <;>
      simp [unitLabel,n,b,hasEnd] at m ⊢
  change {x | ∃ a, (X.h x).label = .pos a}.ncard = _
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨(d.e x.val).1,((key x.val).mp x.property).2⟩) ⟨?_,?_⟩)
  · intro x y h
    have a := congrArg (fun t => t.val) h
    exact Subtype.ext (d.e.injective (Prod.ext a
      (((key _).mp x.property).1.trans ((key _).mp y.property).1.symm)))
  · rintro ⟨i,h⟩
    obtain ⟨x,k⟩ := d.representative i
    exact ⟨⟨x,(key x).mpr ⟨congrArg Prod.snd k,by rw [k]; exact h⟩⟩,
      Subtype.ext (congrArg Prod.fst k)⟩

/-- Singletons are the colours with no variable. -/
lemma singles_eq : singles X = Nat.card {i // d.name i = none} := by
  have key (x : X.W) : (X.h x).label = .one ↔ d.name (d.e x).1 = none := by
    rw [d.label]
    cases n : d.name (d.e x).1 <;> cases b : (d.e x).2 <;> simp [unitLabel,n,b]
  have sign (x : X.W) (h : (X.h x).label = .one) : (d.e x).2 = false := by
    have m := (d.live _).mp (Set.mem_range_self (f := d.e) x)
    rw [(key x).mp h] at m
    cases b : (d.e x).2 <;> simp [hasEnd,b] at m ⊢
  change {x | (X.h x).label = .one}.ncard = _
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨(d.e x.val).1,(key x.val).mp x.property⟩) ⟨?_,?_⟩)
  · intro x y h
    have a := congrArg (fun t => t.val) h
    exact Subtype.ext (d.e.injective (Prod.ext a
      ((sign _ x.property).trans (sign _ y.property).symm)))
  · rintro ⟨i,h⟩
    obtain ⟨x,k⟩ := d.representative i
    exact ⟨⟨x,(key x).mpr (by rw [k]; exact h)⟩,Subtype.ext (congrArg Prod.fst k)⟩

end Signing

/-- Two vertices for each pair and one for each singleton. -/
theorem vertex_count (X : Annals Γ) : Nat.card X.W = 2 * pairs X + singles X := by
  obtain ⟨d⟩ := signing X
  have : Finite (Quotient X.colouring) := inferInstance
  rw [d.pairs_eq,d.singles_eq,Nat.card_congr d.vertex]
  let f : Units.Ends d.name ≃ ({i // (d.name i).isSome} × Bool) ⊕ {i // d.name i = none} := {
    toFun := fun u => if h : (d.name u.val.1).isSome then .inl (⟨_,h⟩,u.val.2)
      else .inr ⟨u.val.1,by simpa using h⟩
    invFun := Sum.elim (fun p => ⟨(p.1.val,p.2),by simp [hasEnd,p.1.property]⟩)
      (fun i => ⟨(i.val,false),rfl⟩)
    left_inv := by
      rintro ⟨⟨i,b⟩,m⟩
      by_cases h : (d.name i).isSome
      · simp [h]
      · have n : d.name i = none := by simpa using h
        cases b
        · simp [h]
        · simp [hasEnd,n] at m
    right_inv := by
      rintro (⟨⟨i,h⟩,b⟩|⟨i,h⟩)
      · simp [h]
      · simp [h] }
  rw [Nat.card_congr f,Nat.card_sum,Nat.card_prod]
  simp [Nat.mul_comm]

end PWS.LKStar.Units.Image

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Image (HasConj HasTensor)
open Ports (flip)
open PWS.LKStar.Image (hit down Test localJoins localJoins_empty)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Vertex and component counts over the fixed sequent -/

lemma split_card (L : Port) : Nat.card L.Hit + Nat.card L.Rest = Nat.card L.ι :=
  (Nat.card_sum (α:=L.Hit) (β:=L.Rest)).symm.trans (Nat.card_congr (Equiv.sumCompl L.used))

/-- The total number of colours. -/
theorem compose_colours (h : Frame L R Ω) (ok : Allowed L R) :
    pairs (compose h ok) + singles (compose h ok) + L.mult =
      (pairs L.X + singles L.X) + L.mult * (pairs R.X + singles R.X) := by
  rw [(signOut h ok).card,L.d.card,R.d.card,← split_card L]
  change Nat.card (L.Rest ⊕ (L.Hit × R.ι)) + _ = _
  rw [Nat.card_sum,Nat.card_prod,Port.mult]
  ac_rfl

/-- Every singleton outside the erased or copied proof is kept, and
every copy brings all singletons of its proof. None is consumed. -/
theorem compose_singles (h : Frame L R Ω) (ok : Allowed L R) :
    singles (compose h ok) = singles L.X + L.mult * singles R.X := by
  rw [(signOut h ok).singles_eq,L.d.singles_eq,R.d.singles_eq,Port.mult,← Nat.card_prod,
    ← Nat.card_sum]
  refine Nat.card_congr {
    toFun := fun w => match w with
      | ⟨.inl i,m⟩ => .inl ⟨i.val,m⟩
      | ⟨.inr (i,j),m⟩ => .inr (i,⟨j,m⟩)
    invFun := fun w => match w with
      | .inl ⟨i,m⟩ => ⟨.inl ⟨i,fun k => by
          have e := Port.hit_name (P:=L) ⟨i,k⟩
          exact Option.some_ne_none _ (e.symm.trans m)⟩,m⟩
      | .inr (i,⟨j,m⟩) => ⟨.inr (i,j),m⟩
    left_inv := by rintro ⟨i|⟨i,j⟩,m⟩ <;> rfl
    right_inv := by rintro (⟨i,m⟩|⟨i,⟨j,m⟩⟩) <;> rfl }

/-- One pair is spent for every copy. -/
theorem compose_pairs (h : Frame L R Ω) (ok : Allowed L R) :
    pairs (compose h ok) + L.mult = pairs L.X + L.mult * pairs R.X := by
  have a := compose_colours h ok
  have b := compose_singles h ok
  rw [Nat.mul_add] at a
  omega

theorem compose_card (h : Frame L R Ω) (ok : Allowed L R) :
    Nat.card (compose h ok).W + 2 * L.mult = Nat.card L.X.W + L.mult * Nat.card R.X.W := by
  have a := compose_pairs h ok
  have b := compose_singles h ok
  rw [vertex_count,vertex_count,vertex_count,Nat.mul_add,Nat.mul_left_comm]
  omega

lemma part_finite (L : Port) : Function.HasFiniteSupport (part L) := by
  apply (Set.finite_range (fun u => (L.X.h u).z)).subset
  intro z n
  by_contra m
  apply n
  unfold part
  cases L.Γ z with
  | none => rfl
  | some A =>
    refine localJoins_empty (A:=shape A) (G:=L.g) (P:=L.rows z) ?_
    rintro u ⟨s,x,_,a,_⟩
    exact m ⟨x,a⟩

lemma part_sum (L : Port) : joins L.X = ∑ᶠ z, part L z := L.d.joins_eq

theorem compose_joins (h : Frame L R Ω) (ok : Allowed L R)
    (l : JoinOK L.X) (r : JoinOK R.X) :
    joins (compose h ok) = joins L.X + L.mult * joins R.X := by
  have fin : Function.HasFiniteSupport (fun z => L.mult * part R z) := by
    apply (part_finite R).subset
    intro z m n
    exact m (by change L.mult * part R z = 0; rw [n,Nat.mul_zero])
  rw [part_sum L,part_sum R,mul_finsum,← finsum_add_distrib (part_finite L) fin,
    (signOut h ok).joins_eq,signOut_C]
  apply finsum_congr
  intro z
  cases m : Ω z with
  | some A => exact (frame_row h ok l r m).2
  | none =>
    have f : part L z = 0 := part_none (fun n k => k ((h.left n k).symm.trans m))
    have g : part R z = 0 := part_none (fun n k => k ((h.right n k).symm.trans m))
    simp [f,g]

lemma port_live (c : Covers L.X) {z : Addr} (m : L.Γ z ≠ none) :
    ∃ (u : L.T) (s : Path), L.rows z u s := by
  obtain ⟨v,e⟩ := c z m
  exact ⟨_,_,v,rfl,e,rfl⟩

lemma covers_hit (c : Covers L.X) : Nonempty L.Hit := by
  obtain ⟨u,s,m⟩ := port_live c (z:=L.x) (by rw [L.lit]; simp)
  exact ⟨⟨u.1,Port.used_of (P:=L) (u:=u) (Port.atRoot_iff.mpr ⟨s,m⟩)⟩⟩

lemma covers_rows {ι : Type} {Γ : ASeq} {X : Annals Γ} (d : Signing X ι) :
    Covers X ↔ ∀ z, Γ z ≠ none → ∃ u s, d.rows z u s := by
  refine forall_congr' fun z => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨x,e⟩; exact ⟨_,_,x,rfl,e,rfl⟩
  · rintro ⟨_,_,x,_,e,_⟩; exact ⟨x,e⟩

theorem compose_covers (h : Frame L R Ω) (ok : Allowed L R)
    (l : Covers L.X) (r : Covers R.X) : Covers (compose h ok) := by
  rw [covers_rows (signOut h ok)]
  intro z m
  rcases h.cover m with ⟨n,a⟩ | ⟨n,a⟩
  · obtain ⟨u,s,k⟩ := port_live l a
    obtain ⟨w,e⟩ := lift_left h ok (row_out n ⟨s,k⟩)
    exact ⟨w,s,(h.rows_left ok e).mpr k⟩
  · obtain ⟨u,s,k⟩ := port_live r a
    obtain ⟨i⟩ := covers_hit l
    exact ⟨_,s,(h.rows_right ok (proj_cp i (row_out n ⟨s,k⟩))).mpr k⟩

lemma Frame.left_conj (h : Frame L R Ω) (m : HasConj L.Γ) : HasConj Ω := by
  obtain ⟨z,A,k,d⟩ := m
  have n : z ≠ L.x := by
    intro t
    subst z
    cases Option.some.inj (L.lit.symm.trans k)
    exact d
  exact ⟨z,A,(h.left n (by simp [k])).trans k,d⟩

/-- A cut of two proofs with one colour each has one colour. -/
theorem compose_one (h : Frame L R Ω) (ok : Allowed L R)
    (l : pairs L.X + singles L.X = 1) (r : pairs R.X + singles R.X = 1) :
    pairs (compose h ok) + singles (compose h ok) = 1 := by
  have m := compose_colours h ok
  rw [l,r] at m
  omega

end PWS.LKStar.Units.Structural.Atomic
