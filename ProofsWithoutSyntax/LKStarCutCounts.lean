import ProofsWithoutSyntax.LKStarCutRows

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Vertex and component counts over the fixed sequent -/

lemma port_card (L : Port) : Nat.card L.X.W = Nat.card L.ι * 2 := by
  rw [Nat.card_congr L.d.e.symm]
  change Nat.card (L.ι × Bool) = _
  simp

lemma split_card (L : Port) : Nat.card L.Hit + Nat.card L.Rest = Nat.card L.ι :=
  (Nat.card_sum (α:=L.Hit) (β:=L.Rest)).symm.trans (Nat.card_congr (Equiv.sumCompl L.used))

theorem compose_card (h : Frame L R Ω) (ok : Allowed L R) :
    Nat.card (compose h ok).W + 2 * L.mult = Nat.card L.X.W + L.mult * Nat.card R.X.W := by
  rw [port_card L,port_card R,← split_card L]
  change Nat.card ((L.Rest ⊕ (L.Hit × R.ι)) × Bool) + _ = _
  rw [Nat.card_prod,Nat.card_sum,Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),
    Fintype.card_bool,Port.mult,Nat.add_mul,Nat.add_mul]
  ac_rfl

lemma part_finite (L : Port) : Function.HasFiniteSupport (part L) := by
  apply (Set.finite_range (fun u => (L.tip u).z)).subset
  intro z n
  by_contra m
  apply n
  unfold part
  cases L.Γ z with
  | none => rfl
  | some A =>
    exact localJoins_empty (A:=A) (G:=L.g) (P:=row L.tip z)
      (fun u a => m ⟨u,hit_row.mp a⟩)

lemma part_sum (L : Port) : joins L.X = ∑ᶠ z, part L z := by
  apply finsum_congr
  intro z
  unfold part
  cases L.Γ z with
  | none => rfl
  | some A =>
    exact (localJoins_map (A:=A) (G:=L.g) (H:=L.X.C) (P:=row L.tip z) (F:=row L.X.h z)
      L.d.e (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).symm

theorem compose_joins (h : Frame L R Ω) (ok : Allowed L R)
    (l : JoinOK L.X) (r : JoinOK R.X) :
    joins (compose h ok) = joins L.X + L.mult * joins R.X := by
  have fin : Function.HasFiniteSupport (fun z => L.mult * part R z) := by
    apply (part_finite R).subset
    intro z m n
    exact m (by change L.mult * part R z = 0; rw [n,Nat.mul_zero])
  rw [part_sum L,part_sum R,mul_finsum,← finsum_add_distrib (part_finite L) fin]
  apply finsum_congr
  intro z
  cases m : Ω z with
  | some A => exact (frame_row h ok l r m).2
  | none =>
    have f : part L z = 0 := part_none (fun n k => k ((h.left n k).symm.trans m))
    have g : part R z = 0 := part_none (fun n k => k ((h.right n k).symm.trans m))
    simp [f,g]

lemma port_live (c : Covers L.X) {z : Addr} (m : L.Γ z ≠ none) :
    ∃ x, (L.tip x).z = z := by
  obtain ⟨v,e⟩ := c z m
  obtain ⟨u,rfl⟩ := L.d.e.surjective v
  exact ⟨u,e⟩

lemma covers_hit (c : Covers L.X) : Nonempty L.Hit := by
  obtain ⟨u,m⟩ := port_live c (z:=L.x) (by rw [L.lit]; simp)
  exact ⟨⟨u.1,Port.used_of (P:=L) (u:=u) m⟩⟩

theorem compose_covers (h : Frame L R Ω) (ok : Allowed L R)
    (l : Covers L.X) (r : Covers R.X) : Covers (compose h ok) := by
  intro z m
  change ∃ w : Ends L R, (h.tip w).z = z
  rcases h.cover m with ⟨n,a⟩ | ⟨n,a⟩
  · obtain ⟨u,k⟩ := port_live l a
    obtain ⟨w,e⟩ := lift_left h ok (u:=u) (fun t => n (k.symm.trans t))
    exact ⟨w,by rw [h.left_tip e]; exact k⟩
  · obtain ⟨u,k⟩ := port_live r a
    obtain ⟨i⟩ := covers_hit l
    have e := proj_cp i (R:=R) (v:=u) (fun t => n (k.symm.trans t))
    exact ⟨_,by rw [h.right_tip e]; exact k⟩

lemma Frame.left_conj (h : Frame L R Ω) (m : HasConj L.Γ) : HasConj Ω := by
  obtain ⟨z,A,k,d⟩ := m
  have n : z ≠ L.x := by
    intro t
    subst z
    cases Option.some.inj (L.lit.symm.trans k)
    exact d
  exact ⟨z,A,(h.left n (by simp [k])).trans k,d⟩

theorem compose_two (h : Frame L R Ω) (ok : Allowed L R)
    (l : Nat.card L.X.W = 2) (r : Nat.card R.X.W = 2) :
    Nat.card (compose h ok).W = 2 := by
  have m := compose_card h ok
  rw [l,r,Nat.mul_comm L.mult 2] at m
  omega

end PWS.LKStar.Atomic
