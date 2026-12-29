import ProofsWithoutSyntax.LKStarUnitECutCopies

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq)
open PWS.LKStar.Image (Test localJoins)

variable {ι : Type} {Γ : ASeq} {X : Annals Γ} {z : Addr} {A : Formula}

namespace Signing
variable (d : Signing X ι)

/-- The image test read on signed coordinates. -/
lemma test_iff (z : Addr) (A : Formula) :
    Test X.C (shape A) (row X.h z) ↔ Test d.C (shape A) (d.rows z) := (d.transfer z).test _

lemma joinOK_iff : JoinOK X ↔ ∀ z A, Γ z = some A → Test d.C (shape A) (d.rows z) :=
  forall_congr' fun z => forall_congr' fun A => imp_congr_right fun _ => d.test_iff z A

lemma unitOK_iff : UnitOK X ↔ ∀ z A, Γ z = some A → UnitsOK d.C A (d.rows z) :=
  forall_congr' fun z => forall_congr' fun A => imp_congr_right fun _ => (d.transfer z).units A

lemma joins_eq : joins X =
    ∑ᶠ z, ((Γ z).map (fun A => localJoins d.C (shape A) (d.rows z))).getD 0 := by
  apply finsum_congr
  intro z
  cases Γ z with
  | none => rfl
  | some A => exact (d.transfer z).count (shape A)

end Signing
end PWS.LKStar.Units.Image

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open Ports (flip)
open PWS.LKStar.Image (hit down Test localJoins)
open PWS.LKStar.Atomic (pull Copies many many_preserve)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## The output rows, occurrence by occurrence -/

variable {z : Addr} {A : Formula}

def leftRel (L R : Port) (u : Ends L R) (x : L.T) := proj L R u = .inl x
def rightRel (L R : Port) (i : L.Hit) (u : Ends L R) (x : R.T) :=
  proj L R u = .inr (i,x)

lemma row_out {P : Port} (n : z ≠ P.x) {u : P.T} (m : u ∈ hit (P.rows z)) :
    ¬ P.atRoot u := by
  rintro ⟨h,e⟩
  obtain ⟨s,k⟩ := m
  obtain ⟨_,a,_⟩ := P.d.rows_iff.mp k
  exact n (a.symm.trans e)

lemma row_live {P : Port} {u : P.T} (m : u ∈ hit (P.rows z)) : P.Γ z ≠ none := by
  obtain ⟨s,k⟩ := m
  obtain ⟨l,a,_⟩ := P.d.rows_iff.mp k
  rw [← a]
  exact Option.ne_none_iff_exists'.mpr ⟨_,(P.tip ⟨u,l⟩).live⟩

lemma left_copies (h : Frame L R Ω) (ok : Allowed L R) (n : z ≠ L.x) :
    Copies L.g (graphOf L R) (L.rows z) (leftRel L R) where
  single := fun _ _ _ a b => Sum.inl.inj (a.symm.trans b)
  adj := by
    intro u v x y a b
    unfold leftRel at a b
    rw [adj_def,a,b]
    rfl
  onto := fun _ m => lift_left h ok (row_out n m)

lemma right_copies (n : z ≠ R.x) (i : L.Hit) :
    Copies R.g (graphOf L R) (R.rows z) (rightRel L R i) where
  single := fun _ _ _ a b => congrArg Prod.snd (Sum.inr.inj (a.symm.trans b))
  adj := by
    intro u v x y a b
    unfold rightRel at a b
    rw [adj_def,a,b]
    exact and_iff_right rfl
  onto := fun x m => ⟨cp i x,proj_cp i (row_out n m)⟩

lemma separate (L R : Port) (P : R.T → Path → Prop) (i j : L.Hit) (ne : i ≠ j) :
    ∀ u ∈ hit (pull (rightRel L R i) P), ∀ v ∈ hit (pull (rightRel L R j) P),
      u ≠ v ∧ ¬ (graphOf L R).Adj u v := by
  rintro u ⟨_,x,a,_⟩ v ⟨_,y,b,_⟩
  unfold rightRel at a b
  rw [adj_def,a,b]
  exact ⟨fun e => ne (congrArg Prod.fst (Sum.inr.inj (a.symm.trans
    ((congrArg (proj L R) e).trans b)))),fun m => ne m.1⟩

lemma row_left (h : Frame L R Ω) {u : Ends L R} {t : Path} {x : L.T}
    (e : proj L R u = .inl x) (a : L.rows z x t) : z ≠ L.x ∧ L.Γ z ≠ none :=
  ⟨by rintro rfl; exact proj_left h e (Port.atRoot_iff.mpr ⟨_,a⟩),row_live ⟨_,a⟩⟩

lemma Frame.left_row (h : Frame L R Ω) (ok : Allowed L R) (n : z ≠ L.x) (m : L.Γ z ≠ none) :
    (signOut h ok).rows z = pull (leftRel L R) (L.rows z) := by
  funext u t
  apply propext
  constructor
  · intro a
    cases e : proj L R u with
    | inl x => exact ⟨x,e,(h.rows_left ok e).mp a⟩
    | inr q =>
      have b := (h.rows_right ok e).mp a
      refine (h.apart n m ?_ (row_live (P:=R) ⟨_,b⟩)).elim
      rintro rfl
      exact (proj_right e).1 (Port.atRoot_iff.mpr ⟨_,b⟩)
  · rintro ⟨x,e,a⟩
    exact (h.rows_left ok e).mpr a

lemma Frame.right_row (h : Frame L R Ω) (ok : Allowed L R) (n : z ≠ R.x) (m : R.Γ z ≠ none) :
    (signOut h ok).rows z = many Finset.univ (fun i => pull (rightRel L R i) (R.rows z)) := by
  funext u t
  apply propext
  constructor
  · intro a
    cases e : proj L R u with
    | inl x =>
      have b := (h.rows_left ok e).mp a
      have k := row_left h e b
      exact (h.swap.apart n m k.1 k.2).elim
    | inr q => exact ⟨q.1,Finset.mem_univ _,q.2,e,(h.rows_right ok e).mp a⟩
  · rintro ⟨i,_,x,e,a⟩
    exact (h.rows_right ok e).mpr a

def part (P : Port) (z : Addr) :=
  ((P.Γ z).map (fun A => localJoins P.g (shape A) (P.rows z))).getD 0

lemma part_eq (m : L.Γ z = some A) :
    part L z = localJoins L.g (shape A) (L.rows z) := by simp [part,m]

lemma part_none (m : z ≠ L.x → L.Γ z ≠ none → False) : part L z = 0 := by
  by_cases e : z = L.x
  · rw [e,part_eq L.lit]; rfl
  have a : L.Γ z = none := by by_contra n; exact m e n
  simp [part,a]

lemma port_test (l : JoinOK L.X) (m : L.Γ z = some A) : Test L.g (shape A) (L.rows z) :=
  L.d.joinOK_iff.mp l z A m

theorem frame_row (h : Frame L R Ω) (ok : Allowed L R)
    (l : JoinOK L.X) (r : JoinOK R.X) (m : Ω z = some A) :
    Test (graphOf L R) (shape A) ((signOut h ok).rows z) ∧
    localJoins (graphOf L R) (shape A) ((signOut h ok).rows z) =
      part L z + L.mult * part R z := by
  rcases h.cover (z:=z) (by simp [m]) with ⟨n,k⟩|⟨n,k⟩
  · have a := (h.left n k).symm.trans m
    rw [h.left_row ok n k,part_eq a,part_none (h.apart n k),Nat.mul_zero,Nat.add_zero]
    exact copies_preserve (left_copies h ok n) (L.d.table a) (port_test l a)
  · have a := (h.right n k).symm.trans m
    rw [h.right_row ok n k,part_eq a,part_none (h.swap.apart n k),Nat.zero_add,
      Port.mult,Nat.card_eq_fintype_card,← Finset.card_univ]
    exact many_preserve _ (separate L R _) (fun i =>
      copies_preserve (right_copies n i) (R.d.table a) (port_test r a))

lemma signOut_C (h : Frame L R Ω) (ok : Allowed L R) : (signOut h ok).C = graphOf L R :=
  SimpleGraph.ext (funext fun u => funext fun v => propext (signOut_graph h ok u v))

/-- Join closure is unrestricted. A copied singleton may break the
unit test on the output, which the full image does not require. -/
theorem compose_joinOK (h : Frame L R Ω) (ok : Allowed L R)
    (l : JoinOK L.X) (r : JoinOK R.X) : JoinOK (compose h ok) := by
  rw [(signOut h ok).joinOK_iff,signOut_C]
  exact fun _ _ m => (frame_row h ok l r m).1

end PWS.LKStar.Units.Structural.Atomic
