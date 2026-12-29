import ProofsWithoutSyntax.LKStarUnitImageListed
import ProofsWithoutSyntax.LKStarUnitSites

/-! G7c. Transport an arbitrary Hughes input from G6, keeping its carrier.
The target equality used here includes all paths, not just hit labels. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Perm (Addr)
open PWS.LKStar.Units.UnitFree (formula seq Located sites)
open PWS.LKStar.Image (Test localJoins)

variable {Δ : LKStar.Seq} {zs : List Addr}

private def relocate {X Y : Located} (h : X = Y) : X.1.V → Y.1.V := by
  cases h
  exact id

private def move {X Y : Located} (h : X = Y)
    (a : CombinatorialProof X.1.G X.1.label) :
    CombinatorialProof Y.1.G Y.1.label where
  W := a.W
  C := a.C
  colouring := a.colouring
  h := relocate h ∘ a.h
  isCograph := a.isCograph
  isColouring := a.isColouring
  isNice := a.isNice
  isSkewFibration := by cases h; exact a.isSkewFibration
  axiomatic := by cases h; exact a.axiomatic

private lemma relocate_path {X Y : Located} (h : X = Y) (a : X.1.V) :
    Y.2 (relocate h a) = X.2 a := by cases h; rfl

private lemma relocate_label {X Y : Located} (h : X = Y) (a : X.1.V) :
    Y.1.label (relocate h a) = X.1.label a := by cases h; rfl

def withUnits (X : LKStar.Image.Listed Δ) : Listed (seq Δ) :=
  move (sites Δ).symm X

lemma shape_formula (A : LKStar.Formula) : shape (formula A) = A := by
  induction A <;> simp [formula,shape, *]

lemma slots_formula (Δ : LKStar.Seq) (zs : List Addr) (z : Addr) :
    slots (seq Δ) zs z = (LKStar.Image.slots Δ zs z).map formula := by
  induction Δ generalizing zs with
  | nil => rfl
  | cons a Δ ih =>
    simp only [seq,List.map_cons,slots,LKStar.Image.slots]
    split
    · rfl
    · exact ih _

lemma listTarget_formula (Δ : LKStar.Seq) (z : Addr) :
    listTarget (seq Δ) z = (LKStar.Image.listTarget Δ z).map formula := by
  rw [listTarget,slots_formula,show (seq Δ).length = Δ.length from List.length_map _]
  rfl

private def readPath : List Addr → Path → Addr × Path
  | zs, false :: s => (zs.headD [],s)
  | zs, true :: s => readPath zs.tail s
  | _, [] => ([],[])

private lemma read_units {Γ : Seq} (x : (seqGraph Γ).V) :
    readPath zs (seqPath Γ x) = ((locate Γ zs x).z,(locate Γ zs x).path) := by
  induction Γ generalizing zs with
  | nil => exact Empty.elim x
  | cons a Γ ih =>
    rcases x with y|y
    · rfl
    · exact ih y

private lemma read_old (x : (LKStar.seqGraph Δ).V) :
    readPath zs (LKStar.seqPath Δ x) =
    ((LKStar.Image.locate Δ zs x).z,(LKStar.Image.locate Δ zs x).path) := by
  induction Δ generalizing zs with
  | nil => exact Empty.elim x
  | cons a Δ ih =>
    rcases x with y|y
    · rfl
    · exact ih y

variable (X : LKStar.Image.Listed Δ)

lemma withUnits_sites (x : X.W) :
    (((address (withUnits X)).h x).z,((address (withUnits X)).h x).path) =
    (((LKStar.Image.address X).h x).z,((LKStar.Image.address X).h x).path) := by
  have p : seqPath (seq Δ) ((withUnits X).h x) = LKStar.seqPath Δ (X.h x) :=
    relocate_path (sites Δ).symm _
  have h := congrArg (readPath (Perm.roots (seq Δ).length)) p
  have k : Perm.roots (seq Δ).length = LKStar.Perm.roots Δ.length := by
    rw [show (seq Δ).length = Δ.length from List.length_map _]
    rfl
  exact (read_units (zs := Perm.roots (seq Δ).length) ((withUnits X).h x)).symm.trans
    (h.trans ((congrArg (fun zs => readPath zs (LKStar.seqPath Δ (X.h x))) k).trans
      (read_old (X.h x))))

lemma withUnits_row (z : Addr) :
    row ((address (withUnits X)).h) z = LKStar.Image.row (LKStar.Image.address X).h z := by
  funext x s
  have e := withUnits_sites X x
  exact propext (and_congr (congrArg (· = z) (congrArg Prod.fst e)).to_iff
    (congrArg (· = s) (congrArg Prod.snd e)).to_iff)

theorem withUnits_covers :
    ListCovers (withUnits X) ↔ LKStar.Image.ListCovers X := by
  constructor
  · intro h z m
    obtain ⟨x,k⟩ := h z (by simpa only [listTarget_formula,ne_eq,Option.map_eq_none_iff] using m)
    exact ⟨x,(congrArg Prod.fst (withUnits_sites X x)).symm.trans k⟩
  · intro h z m
    obtain ⟨x,k⟩ := h z (by simpa only [listTarget_formula,ne_eq,Option.map_eq_none_iff] using m)
    exact ⟨x,(congrArg Prod.fst (withUnits_sites X x)).trans k⟩

theorem withUnits_join :
    ListJoinOK (withUnits X) ↔ LKStar.Image.ListJoinOK X := by
  constructor
  · intro h z A a
    have j := h z (formula A) (by rw [listTarget_formula,a]; rfl)
    rw [shape_formula,withUnits_row] at j
    exact j
  · intro h z A a
    rw [listTarget_formula] at a
    obtain ⟨B,b,rfl⟩ := Option.map_eq_some_iff.mp a
    rw [shape_formula,withUnits_row]
    exact h z B b

lemma units_formula {V : Type} (G : SimpleGraph V) (A : LKStar.Formula)
    (P : V → Path → Prop) : UnitsOK G (formula A) P := by
  induction A generalizing P with
  | lit => trivial
  | conj _ _ i j => exact fun _ _ => ⟨i _,j _⟩
  | disj _ _ i j => exact ⟨i _,j _⟩

theorem withUnits_units : ListUnitOK (withUnits X) := by
  intro z A m
  rw [listTarget_formula] at m
  obtain ⟨B,_,rfl⟩ := Option.map_eq_some_iff.mp m
  exact units_formula _ _ _

theorem withUnits_joins :
    joins (address (withUnits X)) = LKStar.Image.joins (LKStar.Image.address X) := by
  apply finsum_congr
  intro z
  rw [listTarget_formula,withUnits_row]
  cases LKStar.Image.listTarget Δ z with
  | none => rfl
  | some A =>
    simp only [Option.map_some,Option.getD_some,shape_formula]
    rfl

theorem withUnits_singles : singles (address (withUnits X)) = 0 := by
  unfold singles countLabel
  apply (Set.ncard_eq_zero (Set.toFinite _)).mpr
  apply Set.eq_empty_of_forall_notMem
  intro x m
  have l : (seqGraph (seq Δ)).label ((withUnits X).h x) = (LKStar.seqGraph Δ).label (X.h x) :=
    relocate_label (sites Δ).symm _
  apply LKStar.Image.label_ne_one (LKStar.Image.slotsEquiv Δ (X.h x))
  exact (LKStar.Image.slots_label _).trans (l.symm.trans ((slots_label _).symm.trans m))

theorem withUnits_count :
    Nat.card X.W = 2 * (pairs (address (withUnits X)) + singles (address (withUnits X))) := by
  rw [colour_count]
  obtain ⟨d⟩ := LKStar.Image.signing (LKStar.Image.address X)
  have e := Nat.card_congr d.e.symm
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,mul_comm] at e
  exact e

/-- G6-MF is recovered for every input over the old target, including
inputs that have no derivation. -/
theorem conservative_mixes (k : ℕ) :
    (∃ p : Deriv (seq Δ), Perm.derivMixes p = k ∧
      (withUnits X).toData.Iso (toCombinatorialProof p).toData) ↔
    ∃ p : LKStar.Deriv Δ, MixFree.derivMixes p = k ∧
      X.toData.Iso (LKStar.toCombinatorialProof p).toData := by
  rw [list_image_mixes_iff,LKStar.Image.list_image_mixes_iff,withUnits_covers,
    withUnits_join,withUnits_joins,withUnits_count]
  rw [and_iff_right (withUnits_units X), Nat.mul_right_inj (by decide : 2 ≠ 0)]

theorem conservative_image :
    (∃ p : Deriv (seq Δ), (withUnits X).toData.Iso (toCombinatorialProof p).toData) ↔
    ∃ p : LKStar.Deriv Δ, X.toData.Iso (LKStar.toCombinatorialProof p).toData := by
  rw [list_image_iff,LKStar.Image.list_image_iff,withUnits_covers,
    withUnits_join,and_iff_left (withUnits_units X)]

end PWS.LKStar.Units.Image
