import ProofsWithoutSyntax.LKStarUnitImageTransfer

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit Test localJoins localJoins_empty localJoins_map)

variable {Γ : ASeq} {z : Addr} {A : Formula}

structure Site (Γ : ASeq) where
  z : Addr
  A : Formula
  live : Γ z = some A
  v : (FG A).V

def Site.label (a : Site Γ) : Atom ℕ := (FG a.A).label a.v
def Site.path (a : Site Γ) : Path := fmPath a.A a.v

inductive Neighbour (Γ : ASeq) : Site Γ → Site Γ → Prop where
  | here {z : Addr} {A : Formula} (h : Γ z = some A) {a b : (FG A).V} (e : (FG A).G.Adj a b) :
    Neighbour Γ ⟨z,A,h,a⟩ ⟨z,A,h,b⟩

def target (Γ : ASeq) : SimpleGraph (Site Γ) where
  Adj := Neighbour Γ
  symm := ⟨by rintro _ _ ⟨h,e⟩; exact .here h e.symm⟩
  loopless := ⟨by rintro _ h; cases h with | here _ e => exact (FG _).G.irrefl e⟩

lemma target_here {h : Γ z = some A} {a b : (FG A).V} :
    (target Γ).Adj ⟨z,A,h,a⟩ ⟨z,A,h,b⟩ ↔ (FG A).G.Adj a b := by
  constructor
  · intro n; cases n with | here _ e => exact e
  exact Neighbour.here h

lemma Site.unique {a b : Site Γ} (hz : a.z = b.z) (hs : a.path = b.path) : a = b := by
  obtain ⟨x,A,h,u⟩ := a
  obtain ⟨y,B,k,v⟩ := b
  change x = y at hz
  subst y
  obtain rfl := Option.some.inj (h.symm.trans k)
  obtain rfl := fmPath_injective A hs
  rfl

variable {V W ι : Type}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → Option ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

abbrev Annals (Γ : ASeq) := PWS.CombinatorialProof (target Γ) Site.label

def row (m : V → Site Γ) (z : Addr) (v : V) (s : Path) : Prop :=
  (m v).z = z ∧ (m v).path = s

@[simp] lemma hit_row {m : V → Site Γ} {x : V} : x ∈ hit (row m z) ↔ (m x).z = z :=
  ⟨fun ⟨_,a,_⟩ => a,fun a => ⟨_,a,rfl⟩⟩

/-- The graph criterion on an arbitrary Annals proof. -/
def JoinOK (X : Annals Γ) : Prop :=
  ∀ z A, Γ z = some A → Test X.C (shape A) (row X.h z)

/-- The extra constraint at constant leaves is local to each tensor copy. -/
def UnitOK (X : Annals Γ) : Prop :=
  ∀ z A, Γ z = some A → UnitsOK X.C A (row X.h z)

/-- Only whole roots have to be hit, never all their individual leaves. -/
def Covers (X : Annals Γ) : Prop :=
  ∀ z, Γ z ≠ none → ∃ v, (X.h v).z = z

variable {X Y : Annals Γ}

lemma joinOK_of_iso (e : X.toData.Iso Y.toData) (t : JoinOK X) : JoinOK Y := by
  obtain ⟨f,a,_,c⟩ := e
  let g : X.W ≃ Y.W := f
  have ce (x : X.W) : Y.h (g x) = X.h x := c x
  intro z A m
  exact (t z A m).map g a (fun x s => by simp only [row,ce])

lemma unitOK_of_iso (e : X.toData.Iso Y.toData) (t : UnitOK X) : UnitOK Y := by
  obtain ⟨f,a,_,c⟩ := e
  let g : X.W ≃ Y.W := f
  have ce (x : X.W) : Y.h (g x) = X.h x := c x
  intro z A m
  exact (t z A m).map g a (fun x s => by simp only [row,ce])

lemma covers_of_iso (e : X.toData.Iso Y.toData) (t : Covers X) : Covers Y := by
  obtain ⟨f,_,_,c⟩ := e
  let g : X.W ≃ Y.W := f
  have ce (x : X.W) : Y.h (g x) = X.h x := c x
  intro z m
  obtain ⟨x,a⟩ := t z m
  exact ⟨g x,(congrArg Site.z (ce x)).trans a⟩

def joins (X : Annals Γ) : ℕ :=
  ∑ᶠ z, ((Γ z).map (fun A => localJoins X.C (shape A) (row X.h z))).getD 0

/-- Finite evaluation on any list of distinct addresses containing all
images. In particular the input vertex set itself bounds the support,
without any sequentializability hypothesis. -/
theorem joins_eq_sum (X : Annals Γ) (s : Finset Addr)
    (h : ∀ v, (X.h v).z ∈ s) :
    joins X = ∑ z ∈ s, ((Γ z).map (fun A => localJoins X.C (shape A) (row X.h z))).getD 0 := by
  apply finsum_eq_sum_of_support_subset
  intro z m
  by_contra n
  apply m
  change ((Γ z).map (fun A => localJoins X.C (shape A) (row X.h z))).getD 0 = 0
  cases Γ z with
  | none => rfl
  | some A =>
    apply localJoins_empty (A:=shape A) (P:=row X.h z) (G:=X.C)
    intro v a
    exact n ((hit_row.mp a) ▸ h v)

theorem joins_eq_hit_sum (X : Annals Γ) :
    joins X = ∑ z ∈ Finset.univ.image (fun v => (X.h v).z),
      ((Γ z).map (fun A => localJoins X.C (shape A) (row X.h z))).getD 0 :=
  joins_eq_sum X _ fun v => Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

theorem joins_iso (i : X.toData.Iso Y.toData) : joins X = joins Y := by
  obtain ⟨e,a,_,c⟩ := i
  let f : X.W ≃ Y.W := e
  have p (u : X.W) : Y.h (f u) = X.h u := c u
  apply finsum_congr
  intro z
  cases Γ z with
  | none => rfl
  | some A => exact localJoins_map f a (fun u s => by simp only [row,p])

end PWS.LKStar.Units.Image
