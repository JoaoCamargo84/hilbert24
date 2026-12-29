import ProofsWithoutSyntax.LKStarHughesTarget
import ProofsWithoutSyntax.LKStarG6Image

/-!
# Couplings

`Coupling` is Hughes's Definition 2.2 with the fields of a combinatorial
proof. `Linking` is a coupling over an addressed target whose couples are
numbered, with the two signed tokens (i,false) and (i,true) of couple i.
`Coupling.linking` and `Linking.coupling` translate between them.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open Image (Annals iso_refl iso_symm iso_trans)
open Perm (Addr ASeq)
open Weak (Site target)
open Ports (flip)
open Graph (litLabel)

/-! ## Definition 2.2 -/

/-- A combinatorial proof without skew lifting. It may be empty. -/
structure Coupling {V κ : Type*} (P : SimpleGraph V) (ℓ : V → Atom κ) where
  W : Type
  [instFintype : Fintype W]
  C : SimpleGraph W
  colouring : Setoid W
  h : W → V
  p4Free : P4Free C
  isColouring : IsColouring C colouring
  isNice : IsNice C colouring
  isHom : IsHom C P h
  axiomatic : ∀ v, IsAxiomatic ℓ h (colourClass colouring v)

attribute [instance] Coupling.instFintype

namespace Coupling
variable {V κ : Type*} {P : SimpleGraph V} {ℓ : V → Atom κ}

def toData (X : Coupling P ℓ) : CPData P ℓ where
  W := X.W
  C := X.C
  colouring := X.colouring
  h := X.h

def ofProof (X : CombinatorialProof P ℓ) : Coupling P ℓ where
  W := X.W
  C := X.C
  colouring := X.colouring
  h := X.h
  p4Free := (isCograph_iff.mp X.isCograph).2
  isColouring := X.isColouring
  isNice := X.isNice
  isHom := X.isSkewFibration.1
  axiomatic := X.axiomatic

/-- Definition 2.3: a nonempty coupling with skew lifting is a proof. -/
def toProof (X : Coupling P ℓ) (n : Nonempty X.W) (h : IsSkewFibration X.C P X.h) :
    CombinatorialProof P ℓ where
  W := X.W
  C := X.C
  colouring := X.colouring
  h := X.h
  isCograph := isCograph_iff.mpr ⟨n,X.p4Free⟩
  isColouring := X.isColouring
  isNice := X.isNice
  isSkewFibration := h
  axiomatic := X.axiomatic

end Coupling

/-! ## Numbered couples -/

variable {ι κ μ : Type} {Γ Δ Θ : ASeq}

/-- Pulling a nice colouring back along a map whose image is a union of colours. -/
lemma nice_along {V : Type} {C : SimpleGraph V} {c : Setoid V} (h : IsNice C c)
    {f : Token κ → V} (inj : Function.Injective f)
    (col : ∀ u v, c.r (f u) (f v) ↔ u.1 = v.1) (all : ∀ u w, c.r (f u) w → ∃ v, f v = w) :
    IsNice (along C f) (wireColour κ) := by
  have cls (u : Token κ) : colourClass c (f u) = f '' colourClass (wireColour κ) u := by
    ext w
    constructor
    · intro m
      obtain ⟨v,rfl⟩ := all u w m
      exact ⟨v,(col u v).mp m,rfl⟩
    · rintro ⟨v,m,rfl⟩
      exact (col u v).mpr m
  have size (u) : (colourClass c (f u)).ncard = (colourClass (wireColour κ) u).ncard := by
    rw [cls,Set.ncard_image_of_injective _ inj]
  refine ⟨fun u => size u ▸ h.1 _,fun U hU hM => h.2 (f '' U) ?_ ?_⟩
  · rintro _ ⟨u,m,rfl⟩
    obtain ⟨a,b⟩ := hU u m
    exact ⟨(size u).trans a,cls u ▸ Set.image_mono b⟩
  · obtain ⟨⟨u,m⟩,all'⟩ := hM
    refine ⟨⟨_,u,m,rfl⟩,?_⟩
    rintro _ ⟨v,n,rfl⟩
    obtain ⟨w,⟨a,b⟩,q⟩ := all' v n
    refine ⟨f w,⟨⟨w,a,rfl⟩,b⟩,?_⟩
    rintro _ ⟨⟨x,k,rfl⟩,e⟩
    exact congrArg f (q x ⟨k,e⟩)

/-- Two dual literals with a common name, one end per sign. -/
structure Linking (Γ : ASeq) where
  ι : Type
  [fin : Fintype ι]
  C : SimpleGraph (Token ι)
  loc : Token ι → Loc
  name : ι → ℕ
  leaf : ∀ u, Leaf Γ (loc u) (litLabel name u)
  hom : ∀ {u v}, C.Adj u v → (raw Γ).Adj (loc u) (loc v)
  p4 : P4Free C
  col : IsColouring C (wireColour ι)
  nice : IsNice C (wireColour ι)

attribute [instance] Linking.fin

namespace Linking

/-- Isomorphism over the locations. The two targets need not be equal. -/
def Iso (X : Linking Γ) (Y : Linking Δ) : Prop :=
  ∃ e : X.ι ≃ Y.ι, (∀ u v, X.C.Adj u v ↔ Y.C.Adj (e u.1,u.2) (e v.1,v.2)) ∧
    ∀ u, Y.loc (e u.1,u.2) = X.loc u

variable {X : Linking Γ} {Y : Linking Δ} {Z : Linking Θ}

lemma Iso.refl (X : Linking Γ) : X.Iso X := ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ => rfl⟩

lemma Iso.symm (h : X.Iso Y) : Y.Iso X := by
  obtain ⟨e,a,b⟩ := h
  refine ⟨e.symm,fun u v => ?_,fun u => ?_⟩
  · have k := a (e.symm u.1,u.2) (e.symm v.1,v.2)
    simp only [Equiv.apply_symm_apply] at k
    exact k.symm
  · have k := b (e.symm u.1,u.2)
    simp only [Equiv.apply_symm_apply] at k
    exact k.symm

lemma Iso.trans (h : X.Iso Y) (k : Y.Iso Z) : X.Iso Z := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,c,d⟩ := k
  exact ⟨e.trans f,fun u v => (a u v).trans (c _ _),fun u => (d _).trans (b u)⟩

lemma Iso.card (h : X.Iso Y) : Fintype.card X.ι = Fintype.card Y.ι := Fintype.card_congr h.choose

/-- The same couples over a target that agrees where they lie. -/
def cast (X : Linking Γ) (e : Γ = Δ) : Linking Δ := e ▸ X

lemma cast_iso (X : Linking Γ) (e : Γ = Δ) : (X.cast e).Iso X := by
  subst e
  exact Iso.refl X

/-- The site below a token. -/
def site (X : Linking Γ) (u : Token X.ι) : Site Γ := (leaf_site (X.leaf u)).choose

lemma site_loc (X : Linking Γ) (u : Token X.ι) : Hughes.loc (X.site u) = X.loc u :=
  (leaf_site (X.leaf u)).choose_spec.1

lemma site_label (X : Linking Γ) (u : Token X.ι) : (X.site u).label = litLabel X.name u :=
  (leaf_site (X.leaf u)).choose_spec.2

lemma site_hom (X : Linking Γ) : IsHom X.C (target Γ) X.site := fun u v e => by
  rw [← loc_adj,X.site_loc,X.site_loc]
  exact X.hom e

/-- Forget the numbering. -/
def coupling (X : Linking Γ) : Coupling (target Γ) Site.label where
  W := Token X.ι
  C := X.C
  colouring := wireColour X.ι
  h := X.site
  p4Free := X.p4
  isColouring := X.col
  isNice := X.nice
  isHom := X.site_hom
  axiomatic u := by
    rw [wire_class]
    refine .inr ⟨_,_,by simp,rfl,X.name u.1,.inl ?_⟩
    rw [X.site_label,X.site_label]
    exact ⟨rfl,rfl⟩

theorem coupling_iso {Y : Linking Γ} :
    X.coupling.toData.Iso Y.coupling.toData ↔ X.Iso Y := by
  constructor
  · rintro ⟨φ,adj,col,over⟩
    change Token X.ι ≃ Token Y.ι at φ
    have pair (u v : Token X.ι) : u.1 = v.1 ↔ (φ u).1 = (φ v).1 := col u v
    have same (u : Token X.ι) : Y.site (φ u) = X.site u := over u
    let f (i : X.ι) := (φ (i,false)).1
    have rep (u : Token X.ι) : φ u = (f u.1,u.2) := by
      refine Prod.ext ((pair u (u.1,false)).mp rfl) ?_
      have r := (Y.site_label (φ u)).symm.trans ((congrArg Site.label (same u)).trans
        (X.site_label u))
      cases e : (φ u).2 <;> cases n : u.2 <;> first | rfl | simp [litLabel,e,n] at r
    have inj : Function.Injective f := fun i j m => (pair (i,false) (j,false)).mpr m
    have sur : Function.Surjective f := by
      intro j
      obtain ⟨u,e⟩ := φ.surjective (j,false)
      rw [rep] at e
      exact ⟨_,congrArg Prod.fst e⟩
    refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun u v => ?_,fun u => ?_⟩
    · change _ ↔ Y.C.Adj (f u.1,u.2) (f v.1,v.2)
      rw [← rep,← rep]
      exact adj u v
    · change Y.loc (f u.1,u.2) = _
      rw [← rep,← Y.site_loc,← X.site_loc,same]
  · rintro ⟨e,a,b⟩
    refine ⟨e.prodCongr (Equiv.refl Bool),a,fun u v => e.injective.eq_iff.symm,fun u => ?_⟩
    apply loc_injective
    exact (Y.site_loc _).trans ((b u).trans (X.site_loc u).symm)

end Linking

/-! ## Every coupling can be numbered -/

namespace Coupling

variable (X : Coupling (target Γ) Site.label)

/-- `Image.signing` without skew lifting and without a vertex. -/
theorem signs : ∃ (a : Quotient X.colouring → ℕ) (e : Token (Quotient X.colouring) ≃ X.W),
    (∀ u, (X.h (e u)).label = litLabel a u) ∧
    ∀ u v, X.colouring.r (e u) (e v) ↔ u.1 = v.1 := by
  let I := Quotient X.colouring
  let q : X.W → I := Quotient.mk X.colouring
  have classes (i : I) : ∃ (a : ℕ) (p n : X.W),
      (∀ x, q x = i ↔ x = p ∨ x = n) ∧
      (X.h p).label = .pos a ∧ (X.h n).label = .neg a := by
    obtain ⟨w,rfl⟩ := Quotient.exists_rep i
    rcases X.axiomatic w with ⟨x,_,l⟩|⟨p,n,_,m,a,r⟩
    · exact (Image.label_ne_one _ l).elim
    have eq (x) : q x = q w ↔ x = p ∨ x = n := by
      have k : q w = q x ↔ x ∈ colourClass X.colouring w := Quotient.eq
      rw [eq_comm,k,m]
      exact Iff.rfl
    rcases r with d|d
    · exact ⟨a,p,n,eq,d⟩
    · exact ⟨a,n,p,fun x => (eq x).trans or_comm,d.symm⟩
  choose a p n all labels using classes
  let f : Token I → X.W := fun u => if u.2 then n u.1 else p u.1
  have key (u) : q (f u) = u.1 := by
    apply (all _ _).mpr
    unfold f
    split <;> simp
  have sign (u) : (X.h (f u)).label = litLabel a u := by
    rcases u with ⟨i,_|_⟩
    · exact (labels i).1
    · exact (labels i).2
  have i : Function.Injective f := by
    intro u v eq
    have l := (sign u).symm.trans ((congrArg (fun w => (X.h w).label) eq).trans (sign v))
    apply Prod.ext ((key u).symm.trans ((congrArg q eq).trans (key v)))
    unfold litLabel at l
    cases hu : u.2 <;> cases hv : v.2 <;> simp [hu,hv] at l ⊢
  have s : Function.Surjective f := by
    intro x
    rcases (all (q x) x).mp rfl with h|h
    · exact ⟨(q x,false),h.symm⟩
    · exact ⟨(q x,true),h.symm⟩
  refine ⟨a,Equiv.ofBijective f ⟨i,s⟩,sign,?_⟩
  intro u v
  change X.colouring.r (f u) (f v) ↔ _
  rw [← show q (f u) = q (f v) ↔ X.colouring.r (f u) (f v) from Quotient.eq,key,key]

/-- Number the couples of an arbitrary coupling. -/
def linking : Linking Γ :=
  let e := X.signs.choose_spec.choose
  letI := Fintype.ofInjective (fun i => e (i,false))
    (fun _ _ h => congrArg Prod.fst (e.injective h))
  { ι := Quotient X.colouring
    C := along X.C e
    loc := fun u => loc (X.h (e u))
    name := X.signs.choose
    leaf := fun u => X.signs.choose_spec.choose_spec.1 u ▸ loc_leaf _
    hom := fun a => (loc_adj _ _).mpr (X.isHom a)
    p4 := along_p4 X.p4Free _
    col := fun u v h => X.isColouring ((X.signs.choose_spec.choose_spec.2 u v).mpr h)
    nice := nice_along X.isNice e.injective X.signs.choose_spec.choose_spec.2
      (fun _ w _ => e.surjective w) }

theorem linking_iso : X.linking.coupling.toData.Iso X.toData := by
  refine ⟨X.signs.choose_spec.choose,fun _ _ => Iff.rfl,
    fun u v => (X.signs.choose_spec.choose_spec.2 u v).symm,fun u => ?_⟩
  exact loc_injective (X.linking.site_loc u).symm

end Coupling

theorem Linking.linking_iso (X : Linking Γ) : X.coupling.linking.Iso X :=
  coupling_iso.mp X.coupling.linking_iso

end PWS.LKStar.Hughes
