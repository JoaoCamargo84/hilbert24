import ProofsWithoutSyntax.LKStarUnitECutImage

/-! G7e. The one extra move of the weak calculus.

Copying a residual context can give several singletons at the same leaf of
the same tensor copy. LK\*W has no contraction of live truth, so its image
keeps one of them. The move is defined on arbitrary Annals proofs from the
vertex map and the source graph alone. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_index iso_refl iso_symm iso_trans)

variable {Γ : ASeq} {X Y Z Z' : Annals Γ} {x y w : X.W}

/-- Two singletons over the same leaf with the same neighbours. -/
def Twin (X : Annals Γ) (x y : X.W) : Prop :=
  (X.h x).label = .one ∧ X.h x = X.h y ∧ ∀ w, X.C.Adj x w ↔ X.C.Adj y w

def Alike (X : Annals Γ) (x y : X.W) : Prop := x = y ∨ Twin X x y

/-- No two distinct vertices are twins. -/
def Plain (X : Annals Γ) : Prop := ∀ x y, Twin X x y → x = y

lemma Twin.symm (h : Twin X x y) : Twin X y x :=
  ⟨h.2.1 ▸ h.1,h.2.1.symm,fun w => (h.2.2 w).symm⟩

lemma Twin.trans (h : Twin X x y) (k : Twin X y w) : Twin X x w :=
  ⟨h.1,h.2.1.trans k.2.1,fun v => (h.2.2 v).trans (k.2.2 v)⟩

lemma Alike.symm (h : Alike X x y) : Alike X y x := h.imp Eq.symm Twin.symm

lemma Alike.trans (h : Alike X x y) (k : Alike X y w) : Alike X x w := by
  rcases h with rfl|h
  · exact k
  rcases k with rfl|k
  · exact .inr h
  exact .inr (h.trans k)

lemma Alike.site (h : Alike X x y) : X.h x = X.h y := by
  rcases h with rfl|h
  · rfl
  exact h.2.1

lemma Alike.adj (h : Alike X x y) (w : X.W) : X.C.Adj x w ↔ X.C.Adj y w := by
  rcases h with rfl|h
  · rfl
  exact h.2.2 w

lemma Alike.adj₂ {u v : X.W} (h : Alike X x y) (k : Alike X u v) :
    X.C.Adj x u ↔ X.C.Adj y v := by
  rw [h.adj,X.C.adj_comm,k.adj,X.C.adj_comm]

lemma Alike.eq (h : Alike X x y) (n : (X.h x).label ≠ .one) : x = y :=
  h.resolve_right (fun t => n t.1)

lemma colour_labels (X : Annals Γ) {x y : X.W} (r : X.colouring.r x y) :
    x = y ∨ DualLits (X.h x).label (X.h y).label := by
  have mx : x ∈ PWS.colourClass X.colouring x := X.colouring.refl x
  have my : y ∈ PWS.colourClass X.colouring x := r
  rcases X.axiomatic x with ⟨v,e,_⟩|⟨v,w,_,e,d⟩
  · rw [e] at mx my
    exact .inl (Eq.trans mx (Eq.symm my))
  · rw [e] at mx my
    rcases mx with rfl|mx <;> rcases my with rfl|my
    · exact .inl rfl
    · obtain rfl : y = w := my
      exact .inr d
    · obtain rfl : x = w := mx
      exact .inr d.symm
    · exact .inl (Eq.trans mx (Eq.symm my))

lemma dual_not_one {a b : Atom ℕ} (d : DualLits a b) : a ≠ .one ∧ b ≠ .one := by
  obtain ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := d <;> simp

/-- A vertex over truth is alone in its colour. -/
lemma colour_single (X : Annals Γ) {x y : X.W} (o : (X.h x).label = .one) (r : X.colouring.r x y) :
    x = y :=
  (colour_labels X r).resolve_right (fun d => (dual_not_one d).1 o)

lemma Alike.colour {u v : X.W} (h : Alike X x y) (k : Alike X u v)
    (one : Alike X x u → x = u) (two : Alike X y v → y = v) :
    X.colouring.r x u ↔ X.colouring.r y v := by
  by_cases a : (X.h x).label = .one
  · have b : (X.h y).label = .one := h.site ▸ a
    constructor
    · intro r
      have e := colour_single X a r
      subst u
      rw [two (h.symm.trans k)]
    · intro r
      have e := colour_single X b r
      subst v
      rw [one (h.trans k.symm)]
  · obtain rfl := h.eq a
    by_cases b : (X.h u).label = .one
    · have c : (X.h v).label = .one := k.site ▸ b
      refine iff_of_false (fun r => a ?_) (fun r => a ?_)
      · rw [← colour_single X b (X.colouring.symm r)]; exact b
      · rw [← colour_single X c (X.colouring.symm r)]; exact c
    · rw [k.eq b]

/-! ## Keeping some vertices of every class -/

structure Thins (X Z : Annals Γ) (e : Z.W → X.W) : Prop where
  inj : Function.Injective e
  site : ∀ u, Z.h u = X.h (e u)
  adj : ∀ u v, Z.C.Adj u v ↔ X.C.Adj (e u) (e v)
  colour : ∀ u v, Z.colouring.r u v ↔ X.colouring.r (e u) (e v)
  reps : ∀ x, ∃ u, Alike X x (e u)

/-- Z is X with some, but never all, members of a class of twins removed. -/
def Thin (X Z : Annals Γ) : Prop := ∃ e : Z.W → X.W, Thins X Z e

/-- Z keeps exactly one vertex of every class of twins, and every other
vertex of X. -/
def Collapse (X Z : Annals Γ) : Prop := Thin X Z ∧ Plain Z

lemma Thins.near {e : Z.W → X.W} (t : Thins X Z e) (u v : Z.W) :
    (∀ w, Z.C.Adj u w ↔ Z.C.Adj v w) ↔ ∀ w, X.C.Adj (e u) w ↔ X.C.Adj (e v) w := by
  constructor
  · intro h w
    obtain ⟨p,k⟩ := t.reps w
    rw [X.C.adj_comm,k.adj,X.C.adj_comm,← t.adj,h,t.adj,X.C.adj_comm,← k.adj,X.C.adj_comm]
  · intro h w
    rw [t.adj,t.adj]
    exact h _

theorem Thins.twin {e : Z.W → X.W} (t : Thins X Z e) (u v : Z.W) :
    Twin Z u v ↔ Twin X (e u) (e v) := by
  unfold Twin
  rw [t.site,t.site,t.near]

theorem Thins.alike {e : Z.W → X.W} (t : Thins X Z e) (u v : Z.W) :
    Alike Z u v ↔ Alike X (e u) (e v) :=
  or_congr t.inj.eq_iff.symm (t.twin u v)

theorem Thin.trans (h : Thin X Y) (k : Thin Y Z) : Thin X Z := by
  obtain ⟨e,a⟩ := h
  obtain ⟨f,b⟩ := k
  refine ⟨e ∘ f,a.inj.comp b.inj,fun u => (b.site u).trans (a.site _),
    fun u v => (b.adj u v).trans (a.adj _ _),fun u v => (b.colour u v).trans (a.colour _ _),?_⟩
  intro x
  obtain ⟨u,p⟩ := a.reps x
  obtain ⟨v,q⟩ := b.reps u
  exact ⟨v,p.trans ((a.alike _ _).mp q)⟩

lemma thins_of_iso (e : X.W ≃ Z.W) (a : ∀ u v, X.C.Adj u v ↔ Z.C.Adj (e u) (e v))
    (c : ∀ u v, X.colouring.r u v ↔ Z.colouring.r (e u) (e v)) (m : ∀ u, Z.h (e u) = X.h u) :
    Thins X Z e.symm where
  inj := e.symm.injective
  site u := by rw [← m,e.apply_symm_apply]
  adj u v := by rw [a,e.apply_symm_apply,e.apply_symm_apply]
  colour u v := by rw [c,e.apply_symm_apply,e.apply_symm_apply]
  reps x := ⟨e x,.inl (e.symm_apply_apply x).symm⟩

theorem Thin.of_iso (h : X.toData.Iso Z.toData) : Thin X Z := by
  obtain ⟨e,a,c,m⟩ := h
  exact ⟨_,thins_of_iso e a c m⟩

theorem Plain.map (p : Plain X) (h : X.toData.Iso Z.toData) : Plain Z := by
  obtain ⟨e,a,c,m⟩ := h
  have t := thins_of_iso (X:=X) (Z:=Z) e a c m
  exact fun u v k => t.inj (p _ _ ((t.twin u v).mp k))

theorem Collapse.map (h : Collapse X Z) (a : X.toData.Iso Y.toData)
    (b : Z.toData.Iso Z'.toData) : Collapse Y Z' :=
  ⟨(Thin.of_iso (iso_symm a)).trans (h.1.trans (.of_iso b)),h.2.map b⟩

/-- The representatives chosen do not matter. -/
theorem Collapse.unique (h : Collapse X Z) (k : Collapse X Z') : Z.toData.Iso Z'.toData := by
  obtain ⟨⟨e,a⟩,p⟩ := h
  obtain ⟨⟨f,b⟩,q⟩ := k
  choose g hg using fun u => b.reps (e u)
  choose g' hg' using fun u => a.reps (f u)
  have plain {u v} (h : Alike X (e u) (e v)) : u = v := ((a.alike u v).mpr h).elim id (p _ _)
  have plain' {u v} (h : Alike X (f u) (f v)) : u = v := ((b.alike u v).mpr h).elim id (q _ _)
  let i : Z.W ≃ Z'.W := ⟨g,g',fun u => (plain ((hg u).trans (hg' _))).symm,
    fun u => (plain' ((hg' u).trans (hg _))).symm⟩
  refine ⟨i,fun u v => ?_,fun u v => ?_,fun u => ?_⟩
  · exact (a.adj u v).trans (((hg u).adj₂ (hg v)).trans (b.adj _ _).symm)
  · refine (a.colour u v).trans (((hg u).colour (hg v) ?_ ?_).trans (b.colour _ _).symm)
    · exact fun h => congrArg e (plain h)
    · exact fun h => congrArg f (plain' h)
  · exact (b.site _).trans ((hg u).site.symm.trans (a.site u).symm)

/-! ## Existence, on every Annals proof -/

section Restrict
variable (X) (S : Set X.W) (reps : ∀ x, ∃ y ∈ S, Alike X x y)
include reps

private lemma rest (x : X.W) (n : (X.h x).label ≠ .one) : x ∈ S := by
  obtain ⟨y,m,a⟩ := reps x
  exact a.eq n ▸ m

private lemma closed {x y : X.W} (m : x ∈ S) (r : X.colouring.r x y) : y ∈ S := by
  rcases colour_labels X r with rfl|d
  · exact m
  · exact rest X S reps y (dual_not_one d).2

private lemma class_image (x : ↥S) : Subtype.val '' PWS.colourClass
    (X.colouring.comap Subtype.val) x = PWS.colourClass X.colouring x.val := by
  ext y
  constructor
  · rintro ⟨z,h,rfl⟩
    exact h
  · intro h
    exact ⟨⟨y,closed X S reps x.property h⟩,h,rfl⟩

/-- Restrict to a set meeting every class of twins. -/
def keepSome : Annals Γ where
  W := ↥S
  instFintype := Fintype.ofFinite _
  C := ⟨fun u v => X.C.Adj u.val v.val,⟨fun _ _ e => SimpleGraph.Adj.symm e⟩,
    ⟨fun _ e => X.C.irrefl e⟩⟩
  colouring := X.colouring.comap Subtype.val
  h := fun x => X.h x.val
  isCograph := by
    refine PWS.isCograph_iff.mpr ⟨?_,?_⟩
    · obtain ⟨x⟩ := X.isCograph.1
      obtain ⟨y,m,_⟩ := reps x
      exact ⟨⟨y,m⟩⟩
    · exact fun a b c d h => (PWS.isCograph_iff.mp X.isCograph).2 a b c d h
  isColouring := fun _ _ r => X.isColouring r
  isNice := by
    constructor
    · intro v
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective,class_image X S reps]
      exact X.isNice.1 _
    · intro U h m
      apply X.isNice.2 (Subtype.val '' U)
      · rintro _ ⟨u,hu,rfl⟩
        obtain ⟨a,b⟩ := h u hu
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective,class_image X S reps] at a
        exact ⟨a,(class_image X S reps u) ▸ Set.image_mono b⟩
      · refine ⟨m.1.image _,?_⟩
        rintro _ ⟨u,hu,rfl⟩
        obtain ⟨v,⟨mv,e⟩,un⟩ := m.2 u hu
        refine ⟨v.val,⟨⟨v,mv,rfl⟩,e⟩,?_⟩
        rintro _ ⟨⟨w,hw,rfl⟩,d⟩
        exact congrArg Subtype.val (un w ⟨hw,d⟩)
  isSkewFibration := by
    refine ⟨fun _ _ e => X.isSkewFibration.1 e,?_⟩
    intro v z a
    obtain ⟨u,b,c⟩ := X.isSkewFibration.2 v.val z a
    obtain ⟨w,m,k⟩ := reps u
    refine ⟨⟨w,m⟩,?_,?_⟩
    · change X.C.Adj v.val w
      rw [X.C.adj_comm,← k.adj,X.C.adj_comm]
      exact b
    · change ¬ (target Γ).Adj (X.h w) z
      rwa [← k.site]
  axiomatic := by
    intro v
    rcases X.axiomatic v.val with ⟨x,e,o⟩|⟨x,y,n,e,d⟩
    · have m : x ∈ S := by
        have : v.val ∈ PWS.colourClass X.colouring v.val := X.colouring.refl _
        rw [e] at this
        obtain rfl : v.val = x := this
        exact v.property
      refine .inl ⟨⟨x,m⟩,?_,o⟩
      apply Subtype.val_injective.image_injective
      rw [class_image X S reps,e,Set.image_singleton]
    · have mem (z) (h : z ∈ ({x,y} : Set X.W)) : z ∈ S := by
        rw [← e] at h
        exact closed X S reps v.property h
      refine .inr ⟨⟨x,mem x (by simp)⟩,⟨y,mem y (by simp)⟩,fun h => n (congrArg Subtype.val h),?_,d⟩
      apply Subtype.val_injective.image_injective
      rw [class_image X S reps,e,Set.image_pair]

theorem keepSome_thins : Thins X (keepSome X S reps) Subtype.val where
  inj := Subtype.val_injective
  site _ := rfl
  adj _ _ := Iff.rfl
  colour _ _ := Iff.rfl
  reps x := let ⟨y,m,a⟩ := reps x; ⟨⟨y,m⟩,a⟩

end Restrict

/-- Every Annals proof has a collapse. Nothing is assumed about its image. -/
theorem collapse_exists (X : Annals Γ) : ∃ Z, Collapse X Z := by
  let s : Setoid X.W := ⟨Alike X,fun _ => .inl rfl,Alike.symm,Alike.trans⟩
  let r (x : X.W) : X.W := (Quotient.mk s x).out
  have spec (x) : Alike X x (r x) := (Quotient.exact (Quotient.out_eq (Quotient.mk s x))).symm
  have same {x y} (h : Alike X x y) : r x = r y :=
    congrArg Quotient.out (Quotient.sound (s:=s) h)
  have t := keepSome_thins X (Set.range r) (fun x => ⟨r x,⟨x,rfl⟩,spec x⟩)
  refine ⟨_,⟨_,t⟩,?_⟩
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
  have k := (t.twin _ _).mp h
  apply Subtype.ext
  exact same ((spec x).trans (Alike.trans (.inr k) (spec y).symm))

theorem collapse_self (p : Plain X) : Collapse X Z ↔ X.toData.Iso Z.toData :=
  ⟨fun h => Collapse.unique ⟨.of_iso (iso_refl _),p⟩ h,fun h => ⟨.of_iso h,p.map h⟩⟩

end PWS.LKStar.Units.Image
