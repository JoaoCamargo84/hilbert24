import ProofsWithoutSyntax.LKStarUnitECompoundLayout
import ProofsWithoutSyntax.LKStarCompoundPicture

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Comparing the calculated graph with an Annals proof

The vertex set consists of exactly the signed tokens used in the drawing.
The missing end of a singleton occurs in no drawing, so it is not a
vertex. No ordering of vertices, wire names, or proof witness is fixed. -/

open PWS.LKStar.Units.Image (Site Annals Signing Matches row)
open PWS.LKStar.Units.Structural.Weak (WPT WProves)
open PWS.LKStar.Weak (Edge Record)
open PWS.LKStar.Compound (label_edge label_record)
variable {Γ : ASeq} {X Y : Annals Γ} {N M : NetAt ℕ} {zs : List Addr} {l : Rows}
  {t : Perm.PT} {p : WPT} {ι : Type} {f : ι → ℕ} {u v : Token ι}

abbrev Vertices (N : NetAt ι) := {u // Used N u}

def Picture (X : Annals Γ) (N : NetAt ι) : Prop :=
  ∃ e : Vertices N ≃ X.W,
    (∀ u v, Edge (Perm.E N) u.val v.val ↔ X.C.Adj (e u) (e v)) ∧
    (∀ u v, u.val.1 = v.val.1 ↔ X.colouring.r (e u) (e v)) ∧
    (∀ u z s, Record (Perm.E N) u.val z s ↔ row X.h z (e u) s)

def View (X : Annals Γ) (zs : List Addr) (l : Rows) :=
  FitsAt Γ zs l ∧ ∃ N, Layout zs l N ∧ Picture X N

lemma Picture.iso {N : NetAt ι} (a : Picture X N) (b : Picture Y N) : X.toData.Iso Y.toData := by
  obtain ⟨i,r,s,h⟩ := a
  obtain ⟨j,t,u,k⟩ := b
  refine PWS.LKStar.Image.iso_index i j (fun x y => (r x y).symm.trans (t x y))
    (fun x y => (s x y).symm.trans (u x y)) ?_
  intro x
  have q := (k x _ _).mp ((h x _ _).mpr ⟨rfl,rfl⟩)
  exact Site.unique q.1 q.2

lemma Picture.map {N : NetAt ι} (a : Picture X N) (e : X.toData.Iso Y.toData) : Picture Y N := by
  obtain ⟨i,r,s,h⟩ := a
  obtain ⟨f,b,c,m⟩ := e
  let g : X.W ≃ Y.W := f
  have eq (x : X.W) : Y.h (g x) = X.h x := m x
  refine ⟨i.trans g,fun u v => (r u v).trans (b _ _),fun u v => (s u v).trans (c _ _),?_⟩
  intro u z w
  simpa only [row,Equiv.trans_apply,eq] using h u z w

theorem View.iso (a : View X zs l) (b : View Y zs l) : X.toData.Iso Y.toData := by
  obtain ⟨_,N,d,i⟩ := a
  obtain ⟨_,M,g,j⟩ := b
  obtain rfl := d.unique g
  exact i.iso j

theorem View.map (a : View X zs l) (e : X.toData.Iso Y.toData) : View Y zs l :=
  let ⟨t,_,d,i⟩ := a
  ⟨t,_,d,i.map e⟩

/-- The vertices named by the forest are exactly the signed coordinates. -/
theorem picture_of_matches {d : Signing X ι} {K : NetAt ι} (m : Matches d (Perm.E K)) :
    Picture X K := by
  have mem (u) : Used K u ↔ ∃ x, d.e x = u := by
    constructor
    · rintro ⟨z,k⟩
      cases e : K z with
      | none => rw [Perm.toksAt_of_none e] at k; exact (Multiset.notMem_zero _ k).elim
      | some a =>
        rw [Perm.toksAt_of_some e] at k
        obtain ⟨s,r⟩ := mem_support.mp k
        obtain ⟨x,p,_⟩ := (m.records u z s).mp ⟨_,by rw [Perm.E,e]; rfl,r⟩
        exact ⟨x,p⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨g,n,r⟩ := (m.records (d.e x) _ _).mpr ⟨x,rfl,rfl,rfl⟩
      obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp n
      refine ⟨(X.h x).z,?_⟩
      rw [Perm.toksAt_of_some e]
      exact mem_support.mpr ⟨_,r⟩
  let e : X.W ≃ Vertices K :=
    Equiv.ofBijective (fun x => ⟨d.e x,(mem _).mpr ⟨x,rfl⟩⟩) ⟨
      fun x y k => d.e.injective (congrArg Subtype.val k),
      fun ⟨w,k⟩ => by
        obtain ⟨x,rfl⟩ := (mem w).mp k
        exact ⟨x,rfl⟩⟩
  refine ⟨e.symm,?_,?_,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (m.edges _ _).trans (d.adj x y)
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (d.colour x y).symm
  · intro u z s
    obtain ⟨x,rfl⟩ := e.surjective u
    rw [Equiv.symm_apply_apply]
    exact (m.records _ _ _).trans (d.row_iff x)

/-- A picture does not depend on the wire names. -/
theorem Picture.rename {K : NetAt ι} (p : Picture X K) (i : Function.Injective f) :
    Picture X (Wide.move f K) := by
  have inj : Function.Injective (Prod.map f id : Token ι → Token ℕ) :=
    i.prodMap Function.injective_id
  have h (z) : Perm.E (Wide.move f K) z = (Perm.E K z).map (Graph.rename f) := by
    simp only [Perm.E,Wide.move,Option.map_map]
    congr 1
    funext v
    exact graph_rename v f
  have used (w : Token ℕ) : Used (Wide.move f K) w ↔ ∃ u, Used K u ∧ Prod.map f id u = w := by
    constructor
    · rintro ⟨z,k⟩
      rw [toksAt_move] at k
      obtain ⟨u,a,rfl⟩ := Multiset.mem_map.mp k
      exact ⟨u,⟨z,a⟩,rfl⟩
    · rintro ⟨u,⟨z,k⟩,rfl⟩
      exact ⟨z,by rw [toksAt_move]; exact Multiset.mem_map_of_mem _ k⟩
  obtain ⟨g,a,c,r⟩ := p
  let e : Vertices K ≃ Vertices (Wide.move f K) :=
    Equiv.ofBijective (fun u => ⟨Prod.map f id u.val,(used _).mpr ⟨u.val,u.property,rfl⟩⟩) ⟨
      fun x y k => Subtype.ext (inj (congrArg Subtype.val k)),
      fun ⟨w,k⟩ => by
        obtain ⟨u,m,rfl⟩ := (used w).mp k
        exact ⟨⟨u,m⟩,rfl⟩⟩
  refine ⟨e.symm.trans g,?_,?_,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (label_edge i h).symm.trans (a x y)
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact i.eq_iff.trans (c x y)
  · intro u z s
    obtain ⟨x,rfl⟩ := e.surjective u
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (label_record i h).symm.trans (r x z s)

theorem picture_core (hp : WProves p Γ) (k : Weak.core p = t)
    {f : t.Wire → ℕ} (i : Function.Injective f) :
    Picture (Weak.toCombinatorialProof hp) (Perm.annotate t f) := by
  subst k
  obtain ⟨d,m⟩ := Structural.Image.core_matching hp (Equiv.refl _)
  rw [Perm.direct_eq_E (Weak.core_proves hp.good).1] at m
  have eq : Perm.annotate (Weak.core p) f =
      Wide.move f (Perm.annotate (Weak.core p) (Equiv.refl _)) :=
    funext fun z => Perm.annotate_comp (Weak.core p) (Equiv.refl _) f z
  rw [eq]
  exact (picture_of_matches m).rename i

end PWS.LKStar.Units.Structural.Compound
