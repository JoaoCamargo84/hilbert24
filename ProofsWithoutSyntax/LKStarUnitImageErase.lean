import ProofsWithoutSyntax.LKStarUnitImageFlat
import ProofsWithoutSyntax.LKStarUnitImageStrong

/-! G7c. The list presentation over the original Hughes proposition. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit hit_recs recs Represents Legal localJoins Piece)
open Weak (Edge Record)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {A : Formula}
  {N : NetAt ι} {a : Val ι} {u v : Token ι} {s : Path}


open PWS.LKStar.Image (ends)

variable {Δ : Seq} {Z : Listed Δ} {p : Deriv Δ}

theorem realizes_of_iso (i : Z.toData.Iso (toCombinatorialProof p).toData) :
    Realizes (Perm.erase p) (address Z) := by
  obtain ⟨φ,a,c,h⟩ := i
  let g : Z.W ≃ Vertex p := φ
  have adj (x y : Z.W) : Z.C.Adj x y ↔ (proofGraph p).Adj (g x) (g y) := a x y
  have tip (x : Z.W) : leaf p (g x) = Z.h x := h x
  let d : Signing (address Z) p.Wire := {
    name := p.varOf
    e := ⟨fun x => (g x).val,fun _ _ k => g.injective (Subtype.ext k)⟩
    live := by
      intro u
      constructor
      · rintro ⟨x,rfl⟩
        exact (g x).property
      · intro m
        obtain ⟨x,k⟩ := g.surjective ⟨u,m⟩
        exact ⟨x,congrArg Subtype.val k⟩
    label := by
      intro x
      change (slotsEquiv Δ (Z.h x)).label = unitLabel p.varOf (g x).val
      exact (slots_label _).trans ((congrArg (seqGraph Δ).label (tip x).symm).trans (leaf_label p _))
    colour := c }
  refine ⟨_,d,Perm.toPTWire p (Perm.roots Δ.length),?_⟩
  erw [erase_direct p (id : p.Wire → p.Wire)]
  let f := Equiv.refl p.Wire
  have k (x : Z.W) : ends f (g x).val = d.e x := rfl
  constructor
  · intro u z s
    erw [placed_record p f]
    constructor
    · rintro ⟨y,rfl,m⟩
      obtain ⟨x,rfl⟩ := g.surjective y
      refine ⟨x,rfl,?_⟩
      simp only [row,Function.comp_apply,tip] at m
      exact m
    · rintro ⟨x,rfl,m⟩
      refine ⟨g x,k x,?_⟩
      simp only [row,Function.comp_apply]
      erw [tip x]
      exact m
  · intro u v
    constructor
    · intro b
      obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := placed_live p f b
      obtain ⟨x,rfl⟩ := g.surjective x
      obtain ⟨y,rfl⟩ := g.surjective y
      exact (d.adj x y).mpr ((adj x y).mpr ((placed_edge p f _ _).mp b))
    · intro b
      obtain ⟨x,y,m,rfl,rfl⟩ := d.edge_iff.mp b
      exact (placed_edge p f _ _).mpr ((adj x y).mp m)

theorem iso_of_placed (d : Signing (address Z) ι) (f : p.Wire ≃ ι)
    (r : Matches d (placed p f)) :
    Z.toData.Iso (toCombinatorialProof p).toData := by
  have per (x : Z.W) : ∃ y : Vertex p, ends f y.val = d.e x ∧ leaf p y = Z.h x := by
    have k : d.rows ((address Z).h x).z (d.e x) ((address Z).h x).path :=
      ⟨x,rfl,rfl,rfl⟩
    obtain ⟨y,e,m,n⟩ := (placed_record p f).mp ((r.records _ _ _).mpr k)
    exact ⟨y,e,(slotsEquiv Δ).injective (Site.unique m n)⟩
  choose g eq tip using per
  have j : Function.Bijective g := by
    constructor
    · intro x y h
      apply d.e.injective
      rw [← eq,← eq,h]
    · intro y
      have h := (placed_record (z := (slotsEquiv Δ (leaf p y)).z)
        (s := (slotsEquiv Δ (leaf p y)).path) (u := ends f y.val) p f).mpr ⟨y,rfl,rfl,rfl⟩
      obtain ⟨x,m,_⟩ := (r.records _ _ _).mp h
      exact ⟨x,Subtype.ext ((ends f).injective ((eq x).trans m))⟩
  refine ⟨Equiv.ofBijective g j,?_,?_,tip⟩
  · intro x y
    change (address Z).C.Adj x y ↔ (proofGraph p).Adj (g x) (g y)
    erw [← placed_edge p f,eq,eq,r.edges,d.adj]
  · intro x y
    change (address Z).colouring.r x y ↔ (g x).val.1 = (g y).val.1
    erw [d.colour,← eq,← eq]
    exact f.injective.eq_iff

theorem erase_iff (p : Deriv Δ) (Z : Listed Δ) :
    Realizes (Perm.erase p) (address Z) ↔
    Z.toData.Iso (toCombinatorialProof p).toData := by
  refine ⟨?_,realizes_of_iso⟩
  rintro ⟨ι,d,f,h⟩
  let w := Perm.toPTWire p (Perm.roots Δ.length)
  let g := w.symm.trans f
  have e : ⇑f = g ∘ w := by
    funext x
    exact congrArg f (w.symm_apply_apply x).symm
  erw [e,erase_direct p g] at h
  exact iso_of_placed d g h

end PWS.LKStar.Units.Image
