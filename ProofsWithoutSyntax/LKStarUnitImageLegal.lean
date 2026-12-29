import ProofsWithoutSyntax.LKStarUnitImageSign

/-! G7c. Proper colouring and the forbidden matching on the signed coordinates. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit hit_recs recs Represents Legal localJoins Piece)
open Weak (Edge Record)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {A : Formula}
  {N : NetAt ι} {a : Val ι} {u v : Token ι} {s : Path}


open Ports (flip)
namespace Signing
variable (d : Signing X ι)

lemma edge_iff : d.C.Adj u v ↔ ∃ x y, X.C.Adj x y ∧ d.e x = u ∧ d.e y = v :=
  Iff.rfl

lemma same {x y : X.W} (a : y ∈ colourClass X.colouring x) :
    d.e y = d.e x ∨ d.e y = flip (d.e x) :=
  Ports.same_pair _ _ ((d.colour x y).mp a).symm

lemma pair {x y : X.W} (m : d.e y = flip (d.e x)) :
    (colourClass X.colouring x).ncard = 2 := by
  have r : colourClass X.colouring x = {x,y} := by
    ext z
    constructor
    · intro hz
      rcases d.same hz with h|h
      · exact .inl (d.e.injective h)
      · exact .inr (d.e.injective (h.trans m.symm))
    · rintro (rfl|rfl)
      · exact X.colouring.refl _
      · exact (d.colour _ _).mpr (congrArg Prod.fst m).symm
  rw [r]
  have ne : x ≠ y := by
    rintro rfl
    have z : (d.e x).2 = !(d.e x).2 := congrArg Prod.snd m
    cases e : (d.e x).2 <;> simp [e] at z
  exact Set.ncard_pair ne

theorem legal : Legal d.C.Adj := by
  constructor
  · intro u v m
    obtain ⟨x,y,k,rfl,rfl⟩ := d.edge_iff.mp m
    exact fun c => X.isColouring ((d.colour _ _).mpr c) k
  · intro U ne closed matched
    have sub (u) (m : u ∈ U) : u ∈ Set.range d.e := by
      obtain ⟨v,⟨_,e⟩,_⟩ := matched u m
      obtain ⟨x,_,_,a,_⟩ := d.edge_iff.mp e
      exact ⟨x,a⟩
    apply X.isNice.2 (d.e ⁻¹' U)
    · intro x h
      obtain ⟨y,e⟩ := sub _ (closed _ h)
      refine ⟨d.pair e,?_⟩
      intro z g
      change d.e z ∈ U
      rcases d.same g with r|r
      · rw [r]; exact h
      · rw [r]; exact closed _ h
    · constructor
      · obtain ⟨u,m⟩ := ne
        obtain ⟨x,rfl⟩ := sub _ m
        exact ⟨x,m⟩
      · intro x m
        obtain ⟨v,⟨hv,r⟩,un⟩ := matched (d.e x) m
        obtain ⟨y,rfl⟩ := sub _ hv
        exact ⟨y,⟨hv,(d.adj _ _).mp r⟩,fun z b =>
          d.e.injective (un _ ⟨b.1,(d.adj _ _).mpr b.2⟩)⟩

end Signing

end PWS.LKStar.Units.Image
