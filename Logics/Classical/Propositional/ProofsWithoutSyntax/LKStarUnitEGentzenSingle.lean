import ProofsWithoutSyntax.LKStarUnitEGentzenTerm
import ProofsWithoutSyntax.LKStarUnitEGentzenAgreement

/-! The two directions over the fixed residual sequent. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A B : Formula} {Z : Annals Ω}
  {f : Frame Γ Δ Ω i j A} {p p' : Paper Γ} {q q' : Paper Δ} {r r' : Paper Ω}
  {xs ys zs : List Addr} {a b c : Code} {L M : Seq} {l m : Rows}
  {E : Type} {e : E} {w : Bool}

theorem Elim.project (k : Elim f p q r) : Reduce f p.cp q.cp r.cp := by
  have t := k.large
  obtain ⟨xs,ys,L,M,a,b,c,u,v,o,_⟩ := k
  exact (large_reduce f ⟨u.inc,finite_of_enum u.enum⟩ ⟨v.inc,finite_of_enum v.enum⟩
    o.inc p.joins q.joins).mp t

theorem Elim.forest (k : Elim f p q r) : ForestReduce f p.cp q.cp r.cp :=
  (forest_compatibility p.joins q.joins).mp k.project

theorem eliminate (f : Frame Γ Δ Ω i j A) (u : Target Γ) (v : Target Δ)
    (o : Perm.Incomp Ω) (p : Paper Γ) (q : Paper Δ) (e : E) :
    ∃ r, Elim f p q r ∧ Directed w (.cut e f o (.leaf p) (.leaf q)) (.leaf r) ∧
      Reduce f p.cp q.cp r.cp ∧ ForestReduce f p.cp q.cp r.cp := by
  obtain ⟨r,k⟩ := elim_total f u v o p q
  exact ⟨r,k,k.expands e o,k.project,k.forest⟩

theorem lift_output (f : Frame Γ Δ Ω i j A) (u : Target Γ) (v : Target Δ)
    (o : Perm.Incomp Ω) (h : Reduce f p.cp q.cp Z) :
    ∃ r, Elim f p q r ∧ r.cp.toData.Iso Z.toData :=
  large_lifts f o ((large_reduce f u v o p.joins q.joins).mpr h)

def Reach (f : Frame Γ Δ Ω i j A) (p : Paper Γ) (q : Paper Δ) (Z : Annals Ω) :=
  ∃ r, Elim f p q r ∧ r.cp.toData.Iso Z.toData

theorem reach_iff (f : Frame Γ Δ Ω i j A) (u : Target Γ) (v : Target Δ)
    (o : Perm.Incomp Ω) : Reach f p q Z ↔ Reduce f p.cp q.cp Z := by
  refine ⟨?_,lift_output f u v o⟩
  rintro ⟨r,k,h⟩
  exact k.project.map (iso_refl _) (iso_refl _) h

theorem reach_forest (f : Frame Γ Δ Ω i j A) (u : Target Γ) (v : Target Δ)
    (o : Perm.Incomp Ω) : Reach f p q Z ↔ ForestReduce f p.cp q.cp Z :=
  (reach_iff f u v o).trans (forest_compatibility p.joins q.joins)

theorem elim_iff (f : Frame Γ Δ Ω i j A) (u : Target Γ) (v : Target Δ) :
    Elim f p q r ↔ Reduce f p.cp q.cp r.cp := by
  refine ⟨Elim.project,fun h => ?_⟩
  obtain ⟨_,k,d⟩ := lift_output f u v r.proves.2.2 h
  exact k.change (.refl _) (.refl _) (related_iff.mpr d)

theorem reach_congr {Z' : Annals Ω} (h : Related p p') (g : Related q q')
    (i : Z.toData.Iso Z'.toData) : Reach f p q Z ↔ Reach f p' q' Z' := by
  constructor
  · rintro ⟨r,k,d⟩; exact ⟨r,k.change h g (.refl _),iso_trans d i⟩
  · rintro ⟨r,k,d⟩; exact ⟨r,k.change h.symm g.symm (.refl _),iso_trans d (iso_symm i)⟩

theorem reach_context {Ξ : ASeq} {p₀ p₁ : Paper Ξ} (C : Weak.Full.Context)
    (a : C.Ordinary) (h : Related p₀ p₁) (b : FProves (C.plug p₀.tree) Γ) :
    ∃ k : FProves (C.plug p₁.tree) Γ, ∀ (q : Paper Δ) (Z : Annals Ω),
      Reach f ⟨_,b,(Weak.Full.Context.ordinary_plug a).mpr p₀.ord⟩ q Z ↔
      Reach f ⟨_,k,(Weak.Full.Context.ordinary_plug a).mpr p₁.ord⟩ q Z := by
  obtain ⟨k,e⟩ := h.context C a b
  exact ⟨k,fun q Z => reach_congr e (.refl q) (iso_refl Z.toData)⟩

end PWS.LKStar.Units.Structural.Gentzen
