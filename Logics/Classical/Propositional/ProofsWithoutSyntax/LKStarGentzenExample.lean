import ProofsWithoutSyntax.LKStarGentzenSchedule
import ProofsWithoutSyntax.LKStarElementaryEndpoints

/-! Consequences for arbitrary supplied representatives and the
seven-root example. G6 is used here only to show that initial supplies
exist. The class counts apply to every such choice. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Gentzen

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Perm (Addr ASeq Val)
open Compound Cell

open Weak.Full (FPT FProves FGood)


namespace Schedule

open CutTree (State Diagram Node Touch Linked)
variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D}
  {R : Finset E} {e : E} {v : V} {vs ws : List V} {es fs : List E}
  {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}

variable [Fintype E] {I : D.Input} {Z : Annals D.Ω}

omit [Fintype V] [Fintype E] in
theorem supplied (I : D.Input) : Nonempty (Supply I) := by
  have h : ∀ v, ∃ p : Paper (D.Γ v), p.cp.toData.Iso (I.X v).toData := by
    intro v
    obtain ⟨t,u,g,i⟩ := (full_image_iff (D.target v).inc (D.target v).fin _).mpr (I.ok v)
    exact ⟨⟨t,u,g⟩,iso_symm i⟩
  choose p hp using h
  exact ⟨⟨p,hp⟩⟩

def Attains (a : Supply I) (es : List E) (Z : Annals D.Ω) :=
  ∃ x log t r, Complete a es x log t r ∧ r.cp.toData.Iso Z.toData

theorem supply_independent (a b : Supply I) : Attains a es Z ↔ Attains b es Z :=
  (classes a).trans (classes b).symm

theorem elementary_iff (a : Supply I) :
    Attains a es Z ↔ Elementary.Attains (CutTree.start I) es Z :=
  (classes a).trans Elementary.attains_iff.symm

/-- Take the actual translated final papers as representatives. -/
def outputClasses (a : Supply I) (es : List E) : Set (Set (Annals D.Ω)) :=
  {S | ∃ x log t r, Complete a es x log t r ∧ S = {Y | r.cp.toData.Iso Y.toData}}

theorem outputClasses_eq (a : Supply I) (es : List E) :
    outputClasses a es = Elementary.classes (CutTree.start I) es := by
  ext S
  constructor
  · rintro ⟨x,log,t,r,k,rfl⟩
    obtain ⟨u,U,h,g,i⟩ := (elementary_iff a).mp (show Attains a es r.cp from
      ⟨x,log,t,r,k,iso_refl _⟩)
    exact ⟨u,U,h,g,Set.ext fun _ => ⟨iso_trans i,iso_trans (iso_symm i)⟩⟩
  · rintro ⟨u,U,h,g,rfl⟩
    obtain ⟨x,log,t,r,k,i⟩ := (elementary_iff a).mpr
      (show Elementary.Attains (CutTree.start I) es U from ⟨u,U,h,g,iso_refl _⟩)
    exact ⟨x,log,t,r,k,Set.ext fun _ => ⟨iso_trans i,iso_trans (iso_symm i)⟩⟩

open CutTree.Example (input diagram f)

theorem class_counts (a : Supply input) :
    (outputClasses a [CutTree.Example.e,f]).ncard = 4 ∧
    (outputClasses a [f,CutTree.Example.e]).ncard = 2 := by
  rw [outputClasses_eq,outputClasses_eq]
  exact Elementary.class_counts

theorem order_dependence (a : Supply input) :
    ∃ Z : Annals diagram.Ω, Nat.card Z.W = 10 ∧
      Attains a [CutTree.Example.e,f] Z ∧ ¬ Attains a [f,CutTree.Example.e] Z := by
  obtain ⟨Z,_,n,h,k⟩ := CutTree.Example.order_dependence
  exact ⟨Z,n,(classes a).mpr h,fun u => k ((classes a).mp u)⟩

end Schedule

end PWS.LKStar.Gentzen
