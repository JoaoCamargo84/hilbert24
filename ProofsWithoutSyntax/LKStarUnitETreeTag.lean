import ProofsWithoutSyntax.LKStarTreeExact
import ProofsWithoutSyntax.LKStarUnitECompoundCertificate

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.CutTree

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers row target joins pairs singles
  joinOK_of_iso)
open PWS.LKStar.Units.Structural.Compound (Target Frame Calculation Lawful Reduce ForestReduce
  WeakReduce Images)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.CutTree (tag tag_eq Walk IsTree Linked Component links block block_eq
  blocks_finite residual Touch merge_iff merged_iff linked_initial linked_erase component_count)

/-! # Freshening all original occurrences once

The address tags are those of the unit-free development. They depend only
on the finite type of vertices, never on an edge order, a proof or a fibre.
-/

variable {V : Type} [Fintype V] {v w : V} {x y z : Addr} {Γ : ASeq}

def tagged (v : V) (Γ : ASeq) : ASeq := fun z =>
  if h : ∃ x, tag v x = z then Γ h.choose else none

@[simp] lemma tagged_at (v : V) (Γ : ASeq) (x : Addr) : tagged v Γ (tag v x) = Γ x := by
  have h : ∃ y, tag v y = tag v x := ⟨x,rfl⟩
  rw [tagged,dite_eq_left h,(tag_eq.mp h.choose_spec).2]

lemma tagged_live (m : tagged v Γ z ≠ none) : ∃ x, tag v x = z ∧ Γ x ≠ none := by
  by_cases h : ∃ x, tag v x = z
  · obtain ⟨x,rfl⟩ := h
    exact ⟨x,rfl,by rwa [tagged_at] at m⟩
  simp [tagged,h] at m

theorem tagged_target (v : V) (t : Target Γ) : Target (tagged v Γ) where
  inc := by
    intro y z a b h
    obtain ⟨_,rfl,_⟩ := tagged_live a
    obtain ⟨_,rfl,_⟩ := tagged_live b
    exact h.eq_of_length rfl
  fin := by
    apply (t.fin.image (tag v)).subset
    intro z m
    obtain ⟨x,a,b⟩ := tagged_live m
    exact ⟨x,b,a⟩

def tagSite (v : V) (u : Site Γ) : Site (tagged v Γ) :=
  ⟨tag v u.z, u.A, (tagged_at _ _ _).trans u.live, u.v⟩

theorem tagSite_spec (v : V) (u : Site Γ) :
    (tagSite v u).z = tag v u.z ∧ (tagSite v u).A = u.A ∧
    (tagSite v u).path = u.path ∧ (tagSite v u).label = u.label :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem tagSite_bijective (v : V) (Γ : ASeq) : Function.Bijective (tagSite (Γ:=Γ) v) := by
  constructor
  · intro u w eq
    have same := congrArg Site.path eq
    exact Site.unique (tag_eq.mp (congrArg Site.z eq)).2 same
  · rintro ⟨z,A,m,p⟩
    obtain ⟨x,rfl,_⟩ := tagged_live (v:=v) (Γ:=Γ) (z:=z) (by simp [m])
    exact ⟨⟨x,A,(tagged_at _ _ _).symm.trans m,p⟩,rfl⟩

theorem tagSite_adj (v : V) (u w : Site Γ) :
    (target (tagged v Γ)).Adj (tagSite v u) (tagSite v w) ↔ (target Γ).Adj u w := by
  obtain ⟨x,A,a,p⟩ := u
  obtain ⟨y,B,b,q⟩ := w
  by_cases h : x = y
  · subst y
    cases Option.some.inj (a.symm.trans b)
    exact Units.Image.target_here.trans Units.Image.target_here.symm
  · have same {Δ : ASeq} {s t : Site Δ} (m : (target Δ).Adj s t) : s.z = t.z := by
      cases m; rfl
    exact iff_of_false (fun e => h (tag_eq.mp (same e)).2) (fun e => h (same e))

/-- Transport of the Annals object, keeping its vertices, edges and colours. -/
def tagProof (v : V) (X : Annals Γ) : Annals (tagged v Γ) where
  W := X.W
  C := X.C
  colouring := X.colouring
  h := tagSite v ∘ X.h
  isCograph := X.isCograph
  isColouring := X.isColouring
  isNice := X.isNice
  axiomatic := X.axiomatic
  isSkewFibration := by
    refine ⟨fun _ _ e => (tagSite_adj _ _ _).mpr (X.isSkewFibration.1 e),?_⟩
    intro u w a
    obtain ⟨p,rfl⟩ := (tagSite_bijective v Γ).2 w
    obtain ⟨q,b,c⟩ := X.isSkewFibration.2 u p ((tagSite_adj _ _ _).mp a)
    exact ⟨q,b,fun d => c ((tagSite_adj _ _ _).mp d)⟩

lemma tag_row (v : V) (X : Annals Γ) (x : Addr) :
    row (tagProof v X).h (tag v x) = row X.h x := by
  funext u p
  change (tag v (X.h u).z = tag v x ∧ (X.h u).path = p) = _
  simp [row]

theorem tagProof_join (v : V) (X : Annals Γ) : JoinOK (tagProof v X) ↔ JoinOK X := by
  constructor
  · intro h x A m
    have k := h _ A ((tagged_at v Γ x).trans m)
    rw [tag_row] at k
    exact k
  · intro h z A m
    obtain ⟨x,rfl,_⟩ := tagged_live (v:=v) (Γ:=Γ) (z:=z) (by simp [m])
    rw [tag_row]
    exact h x A ((tagged_at _ _ _).symm.trans m)

theorem tagProof_unit (v : V) (X : Annals Γ) : UnitOK (tagProof v X) ↔ UnitOK X := by
  constructor
  · intro h x A m
    have k := h _ A ((tagged_at v Γ x).trans m)
    rw [tag_row] at k
    exact k
  · intro h z A m
    obtain ⟨x,rfl,_⟩ := tagged_live (v:=v) (Γ:=Γ) (z:=z) (by simp [m])
    rw [tag_row]
    exact h x A ((tagged_at _ _ _).symm.trans m)

theorem tagProof_iso (v : V) {X Y : Annals Γ} (h : X.toData.Iso Y.toData) :
    (tagProof v X).toData.Iso (tagProof v Y).toData := by
  obtain ⟨e,a,c,m⟩ := h
  exact ⟨e,a,c,fun u => congrArg (tagSite v) (m u)⟩

end PWS.LKStar.Units.Structural.CutTree
