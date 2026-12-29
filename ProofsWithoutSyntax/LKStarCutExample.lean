import ProofsWithoutSyntax.LKStarCutGrid

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Exact graphs of the two oriented cuts -/

namespace Grid

/-- The four couples are indexed by the original two axiom choices.
For either orientation i indexes the receiving proof, j the copied one. -/
def couples (s : Bool) : Bool × Bool ≃ Wires (side s) (side (!s)) where
  toFun p := .inr (hits s p.1,p.2)
  invFun
    | .inl i => (i.property (used s i.val)).elim
    | .inr (i,j) => (i.val,j)
  left_inv _ := rfl
  right_inv := by
    rintro (i|⟨i,j⟩)
    · exact (i.property (used s i.val)).elim
    · rfl

def cell (s i j b : Bool) : Ends (side s) (side (!s)) := (couples s (i,j),b)

lemma all_cells (s : Bool) :
    Function.Bijective (fun p : (Bool × Bool) × Bool => cell s p.1.1 p.1.2 p.2) :=
  (Equiv.prodCongr (couples s) (Equiv.refl Bool)).bijective

lemma lproj (s i j : Bool) :
    proj (side s) (side (!s)) (cell s i j (!s)) = Sum.inl (i,!s) :=
  proj_hit (R:=side (!s)) (hits s i) (v:=(j,!s)) (used (!s) j)

lemma rproj (s i j : Bool) :
    proj (side s) (side (!s)) (cell s i j s) = Sum.inr (hits s i,j,s) := by
  refine proj_cp (R:=side (!s)) (hits s i) (v:=(j,s)) ?_
  intro k
  have e : s = !s := (Port.root_info k).2
  cases s <;> contradiction

theorem sites (s i j : Bool) :
    ((out s).h (cell s i j (!s))).z = w s ∧
    ((out s).h (cell s i j s)).z = w (!s) := by
  constructor
  · change ((frame s).tip _).z = _
    rw [(frame s).left_tip (lproj s i j)]
    exact branch s i
  · change ((frame s).tip _).z = _
    rw [(frame s).right_tip (rproj s i j)]
    have e := branch (!s) j
    rw [Bool.not_not] at e
    exact e

/-- K₂,₂ on the side whose witnesses receive new names. -/
theorem complete_bipartite (s i j k l : Bool) :
    (out s).C.Adj (cell s i j (!s)) (cell s k l (!s)) ↔ i ≠ k := by
  change (graphOf _ _).Adj _ _ ↔ _
  rw [adj_def,lproj,lproj]
  exact partner_adj s i k

/-- Two independent K₂'s on the side being copied. -/
theorem two_edges (s i j k l : Bool) :
    (out s).C.Adj (cell s i j s) (cell s k l s) ↔ i = k ∧ j ≠ l := by
  change (graphOf _ _).Adj _ _ ↔ _
  rw [adj_def,rproj,rproj]
  change (hits s i = hits s k ∧ (side (!s)).g.Adj (j,s) (l,s)) ↔ _
  rw [Equiv.apply_eq_iff_eq]
  have a := partner_adj (!s) j l
  rw [Bool.not_not] at a
  exact and_congr_right (fun _ => a)

theorem no_cross (s i j k l : Bool) :
    ¬ (out s).C.Adj (cell s i j (!s)) (cell s k l s) := by
  change ¬ (graphOf _ _).Adj _ _
  rw [adj_def,lproj,rproj]
  exact id

theorem pairs (s i j k l b c : Bool) :
    (out s).colouring.r (cell s i j b) (cell s k l c) ↔ i = k ∧ j = l := by
  change couples s (i,j) = couples s (k,l) ↔ _
  rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq]


/-! ## Negative control

Duplicate both residual graphs separately, with the same four
cross pairs. Each vertex has exactly one neighbour in the full set. -/

abbrev V := Token (Bool × Bool)

def wrong : SimpleGraph V where
  Adj u v := u.2 = v.2 ∧
    if u.2 then u.1.1 ≠ v.1.1 ∧ u.1.2 = v.1.2 else u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2
  symm := by
    constructor
    rintro u v ⟨e,h⟩
    refine ⟨e.symm,?_⟩
    rw [← e]
    cases a : u.2 <;> simp only [a, Bool.false_eq_true,ite_false,ite_true] at h ⊢
    · exact ⟨h.1.symm,Ne.symm h.2⟩
    · exact ⟨Ne.symm h.1,h.2.symm⟩
  loopless := by
    constructor
    intro u
    simp

def neighbour (u : V) : V :=
  if u.2 then ((!u.1.1,u.1.2),true) else ((u.1.1,!u.1.2),false)

lemma wrong_adj (u v : V) : wrong.Adj u v ↔ v = neighbour u := by
  rcases u with ⟨⟨i,j⟩,b⟩
  rcases v with ⟨⟨k,l⟩,c⟩
  cases b <;> cases c <;> simp [wrong,neighbour] <;> cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem four_disjoint_edges : InducesMatching wrong Set.univ := by
  refine ⟨Set.univ_nonempty,fun u _ => ⟨neighbour u,⟨Set.mem_univ _,(wrong_adj _ _).mpr rfl⟩,?_⟩⟩
  exact fun v m => (wrong_adj _ _).mp m.2

theorem symmetric_not_nice : ¬ IsNice wrong (wireColour (Bool × Bool)) := by
  intro a
  refine a.2 Set.univ ?_ four_disjoint_edges
  intro u _
  rw [wire_class]
  exact ⟨by simp,Set.subset_univ _⟩

end Grid

end PWS.LKStar.Atomic
