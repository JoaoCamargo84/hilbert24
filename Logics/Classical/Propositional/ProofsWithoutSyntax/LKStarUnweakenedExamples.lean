import ProofsWithoutSyntax.LKStarUnweakenedCut
import ProofsWithoutSyntax.LKStarCompoundCoverage
import ProofsWithoutSyntax.LKStarCompoundObstruction

/-!
# Both hypotheses on the inputs are needed

In Example A of G8b only one input is unweakened, and a result loses a root. In Example B both
inputs are unweakened, but one has a Mix, and so has the result.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unweakened

open Image hiding hit
open Compound (Frame Reduce)
open Compound.Examples
open Atomic (StrongAt)

variable {Γ : Perm.ASeq} {X : Annals Γ} {zs : List Perm.Addr} {l : Compound.Rows}

lemma check_iff (h : Check X zs l) : Unweakened X ↔ ∀ c ∈ l, Hughes.Filled c :=
  view_unweakened h.view h.target.inc h.enum h.sound

/-- Example A. The first input is unweakened and Mix-free. The second is Mix-free, but uses a
default at the cut formula. The result misses a root. So one unweakened input is not enough. -/
theorem one_side : ∃ (X : Annals leftA) (Y : Annals rightA) (Z : Annals resultA)
    (f : Frame leftA rightA resultA Compound.Examples.port Compound.Examples.port (.conj P Q)), Reduce f X Y Z ∧
      StrongAt X 0 ∧ StrongAt Y 0 ∧ Unweakened X ∧ ¬ Unweakened Y ∧ ¬ Unweakened Z ∧
      ¬ Covers Z := by
  obtain ⟨X,Y,Z,t,a,b,_,c⟩ := coverage_example
  obtain ⟨f,r⟩ := t.step
  refine ⟨X,Y,Z,f,r,a,b,(check_iff t.first).mpr ?_,fun h => ?_,fun h => c h.covers,c⟩
  · intro c m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · intro w m
      obtain rfl := Multiset.mem_singleton.mp m
      exact ⟨trivial,trivial⟩
    · trivial
    · trivial
  · exact (check_iff t.second).mp h _ (List.mem_cons_self ..)

/-- Example B. Both inputs are unweakened, the first has one Mix and the second none. The
result is unweakened and has one Mix. -/
theorem mix_stays : ∃ (X : Annals leftB) (Y : Annals rightB) (Z : Annals resultB)
    (f : Frame leftB rightB resultB Compound.Examples.port Compound.Examples.port (.conj P P.dual)),
      Reduce f X Y Z ∧ Unweakened X ∧ Unweakened Y ∧ StrongAt X 1 ∧ StrongAt Y 0 ∧
      Unweakened Z ∧ StrongAt Z 1 ∧ ¬ StrongAt Z 0 := by
  obtain ⟨X,Y,Z,t,_,_,_,_,_,_,c,_⟩ := mixfree_obstruction
  obtain ⟨f,r⟩ := t.step
  have ux : Unweakened X := (check_iff t.first).mpr (by
    intro c m
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · intro w m
      obtain rfl := Multiset.mem_singleton.mp m
      exact ⟨trivial,trivial⟩
    all_goals trivial)
  have uy : Unweakened Y := (check_iff t.second).mpr (by
    intro c m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨trivial,trivial⟩)
  refine ⟨X,Y,Z,f,r,ux,uy,?_,?_,?_,(c 1).mpr rfl,fun h => by have := (c 0).mp h; omega⟩
  · refine (t.first.mixes ((t.first.view.covered t.first.enum).mp ux.covers) 1).mpr ?_
    have w : Compound.weight (focusB :: contextB) = 1 := rfl
    rw [w]
    simp [Compound.ends,Compound.live,Compound.Cell.val,bag,pp,pn,pos,neg]
  · refine (t.second.mixes ((t.second.view.covered t.second.enum).mp uy.covers) 0).mpr ?_
    have w : Compound.weight [internal] = 0 := rfl
    rw [w]
    simp [Compound.ends,Compound.live,Compound.Cell.val,bag,internal,Compound.par]
  · exact reduce f t.first.target.inc t.second.target.inc t.result.target.inc
      t.first.images.graph t.second.images.graph ux uy r

end PWS.LKStar.Unweakened
