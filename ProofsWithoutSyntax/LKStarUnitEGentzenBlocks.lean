import ProofsWithoutSyntax.LKStarUnitEGentzenTerm
import ProofsWithoutSyntax.LKStarUnitETreeStep

/-! Reversing a merge in a list with exactly one representative of
each component produces exactly one representative of each old block. -/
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

namespace Schedule

open PWS.LKStar.Units.Structural.CutTree (State Diagram Node Move)
open PWS.LKStar.CutTree (Touch Linked Walk merge_iff merged_iff linked_initial)
variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D}
  {R : Finset E} {e : E} {v : V} {vs ws : List V} {es fs : List E}
  {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {C : Compound.Calculation}

def tally (P : V → Prop) (vs : List V) : ℕ := (vs.map (fun v => if P v then 1 else 0)).sum

omit [Fintype V] in
@[simp] lemma tally_app (P : V → Prop) (vs ws : List V) :
    tally P (vs ++ ws) = tally P vs + tally P ws := by simp [tally]

omit [Fintype V] in
@[simp] lemma tally_cons (P : V → Prop) (v : V) (vs : List V) :
    tally P (v::vs) = (if P v then 1 else 0) + tally P vs := rfl

def CoversBlocks (s : State D) (vs : List V) :=
  ∀ v, tally (Linked D.d s.todo v) vs = 1

def splitAt (s : State D) (e : E) (v : V) :=
  if Touch D.d s.todo e v then [D.d e false,D.d e true] else [v]

lemma touches (h : Move C s e t) (a : CoversBlocks t vs) :
    tally (Touch D.d s.todo e) vs = 1 := by
  have k : Touch D.d s.todo e = Linked D.d t.todo (D.d e false) := by
    rw [h.erase]
    exact funext fun _ => propext merged_iff.symm
  rw [k]
  exact a _

lemma split_one (h : Move C s e t) (u v : V) :
    tally (Linked D.d s.todo u) (splitAt s e v) =
      if Linked D.d t.todo u v then 1 else 0 := by
  rw [h.erase,merge_iff,splitAt]
  by_cases a : Touch D.d s.todo e v
  · rw [ite_eq_left a]
    have k : (Linked D.d s.todo u v ∨ Touch D.d s.todo e u ∧ Touch D.d s.todo e v) ↔
        Touch D.d s.todo e u :=
      ⟨fun g => g.elim (fun x => a.along x.symm) And.left,fun g => .inr ⟨g,a⟩⟩
    rw [k]
    have p : Touch D.d s.todo e u ↔
        Linked D.d s.todo u (D.d e false) ∨ Linked D.d s.todo u (D.d e true) :=
      ⟨fun g => Or.imp Walk.symm Walk.symm g,
        fun g => Or.imp Walk.symm Walk.symm g⟩
    rw [p]
    have d := D.tree.separate h.pending
    by_cases b : Linked D.d s.todo u (D.d e false)
    · have c : ¬ Linked D.d s.todo u (D.d e true) := fun w => d (b.symm.trans w)
      simp [tally,b,c]
    simp [tally,b]
  · simp [a,tally]

lemma split_blocks (h : Move C s e t) (a : CoversBlocks t vs) :
    CoversBlocks s (vs.flatMap (splitAt s e)) := by
  intro v
  rw [← a v]
  clear a
  induction vs with
  | nil => rfl
  | cons w vs ih => rw [List.flatMap_cons,tally_app,split_one h,ih,tally_cons]

lemma cover_initial [Fintype E] {I : D.Input} (a : CoversBlocks (CutTree.start I) vs) :
    vs.Perm Finset.univ.toList := by
  apply List.perm_iff_count.mpr
  intro v
  have h := a v
  have e : tally (Linked D.d Finset.univ v) vs = vs.count v := by
    clear h a
    induction vs with
    | nil => rfl
    | cons w vs ih =>
      rw [tally_cons,ih,List.count_cons]
      by_cases k : v = w
      · subst w; simp [add_comm]
      simp [k,Ne.symm k]
  change tally (Linked D.d Finset.univ v) vs = 1 at h
  rw [← e,h]
  exact (List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)).symm

lemma cover_final (k : t.todo = ∅) (v : V) : CoversBlocks t [v] := by
  intro u
  simp [tally,k,D.tree.linked_final]

end Schedule

end PWS.LKStar.Units.Structural.Gentzen
