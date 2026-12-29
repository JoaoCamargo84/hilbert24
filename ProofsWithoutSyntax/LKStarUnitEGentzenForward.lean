import ProofsWithoutSyntax.LKStarUnitEGentzenSchedule

/-! Reading a completed LK phase from the syntax alone. The permanent
port in the sequent identifies its component, even with an empty fibre.
A sibling cannot use either affected component a second time. -/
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
open PWS.LKStar.CutTree (Touch Linked Walk linked_initial)
open Elementary (rule forestRule)
variable {V E : Type} [Fintype V] {D : Diagram V E} {s t u : State D}
  {R : Finset E} {e : E} {v : V} {vs ws : List V} {es fs : List E}
  {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {w : Bool}

variable {P Q : V → Book} {x y : Term E Γ} {p : Paper Γ} {q : Paper Δ} {r : Paper Ω}

lemma same_residual {Ξ : ASeq} (a : Frame Γ Δ Ω i j A) (b : Frame Γ Δ Ξ i j A) :
    Ω = Ξ := by
  funext z
  by_cases h : z ≠ i ∧ Γ z ≠ none
  · exact (a.left h.1 h.2).trans (b.left h.1 h.2).symm
  by_cases k : z ≠ j ∧ Δ z ≠ none
  · exact (a.right k.1 k.2).trans (b.right k.1 k.2).symm
  have u : Ω z = none := Classical.byContradiction fun t => k ((a.cover t).resolve_left h)
  have w : Ξ z = none := Classical.byContradiction fun t => k ((b.cover t).resolve_left h)
  exact u.trans w.symm

lemma Board.owns (b : Board s P) (h : P v = package p) :
    Γ = D.scope s.todo v := by
  have k := b.models v
  rw [h] at k
  obtain ⟨_,_,_,d,_⟩ := update_models k
  have g := s.owns v
  rw [d] at g
  exact g

lemma Board.locate (b : Board s P) (h : P v = package p) {side : Bool}
    (g : Γ (D.port e side) = some A) : Linked D.d s.todo v (D.d e side) := by
  rw [b.owns h] at g
  exact (CutTree.Diagram.scope_at.mp g).1

/-- Install exactly the proof returned by the given LK phase. -/
theorem follow_here (b : Board s P) (m : e ∈ s.todo)
    {f : Frame Γ Δ Ω (D.port e false) (D.port e true) (D.A e)}
    (a : P (D.d e false) = package p) (c : P (D.d e true) = package q)
    (k : Outcome w f p q r) :
    ∃ t Q, Move (rule w) s e t ∧ Update w s P e Q ∧ Board t Q ∧
      Q (D.d e false) = package r := by
  have u := D.frame m
  rw [← b.owns a,← b.owns c] at u
  have d := same_residual f u
  have o := s.merged_target m
  rw [← d] at o
  let n : Node := ⟨Ω,r.cp,o,r.joins⟩
  let t := s.install e n d
  let Q := fun v => if Touch D.d s.todo e v then package r else P v
  have j : Update w s P e Q := ⟨_,_,_,p,q,r,f,a,c,k,fun _ => rfl⟩
  have g : Board t Q := by
    constructor
    · intro v
      change Models (if Touch D.d s.todo e v then n else s.node v) (Q v)
      unfold Q
      split
      · exact ⟨_,rfl,iso_refl _⟩
      · exact b.models v
    intro v v' h
    change Linked D.d (s.todo.erase e) v v' at h
    unfold Q
    rcases PWS.LKStar.CutTree.merge_iff.mp h with i|⟨l,u⟩
    · have z : Touch D.d s.todo e v ↔ Touch D.d s.todo e v' :=
        ⟨fun g => g.along i,fun g => g.along i.symm⟩
      simp only [z,b.same i]
    · simp [l,u]
  exact ⟨t,Q,project_step b g j m rfl (fun _ h => ite_eq_right h),j,g,
    ite_eq_left (Touch.left _ _ _)⟩

def weightAt (s : State D) (vs : List V) (v : V) := tally (Linked D.d s.todo v) vs
def Thin (s : State D) (vs : List V) := ∀ v, weightAt s vs v ≤ 1
def ContainsBoth (s : State D) (e : E) (vs : List V) :=
  ∀ v, Touch D.d s.todo e v → 0 < weightAt s vs v

lemma weightAt_app (s : State D) (vs ws : List V) (v : V) :
    weightAt s (vs ++ ws) v = weightAt s vs v + weightAt s ws v := tally_app ..

lemma weightAt_mem (s : State D) (h : v ∈ vs) : 0 < weightAt s vs v := by
  induction vs with
  | nil => cases h
  | cons u vs ih =>
    rcases List.mem_cons.mp h with rfl|k
    · unfold weightAt
      rw [tally_cons,ite_eq_left (show Linked D.d s.todo v v from .refl _)]
      omega
    have j := ih k
    unfold weightAt at *
    rw [tally_cons]
    omega

lemma Thin.left (h : Thin s (vs ++ ws)) : Thin s vs := by
  intro z
  have a := h z
  rw [weightAt_app] at a
  omega

lemma Thin.right (h : Thin s (vs ++ ws)) : Thin s ws := by
  intro z
  have a := h z
  rw [weightAt_app] at a
  omega

lemma Thin.swap (h : Thin s (vs ++ ws)) : Thin s (ws ++ vs) := by
  intro z
  rw [weightAt_app,Nat.add_comm,← weightAt_app]
  exact h z

lemma Thin.apart (h : Thin s (vs ++ ws)) (k : ContainsBoth s e vs) :
    ∀ v ∈ ws, ¬ Touch D.d s.todo e v := by
  intro v m w
  have a := h v
  rw [weightAt_app] at a
  have i := k v w
  have j := weightAt_mem s m
  omega

lemma Placed.away (h : Placed D P x vs) (k : Update w s P e Q)
    (a : ∀ v ∈ vs, ¬ Touch D.d s.todo e v) : Placed D Q x vs := by
  induction h with
  | leaf v g =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,w⟩ := k
    exact .leaf v (by rw [w,ite_eq_right (a v (by simp)),g])
  | join d f o _ _ i j =>
    exact .join d f o (i fun v m => a v (List.mem_append_left _ m))
      (j fun v m => a v (List.mem_append_right _ m))

lemma weightAt_off {C : Compound.Calculation} (h : Move C s e t)
    (a : ∀ v ∈ vs, ¬ Touch D.d s.todo e v) : weightAt t vs = weightAt s vs := by
  funext u
  unfold weightAt
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [tally_cons,tally_cons,ih (fun w m => a w (by simp [m])),h.erase,PWS.LKStar.CutTree.merge_iff]
    simp [a v (by simp)]

lemma weightAt_pair {C : Compound.Calculation} {w : V} (h : Move C s e t)
    (a : Linked D.d s.todo v (D.d e false)) (b : Linked D.d s.todo w (D.d e true)) :
    weightAt t [D.d e false] = weightAt s [v,w] ∧ ContainsBoth s e [v,w] := by
  have g (z : V) : weightAt s [v,w] z =
      if Linked D.d t.todo z (D.d e false) then 1 else 0 := by
    rw [← split_one h,splitAt,ite_eq_left (Touch.left _ _ _)]
    have l : Linked D.d s.todo z v ↔ Linked D.d s.todo z (D.d e false) :=
      ⟨fun i => i.trans a,fun i => i.trans a.symm⟩
    have r : Linked D.d s.todo z w ↔ Linked D.d s.todo z (D.d e true) :=
      ⟨fun i => i.trans b,fun i => i.trans b.symm⟩
    simp only [weightAt,tally_cons,l,r]
  constructor
  · funext z
    rw [g]
    simp [weightAt,tally]
  intro z p
  have m : Linked D.d t.todo z (D.d e false) := by
    rw [h.erase]
    exact p.merged.symm
  rw [g,ite_eq_left m]
  exact Nat.zero_lt_succ _

end Schedule

end PWS.LKStar.Units.Structural.Gentzen
