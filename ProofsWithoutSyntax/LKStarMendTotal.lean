import ProofsWithoutSyntax.LKStarMendInvert
import ProofsWithoutSyntax.LKStarHughesEvery

/-!
# A total cut relation on all Annals proofs

At a compound formula `Compound.Reduce` has a result iff both inputs pass the test of G6. The
relation `Cut` first repairs roots that fail this test. One repair step rebuilds one failing
root by projections and conjunctions over a contracted context (`invert`). It applies to no
proof that passes, so `Cut` and `Reduce` agree there.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking
open Image (Annals JoinOK iso_refl iso_symm iso_trans rootsOf)
open Compound (Frame Target Reduce)
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A : Formula} {i j z w : Addr} {X X' X₀ : Annals Γ} {Y Y' : Annals Δ}
  {Z Z' : Annals Ω}

/-! ## The domain of the reduction of G8b -/

/-- The two input conditions are forced at every compound formula. -/
theorem reduce_domain (h : ∀ a s, A ≠ lit a s) (f : Frame Γ Δ Ω i j A) (a : Target Γ)
    (b : Target Δ) (r : Reduce f X Y Z) : JoinOK X ∧ JoinOK Y := by
  have key (r : Compound.Large Compound.graphs i j X Y Z) : JoinOK X ∧ JoinOK Y := by
    obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,-,-⟩ := r
    exact ⟨u.join a.inc e s,v.join b.inc d t⟩
  cases A with
  | lit a s => exact (h a s rfl).elim
  | conj | disj => exact key r

theorem reduce_defined (h : ∀ a s, A ≠ lit a s) (f : Frame Γ Δ Ω i j A) (a : Target Γ)
    (b : Target Δ) (c : Perm.Incomp Ω) : (∃ Z, Reduce f X Y Z) ↔ JoinOK X ∧ JoinOK Y :=
  ⟨fun ⟨_,r⟩ => reduce_domain h f a b r,fun ⟨x,y⟩ => Compound.reduce_total f a b c x y⟩

/-! ## One repair step -/

/-- X' is X with the failing root z rebuilt. -/
def Repair (X : Annals Γ) (z : Addr) (X' : Annals Γ) : Prop :=
  ∃ (A : Formula) (m : Γ z = some A) (r : Room Γ z), ¬ Passes X z ∧
    (ofAnnals X').Iso (invert A z m r (ofAnnals X)).core

theorem repair_exists (a : Perm.Incomp Γ) (n : ¬ Passes X z) : ∃ X', Repair X z X' := by
  cases m : Γ z with
  | none => exact (n (passes_free X m)).elim
  | some A =>
    have r := room_of_incomp (c:=z) a (by rw [m]; simp)
    have l := invert_lax m r (ofAnnals_lax X)
    exact ⟨_,A,m,r,n,ofAnnals_result _ l⟩

/-- The repaired root passes, and no root that passed is lost. -/
theorem Repair.passes (h : Repair X z X') : Passes X' z ∧ ∀ w, Passes X w → Passes X' w := by
  obtain ⟨A,m,r,_,i⟩ := h
  have t := invert_tight (X:=ofAnnals X) m r
  refine ⟨(passes_iff X' m).mpr (t.1.core.iso i.symm),fun w k => ?_⟩
  by_cases e : w = z
  · subst e
    exact (passes_iff X' m).mpr (t.1.core.iso i.symm)
  cases n : Γ w with
  | none => exact passes_free X' n
  | some B =>
    exact (passes_iff X' n).mpr ((t.2 w e ((passes_iff X n).mp k)).core.iso i.symm)

theorem passes_iso (i : X.toData.Iso X'.toData) : Passes X z ↔ Passes X' z := by
  cases m : Γ z with
  | none => exact iff_of_true (passes_free X m) (passes_free X' m)
  | some A =>
    have k := ofAnnals_iso.mpr i
    rw [passes_iff X m,passes_iff X' m]
    exact ⟨fun t => t.iso k,fun t => t.iso k.symm⟩

theorem Repair.map {W W' : Annals Γ} (h : Repair X z W) (a : X.toData.Iso X'.toData)
    (b : W.toData.Iso W'.toData) : Repair X' z W' := by
  obtain ⟨A,m,r,n,i⟩ := h
  exact ⟨A,m,r,fun k => n ((passes_iso a).mpr k),
    ((ofAnnals_iso.mpr b).symm.trans i).trans (invert_iso m r (ofAnnals_iso.mpr a)).core⟩

/-! ## Sequences of repairs -/

/-- Repairs in any order, up to isomorphism. -/
inductive Repairs : Annals Γ → Annals Γ → Prop
  | done {X X' : Annals Γ} : X.toData.Iso X'.toData → Repairs X X'
  | step {X X' X'' : Annals Γ} {z : Addr} : Repair X z X' → Repairs X' X'' → Repairs X X''

theorem Repairs.map {W W' : Annals Γ} (h : Repairs X W) (a : X.toData.Iso X'.toData)
    (b : W.toData.Iso W'.toData) : Repairs X' W' := by
  induction h generalizing X' with
  | done i => exact .done (iso_trans (iso_symm a) (iso_trans i b))
  | step s _ ih => exact .step (s.map a (iso_refl _)) (ih (iso_refl _) b)

/-- No repair applies to a proof that passes. -/
theorem Repairs.still (h : Repairs X X') (j : JoinOK X) : X.toData.Iso X'.toData := by
  cases h with
  | done i => exact i
  | step s _ =>
    obtain ⟨A,m,r,n,_⟩ := s
    exact (n (j _)).elim

/-- The roots that fail. -/
def failing (X : Annals Γ) : Set Addr := {z | ¬ Passes X z}

lemma failing_finite (a : (rootsOf Γ).Finite) (X : Annals Γ) : (failing X).Finite :=
  a.subset fun _ h k => h (passes_free X k)

theorem Repair.fewer (a : (rootsOf Γ).Finite) (h : Repair X z X') :
    (failing X').ncard < (failing X).ncard := by
  obtain ⟨p,q⟩ := h.passes
  obtain ⟨_,_,_,n,_⟩ := h
  refine Set.ncard_lt_ncard ⟨fun w k t => k (q w t),fun s => s n p⟩ (failing_finite a X)

/-- Repairs end, whatever root is chosen. -/
theorem repair_terminates (a : (rootsOf Γ).Finite) :
    WellFounded fun X' X : Annals Γ => ∃ z, Repair X z X' := by
  apply Subrelation.wf (h₂ := (measure fun X : Annals Γ => (failing X).ncard).wf)
  rintro X' X ⟨z,h⟩
  exact h.fewer a

/-- They end exactly at the proofs that pass the test of G6. -/
theorem repair_normal (a : Perm.Incomp Γ) : (∀ z X', ¬ Repair X z X') ↔ JoinOK X := by
  constructor
  · intro h
    by_contra n
    rw [joinOK_iff] at n
    push Not at n
    obtain ⟨z,k⟩ := n
    obtain ⟨X',r⟩ := repair_exists a k
    exact h z X' r
  · rintro h z X' ⟨_,_,_,n,_⟩
    exact n (h z)

theorem repairs_exist (a : Target Γ) (X : Annals Γ) : ∃ X', Repairs X X' ∧ JoinOK X' := by
  induction X using (repair_terminates a.fin).induction with
  | h X ih =>
    by_cases j : JoinOK X
    · exact ⟨X,.done (iso_refl _),j⟩
    · have := mt (repair_normal a.inc).mp j
      push Not at this
      obtain ⟨z,X',r⟩ := this
      obtain ⟨X'',s,k⟩ := ih X' ⟨z,r⟩
      exact ⟨X'',.step r s,k⟩

/-! ## The relation -/

/-- Repair both inputs, then reduce. A literal needs no repair. -/
def Cut : {A : Formula} → Frame Γ Δ Ω i j A → Annals Γ → Annals Δ → Annals Ω → Prop
  | .lit .., f, X, Y, Z => Reduce f X Y Z
  | .conj .., f, X, Y, Z | .disj .., f, X, Y, Z =>
    ∃ X₀ Y₀, Repairs X X₀ ∧ Repairs Y Y₀ ∧ Reduce f X₀ Y₀ Z

theorem cut_literal {a : ℕ} {s : Bool} (f : Frame Γ Δ Ω i j (lit a s)) :
    Cut f X Y Z ↔ Compound.G8a (f.atom X Y) Z := Iff.rfl

theorem cut_compound (h : ∀ a s, A ≠ lit a s) (f : Frame Γ Δ Ω i j A) :
    Cut f X Y Z ↔ ∃ X₀ Y₀, Repairs X X₀ ∧ Repairs Y Y₀ ∧ Reduce f X₀ Y₀ Z := by
  cases A with
  | lit a s => exact (h a s rfl).elim
  | conj | disj => exact Iff.rfl

/-- Property 1. -/
theorem cut_agrees (f : Frame Γ Δ Ω i j A) (x : JoinOK X) (y : JoinOK Y) :
    Cut f X Y Z ↔ Reduce f X Y Z := by
  by_cases h : ∀ a s, A ≠ lit a s
  · rw [cut_compound h]
    constructor
    · rintro ⟨X₀,Y₀,p,q,r⟩
      exact r.map (iso_symm (p.still x)) (iso_symm (q.still y)) (iso_refl _)
    · exact fun r => ⟨X,Y,.done (iso_refl _),.done (iso_refl _),r⟩
  · push Not at h
    obtain ⟨a,s,rfl⟩ := h
    exact Iff.rfl

/-- Property 3. Every result is an Annals proof over Ω by its type, which is property 2. -/
theorem cut_total (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    (X : Annals Γ) (Y : Annals Δ) : ∃ Z, Cut f X Y Z := by
  by_cases h : ∀ a s, A ≠ lit a s
  · obtain ⟨X₀,p,x⟩ := repairs_exist a X
    obtain ⟨Y₀,q,y⟩ := repairs_exist b Y
    obtain ⟨Z,r⟩ := Compound.reduce_total f a b c x y
    exact ⟨Z,(cut_compound h f).mpr ⟨X₀,Y₀,p,q,r⟩⟩
  · push Not at h
    obtain ⟨a,s,rfl⟩ := h
    exact Compound.literal_total f X Y

theorem Cut.map {f : Frame Γ Δ Ω i j A} (h : Cut f X Y Z) (a : X.toData.Iso X'.toData)
    (b : Y.toData.Iso Y'.toData) (c : Z.toData.Iso Z'.toData) : Cut f X' Y' Z' := by
  by_cases l : ∀ a s, A ≠ lit a s
  · rw [cut_compound l] at h ⊢
    obtain ⟨X₀,Y₀,p,q,r⟩ := h
    exact ⟨X₀,Y₀,p.map a (iso_refl _),q.map b (iso_refl _),r.map (iso_refl _) (iso_refl _) c⟩
  · push Not at l
    obtain ⟨x,s,rfl⟩ := l
    exact Compound.Reduce.map (f:=f) h a b c

/-- Property 4. -/
theorem cut_congr {f : Frame Γ Δ Ω i j A} (a : X.toData.Iso X'.toData)
    (b : Y.toData.Iso Y'.toData) (c : Z.toData.Iso Z'.toData) : Cut f X Y Z ↔ Cut f X' Y' Z' :=
  ⟨fun h => h.map a b c,fun h => h.map (iso_symm a) (iso_symm b) (iso_symm c)⟩

/-- At a compound formula the results pass the test, for all inputs. -/
theorem cut_joinOK (h : ∀ a s, A ≠ lit a s) (f : Frame Γ Δ Ω i j A) (a : Target Γ)
    (b : Target Δ) (c : Perm.Incomp Ω) (r : Cut f X Y Z) : JoinOK Z := by
  obtain ⟨X₀,Y₀,_,_,r⟩ := (cut_compound h f).mp r
  obtain ⟨x,y⟩ := reduce_domain h f a b r
  exact r.sound c x y

/-- One relation with the four properties. -/
theorem total_relation : ∃ R : ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula},
    Frame Γ Δ Ω i j A → Annals Γ → Annals Δ → Annals Ω → Prop,
    (∀ {Γ Δ Ω i j A} (f : Frame Γ Δ Ω i j A) X Y Z, JoinOK X → JoinOK Y →
      (R f X Y Z ↔ Reduce f X Y Z)) ∧
    (∀ {Γ Δ Ω i j a s} (f : Frame Γ Δ Ω i j (lit a s)) X Y Z,
      R f X Y Z ↔ Compound.G8a (f.atom X Y) Z) ∧
    (∀ {Γ Δ Ω i j A} (f : Frame Γ Δ Ω i j A), Target Γ → Target Δ → Perm.Incomp Ω →
      ∀ X Y, ∃ Z, R f X Y Z) ∧
    (∀ {Γ Δ Ω i j A} (f : Frame Γ Δ Ω i j A) X X' Y Y' Z Z', X.toData.Iso X'.toData →
      Y.toData.Iso Y'.toData → Z.toData.Iso Z'.toData → (R f X Y Z ↔ R f X' Y' Z')) :=
  ⟨@Cut,fun f _ _ _ => cut_agrees f,fun f _ _ _ => cut_literal f,cut_total,
    fun _ _ _ _ _ _ _ => cut_congr⟩

end PWS.LKStar.Mend
