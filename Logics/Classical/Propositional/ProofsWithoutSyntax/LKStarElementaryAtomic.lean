import ProofsWithoutSyntax.LKStarElementaryInterface
import ProofsWithoutSyntax.LKStarCutExample
import ProofsWithoutSyntax.LKStarTreeFibre

noncomputable section
open scoped Classical

namespace PWS.LKStar.Elementary

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound Cell
open CutTree (Node State Diagram Same Touch)

open Atomic (Port Allowed compose)

/-! # Literal phases allocate one copy at a time -/
variable {b : Batch} {L R : Port} {Ω : ASeq} {Y : Annals Ω}

theorem Batch.draws_iff {Z : Annals b.Ω} :
    b.Draws Z ↔ (compose b.frame b.allowed).toData.Iso Z.toData := Iff.rfl

lemma Batch.new_bank (r : Finset b.L.Hit) (i : b.L.Hit) (_a : i ∈ r)
    (w : Atomic.Ends b.L b.R) :
    b.installed (r.erase i) w ↔ b.installed r w ∨ ∃ v, w = Atomic.cp i v := by
  rcases w with ⟨u|⟨j,k⟩,s⟩
  · simp [installed]
  · simp only [installed,Finset.mem_erase,not_and,ne_eq]
    constructor
    · intro h
      by_cases g : j = i
      · subst j
        exact .inr ⟨(k,s),rfl⟩
      · exact .inl (h g)
    · rintro (h|⟨⟨k,s⟩,g⟩)
      · exact fun _ => h
      · cases g
        exact fun n => (n rfl).elim

theorem Batch.fresh (r : Finset b.L.Hit) (i : b.L.Hit) (a : i ∈ r) (v : b.R.T) :
    ¬ b.installed r (Atomic.cp i v) := fun h => h a

theorem Batch.complete (b : Batch) (v : Atomic.Ends b.L b.R) : b.installed ∅ v := by
  rcases v with ⟨u|⟨j,k⟩,s⟩ <;> simp [installed]

theorem Batch.fill (b : Batch) (r : Finset b.L.Hit) :
    Relation.ReflTransGen Inside (.copies b r) (.copies b ∅) := by
  induction r using Finset.induction_on with
  | empty => exact .refl
  | @insert i r m ih =>
    apply Relation.ReflTransGen.head (Inside.copy (Finset.mem_insert_self i r))
    rwa [Finset.erase_insert m]

def Splice (h : Atomic.Frame L R Ω) (ok : Allowed L R) (Z : Annals Ω) :=
  let q : Batch := ⟨L,R,Ω,h,ok⟩
  ∃ r, Relation.ReflTransGen Inside (.copies q Finset.univ) (.copies q r) ∧ r = ∅ ∧ q.Draws Z

theorem splice_iff (h : Atomic.Frame L R Ω) (ok : Allowed L R) :
    Splice h ok Y ↔ (compose h ok).toData.Iso Y.toData := by
  let q : Batch := ⟨L,R,Ω,h,ok⟩
  exact ⟨fun ⟨_,_,_,p⟩ => p,fun k => ⟨∅,q.fill _,rfl,k⟩⟩

theorem duplicate (h : Atomic.Frame L R Ω) (ok : Allowed L R) (p : Splice h ok Y) :
    Nat.card Y.W + 2 * L.mult = Nat.card L.X.W + L.mult * Nat.card R.X.W := by
  rw [← CutTree.iso_size ((splice_iff h ok).mp p)]
  exact Atomic.compose_card h ok

theorem erase (h : Atomic.Frame L R Ω) (ok : Allowed L R) (n : ¬ Nonempty L.Hit) :
    ∃ Z, Splice h ok Z ∧ Atomic.Retained L Z id :=
  ⟨_,(splice_iff h ok).mpr (iso_refl _),Atomic.erasure h ok n⟩

theorem identity_left {y : Addr} (h : Atomic.Frame L R Ω) (ok : Allowed L R)
    (d : Atomic.Identity L y) :
    ∃ Z, Splice h ok Z ∧ Atomic.Retained R Z (Atomic.move R.x y) :=
  ⟨_,(splice_iff h ok).mpr (iso_refl _),Atomic.left_identity h d ok⟩

theorem identity_right {y : Addr} (h : Atomic.Frame L R Ω) (ok : Allowed L R)
    (d : Atomic.Identity R y) :
    ∃ Z, Splice h ok Z ∧ Atomic.Retained L Z (Atomic.move L.x y) :=
  ⟨_,(splice_iff h ok).mpr (iso_refl _),Atomic.right_identity h d ok⟩

open Atomic.Grid in
theorem grid :
    (∀ s, Splice (frame s) (ok s) (out s)) ∧
    ¬ (out false).toData.Iso (out true).toData ∧ ¬ IsNice wrong (wireColour (Bool × Bool)) :=
  ⟨fun _ => (splice_iff _ _).mpr (iso_refl _),orientations_distinct,symmetric_not_nice⟩

end PWS.LKStar.Elementary
