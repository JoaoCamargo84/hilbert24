import ProofsWithoutSyntax.LKStarUnitEElementaryBoundary
import ProofsWithoutSyntax.LKStarUnitECutCounts
import ProofsWithoutSyntax.LKStarUnitECutIdentity

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.CutTree (Node State Diagram Same)
open PWS.LKStar.CutTree (Touch)
open PWS.LKStar.Units.Image (Site Annals Drop Drops Plain JoinOK UnitOK Collapse)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Atomic (Port Allowed compose)

/-! # Literal phases allocate one copy at a time -/

variable {b : Batch} {L R : Port} {Ω : ASeq} {Y : Annals Ω}

theorem Batch.draws_iff {Z : Annals b.Ω} :
    b.Draws Z ↔ (compose b.frame b.allowed).toData.Iso Z.toData := Iff.rfl

/-- One copy step installs the vertices of one bank and nothing else. A
singleton of the copied side contributes a single vertex. -/
lemma Batch.new_bank (r : Finset b.L.Hit) (i : b.L.Hit) (w : Atomic.Verts b.L b.R) :
    b.installed (r.erase i) w ↔ b.installed r w ∨ ∃ v, w.val = Atomic.cp i v := by
  rcases w with ⟨⟨u|⟨j,k⟩,s⟩,l⟩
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

theorem Batch.fresh (r : Finset b.L.Hit) (i : b.L.Hit) (a : i ∈ r)
    (w : Atomic.Verts b.L b.R) (v : b.R.T) (e : w.val = Atomic.cp i v) :
    ¬ b.installed r w := by
  obtain ⟨_,l⟩ := w
  subst e
  exact fun h => h a

theorem Batch.complete (b : Batch) (v : Atomic.Verts b.L b.R) : b.installed ∅ v := by
  rcases v with ⟨⟨u|⟨j,k⟩,s⟩,l⟩ <;> simp [installed]

theorem Batch.fill (b : Batch) (r : Finset b.L.Hit) :
    Relation.ReflTransGen Inside (.copies b r) (.copies b ∅) := by
  induction r using Finset.induction_on with
  | empty => exact .refl
  | @insert i r m ih =>
    apply Relation.ReflTransGen.head (Inside.copy (Finset.mem_insert_self i r))
    rwa [Finset.erase_insert m]

/-- A partial literal drawing contains whole colour classes and inherits
all edges, nonedges and site records on those classes. -/
theorem Batch.partial_drawing (b : Batch) (r : Finset b.L.Hit) :
    (∀ u v : Atomic.Verts b.L b.R, u.val.1 = v.val.1 → (b.installed r u ↔ b.installed r v)) ∧
    ∀ Z, b.Draws Z → ∃ i : {v // b.installed r v} ↪ Z.W,
      (∀ u v, b.adj u.val v.val ↔ Z.C.Adj (i u) (i v)) ∧
      (∀ u v, u.val.val.1 = v.val.val.1 ↔ Z.colouring.r (i u) (i v)) ∧
      (∀ u, Z.h (i u) = b.frame.tip u.val) := by
  constructor
  · intro u v h
    simp only [installed,h]
  rintro Z ⟨e,h,a,b⟩
  exact ⟨⟨fun v => e v.val,fun _ _ k => Subtype.ext (e.injective k)⟩,
    fun _ _ => h _ _,fun _ _ => a _ _,fun _ => b _⟩

def Splice (h : Atomic.Frame L R Ω) (ok : Allowed L R) (Z : Annals Ω) :=
  let q : Batch := ⟨L,R,Ω,h,ok⟩
  ∃ r, Relation.ReflTransGen Inside (.copies q Finset.univ) (.copies q r) ∧ r = ∅ ∧ q.Draws Z

theorem splice_iff (h : Atomic.Frame L R Ω) (ok : Allowed L R) :
    Splice h ok Y ↔ (compose h ok).toData.Iso Y.toData := by
  let q : Batch := ⟨L,R,Ω,h,ok⟩
  exact ⟨fun ⟨_,_,_,p⟩ => p,fun k => ⟨∅,q.fill _,rfl,k⟩⟩

/-- The size of the output, singletons included. -/
theorem duplicate (h : Atomic.Frame L R Ω) (ok : Allowed L R) (p : Splice h ok Y) :
    Nat.card Y.W + 2 * L.mult = Nat.card L.X.W + L.mult * Nat.card R.X.W := by
  have e : Nat.card Y.W = Nat.card (compose h ok).W :=
    (Nat.card_congr ((splice_iff h ok).mp p).choose).symm
  rw [e]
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

end PWS.LKStar.Units.Structural.Elementary
