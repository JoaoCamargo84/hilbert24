import ProofsWithoutSyntax.LKStarG12ProbeEvidence
import ProofsWithoutSyntax.LKStarAgreementContact

/-!
# Finite certificates for the scale comparison
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

open Hughes Hughes.Linking Fibres
open Image (Annals)

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula}
  {f : Frame Γ Δ Ω i j A} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {L : List ℕ} {n m : ℕ} {full : Bool}

open Hughes.Eval

variable {G H : Ctx} {x y : Perm.PT} {rs : List (List ℕ)} {C R : Tab} {S : List Tab}

/-- An empty schedule list asks for exhaustive certification. A
nonempty list is usable for the short, two-witness test only. -/
def selectTests (A : Formula) (x y : Perm.PT) (K : Ctx) (rs : List (List ℕ)) : List Tab :=
  if rs.isEmpty then play A x y K hub else
    let F := scheme A K
    each (fun cs => (Eval.path F (hub F) cs [128]
      (join 128 1 2 (table x) (table y))).getD []) rs

lemma select_mem {K : Ctx} (r : R ∈ selectTests A x y K rs) (ne : R ≠ [])
    (b : ∀ a ∈ rs, a.length < 8) : R ∈ play A x y K hub := by
  unfold selectTests at r
  split at r
  · exact r
  · obtain ⟨a,g,t⟩ := List.mem_map.mp ((each_eq _ _) ▸ r)
    let F := scheme A K
    cases u : Eval.path F (hub F) a [128] (join 128 1 2 (table x) (table y)) with
    | none => rw [u] at t; exact (ne t.symm).elim
    | some B => rw [u] at t; exact (show B = R from t) ▸ path_mem (b a g) u

def rowOK (C : Tab) (n : ℕ) (L : List ℕ) (R : Tab) : Bool :=
  cond (Nat.beq (size R) 0) false
    (cond (someOf (Nat.beq (size R)) L) (cond (Nat.beq (size R) n) (twin R C) true) false)

lemma row_ok (k : rowOK C n L R = true) :
    R ≠ [] ∧ R.length ∈ L ∧ (R.length = n → Same R.table C.table) := by
  unfold rowOK at k
  cases e : Nat.beq (size R) 0 with
  | true => rw [e] at k; cases k
  | false =>
    rw [e,Bool.cond_false,cond_true_iff] at k
    obtain ⟨i,w⟩ := k
    obtain ⟨a,p,j⟩ := (someOf_eq _ _).mp i
    rw [beq_iff,size_eq] at j
    refine ⟨(by rintro rfl; cases e),j.symm ▸ p,fun h => twin_iff.mp ?_⟩
    rw [show Nat.beq (size R) n = true from beq_iff.mpr ((size_eq _).trans h)] at w
    exact w

def checkSizes (C : Tab) (S : List Tab) (n : ℕ) (L : List ℕ) : Bool :=
  cond (Nat.beq (size C) n)
    (cond (every (rowOK C n L) S)
      (every (fun m => someOf (fun r => Nat.beq (Eval.size r) m) S) L) false) false

lemma check_spec (k : checkSizes C S n L = true) :
    C.length = n ∧ (∀ R ∈ S, R ≠ [] ∧ R.length ∈ L ∧
      (R.length = n → Same R.table C.table)) ∧
    (∀ m ∈ L, ∃ R ∈ S, R.length = m) := by
  simp only [checkSizes,cond_true_iff,beq_iff,size_eq,every_eq,someOf_eq] at k
  exact ⟨k.1,fun R m => row_ok (k.2.1 R m),k.2.2⟩

/-- This verifies a size certificate only. It compares incidence in
every tied case, so the scale decision need not assume rigidity. -/
def certify (A : Formula) (x y : Perm.PT) (G H : Ctx)
    (rs : List (List ℕ)) (n : ℕ) (L : List ℕ) : Bool :=
  let K := remain 1 2 G H
  Option.rec false (fun C => checkSizes C (selectTests A x y K rs) n L)
    (Eval.target A G H K (table x) (table y) (join 128 1 2 (table x) (table y)))

def trialCheck (k : Trial) (rs : List (List ℕ)) (n : ℕ) (L : List ℕ) : Bool :=
  Option.rec false (fun s => certify k.A k.x k.y s.1 s.2 rs n L) (setting k)

end PWS.LKStar.G12.Probes
