import ProofsWithoutSyntax.LKStarG12PathPair

/-!
# Assigning a ranked order to a proof of elimination
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A B : Formula}
  {T : Table κ} {w v : Word κ} {X : Linking Γ} {Y : Linking Δ}
  {z : Addr} {D E : Formula} {r s t : State} {full : Bool} {K : Finset Addr}

/-- A uniform relation for the two timing conventions. -/
def Moves (full : Bool) (s t : State) : Prop :=
  Collects s t ∨ ((full = true → s.X.Lifts Set.univ) ∧ Reduce s t)

lemma Moves.step (u : Moves full s t) : Step s t :=
  u.elim Or.inr (fun g => .inl g.2)

lemma freely : Moves false = Step := by
  funext x y
  apply propext
  exact ⟨Moves.step,fun k => k.elim (fun z => .inr ⟨by simp,z⟩) Or.inl⟩

lemma wholly : Moves true = Eager := by
  funext x y
  simp [Moves,Eager]

theorem extend_rank (a : Ranked T Ω c A full w s.Γ s.cuts) (b : Reads s.X T w)
    (k : Moves full s t) : ∃ v, Ranked T Ω c A full v t.Γ t.cuts ∧ Reads t.X T v := by
  obtain ⟨Γ,K,X⟩ := s
  obtain ⟨Δ,J,Y⟩ := t
  rcases k with ⟨e,m,i,f,g⟩|⟨d,z,m,u⟩
  · change Δ = Γ at e
    change J = K at m
    subst Δ J
    change Reads X T w at b
    obtain ⟨x,rfl⟩ := b.choose.surjective i
    exact ⟨_,.omitPath a x.property ((b.defect x).mpr f), (b.delete x).iso g⟩
  have cov : full = true → Covered T Γ w := fun h => b.covered.mpr (d h)
  cases u with
  | orAnd D E fr h out cuts iso =>
    cases out
    cases cuts
    exact ⟨_,.branch (o:=false) (D:=D) (E:=E) a m h cov,(b.reduceOr fr h).iso iso⟩
  | andOr D E fr h out cuts iso =>
    cases out
    cases cuts
    exact ⟨_,.branch (o:=true) (D:=D) (E:=E) a m h cov,(b.reduceAnd fr h).iso iso⟩
  | literal x sign q h out cuts iso =>
    cases out
    cases cuts
    exact ⟨_,.leaf q a m h cov,(b.literal h q).iso iso⟩

lemma order_of_path (X : Linking (cutTarget Ω c A)) (h : X.Shows T)
    (k : Relation.ReflTransGen (Moves full) ⟨_,{c},X⟩ t) :
    ∃ v, Ranked T Ω c A full v t.Γ t.cuts ∧ Reads t.X T v := by
  induction k with
  | refl => exact ⟨_,.nil,Reads.nil h⟩
  | tail _ u ih =>
    obtain ⟨w,a,b⟩ := ih
    exact extend_rank a b u

end PWS.LKStar.G12.Fibres
