import ProofsWithoutSyntax.LKStarShortestShallow
import ProofsWithoutSyntax.LKStarShortestUpper
import ProofsWithoutSyntax.LKStarShortestExamples

/-!
# When eliminating each Mix costs exactly three steps
-/
namespace PWS.LKStar.Shortest.Shallow
open Perm Weak Weak.Full Image PWS.LKStar.Formula

variable {p : FPT} {Γ : ASeq} {X : Annals Γ} {m n : ℕ}

lemma charge (w : p.WF) (o : p.Ordinary) (s : Layer p.concl) :
    3 * Nat.card p.Wire ≤ excess p + 2 * width (tops p.concl) + 3 + 3 * fMixes p := by
  induction p with
  | star | mark => cases o
  | ident x y A =>
    have l := s x A (by simp [FPT.concl,axOp])
    have r := s y A.dual (by simp [FPT.concl,axOp,w.2.symm])
    cases A
    · exact False.elim w.1
    · exact False.elim r
    · exact False.elim l
  | ax => simp [FPT.Wire,excess,fMixes]
  | wk x A t i =>
    obtain ⟨a,b⟩ := wk_step (x:=x) (A:=A) s w.2 (account w.1 o).1
    have k := i w.1 o a
    simp only [FPT.Wire,excess,fMixes,FPT.concl]
    omega
  | un r x t i =>
    obtain ⟨a,_,b⟩ := unary_step (r:=r) (x:=x) s w.2.1 w.2.2 (account w.1 o).1
    have k := i w.1 o a
    simp only [FPT.Wire,excess,fMixes,FPT.concl]
    omega
  | mix l r i j =>
    obtain ⟨a,b,c⟩ := mix_step s w.2.2 (account w.1 o.1).1 (account w.2.1 o.2).1
    have u := i w.1 o.1 a
    have v := j w.2.1 o.2 b
    simp only [FPT.Wire,Nat.card_sum,excess,fMixes,FPT.concl,c]
    omega
  | and x l r i j =>
    obtain ⟨wl,wr,al,ar,bl,br,d⟩ := w
    obtain ⟨a,b,c⟩ := and_step (x:=x) s d al ar bl br (account wl o.1).1 (account wr o.2).1
    have u := i wl o.1 a
    have v := j wr o.2 b
    simp only [FPT.Wire,Nat.card_sum,excess,fMixes,FPT.concl,c]
    omega

lemma surviving (hp : FProves p Γ) (o : p.Ordinary)
    (i : X.toData.Iso (Full.toCombinatorialProof hp o).toData) :
    1 + joins X + required X ≤ Nat.card p.Wire := by
  obtain ⟨h,⟨e,_⟩⟩ := Full.normalForm_spec hp o
  let v := Full.normalForm hp o
  have j : X.toData.Iso (Weak.toCombinatorialProof h).toData := i
  obtain ⟨f,_,_⟩ := Weak.corollaryA'' h.good
  have a := Nat.card_le_card_of_injective f f.injective
  have b := weak_balance h j
  have c : Nat.card X.W = Nat.card (gc v).Wire * 2 := by
    rw [annals_card j]
    change Nat.card ((gc v).Wire × Bool) = _
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
  rw [required_eq h j,Nat.card_congr (e.trans (ofWWire v))]
  unfold v at *
  omega

theorem layer_lower (l : Layer Γ) (a : n ∈ fullLengths false X) :
    width Γ + 3 * (joins X + required X) ≤ n + 1 + 2 * width (tops Γ) := by
  obtain ⟨p,h,o,b,i,rfl⟩ := a
  have z : fMixes p = 0 := b.resolve_left (by decide +kernel)
  have k := charge h.1 o (h.2.1.symm ▸ l)
  have u := (account h.1 o).2
  rw [h.2.1] at k u
  have t := surviving h o i
  omega

/-- Direct formula when the total expansion charge equals three per
conjunction component less two per conjunction root. -/
theorem three_per_mix (a : IsLeast (weakLengths true X) m) (l : Layer Γ)
    (t : SlotAt Γ 0) (b : 0 < required X)
    (tight : m + 1 + 2 * width (tops Γ) = width Γ + 3 * joins X) :
    Optimal false X (m + 3 * required X) := by
  obtain ⟨n,j,h⟩ := mixfree_upper a b t
  have k := layer_lower l (weak_subset_full false X j)
  refine optimal_of_lower (by rwa [show m + 3 * required X = n by omega]) ?_
  intro r v
  have y := layer_lower l v
  omega

end PWS.LKStar.Shortest.Shallow
