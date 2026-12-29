import ProofsWithoutSyntax.LKStarG12Second
import ProofsWithoutSyntax.LKStarG12Maximal

/-!
# The initial discrepancy for Mix-free inputs

Either the split itself or the very next reduction has a larger free
hub than ordinary hub. We do not have to wait for a literal. In
particular nothing is assumed about the ranks of the two children,
the multiplicities of their leaves, or which child is selected next.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)
open Image (Annals)

variable {Γ Δ Ω : ASeq} {A : Formula} {c i j : Addr} {X Y : Linking Γ}
  {P : Annals Γ} {Q : Annals Δ} {K : Finset Addr} {s t u : State}

lemma cut_pre (e : X.Iso Y) (r : Cut ⟨Γ,K,Y⟩ c t) : Cut ⟨Γ,K,X⟩ c t := by
  cases r with
  | orAnd A B f h out cuts iso =>
    exact .orAnd A B f h out cuts ((renames_id.mp
      (reduceOr_renames (renames_id.mpr e) f f h h (follows_id f))).trans iso)
  | andOr A B f h out cuts iso =>
    exact .andOr A B f h out cuts ((renames_id.mp
      (reduceAnd_renames (renames_id.mpr e) f f h h (follows_id f))).trans iso)
  | literal x b q h out cuts iso =>
    exact .literal x b q h out cuts ((literal_congr e h q).trans iso)

lemma NextGap.iso (g : NextGap X K) (e : X.Iso Y) : NextGap Y K :=
  fun n _ m _ k => g (fun a => n (a.iso e)) m (cut_pre e k)

lemma first_reaches (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (n : NoMix P Q)
    (b : Bool) :
    (((ofAnnals P).encode (ofAnnals Q) f h).project cut_at b).Reaches Set.univ c := by
  cases b
  · obtain ⟨v,_,k⟩ := (ofAnnals_reaches P i).mpr
      (strongAt_meets n.1 (by rw [f.first]; simp))
    let a := firstHalf (ofAnnals P) (ofAnnals Q) f h
    exact ⟨(a.e (.inl v.1),v.2),trivial,(a.port v).mpr k⟩
  · obtain ⟨v,_,k⟩ := (ofAnnals_reaches Q j).mpr
      (strongAt_meets n.2 (by rw [f.second]; simp))
    let a := secondHalf (ofAnnals P) (ofAnnals Q) f h
    exact ⟨(a.e (.inl v.1),v.2),trivial,(a.port v).mpr k⟩

theorem first_split (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (n : NoMix P Q)
    (a : Big A) (r : Reduce (start f h (ofAnnals P) (ofAnnals Q)) t) :
    NextGap t.X t.cuts := by
  have l := start_lax (f:=f) h P Q
  have ok := start_ok (f:=f) (X:=ofAnnals P) (Y:=ofAnnals Q) h
  have rg := rigid_start f h n.1 n.2
  have p := first_reaches f h n
  obtain ⟨d,k,b⟩ := r
  have same : d = c := Finset.mem_singleton.mp k
  subst d
  obtain ⟨Θ,J,V⟩ := t
  have w := (b.ok ok k).1
  have form : (start f h (ofAnnals P) (ofAnnals Q)).Γ c = some (conj A A.dual) := cut_at
  cases b with
  | literal x z q z' => exact (a x z (Formula.conj.inj (Option.some.inj (form.symm.trans z'))).1).elim
  | orAnd U W g e out cuts iso =>
    have eq := (Formula.conj.inj (Option.some.inj (form.symm.trans e))).1
    subst A
    cases out
    have r : J = {0::c,1::c} := by simpa [start] using cuts
    subst J
    exact (second_or g e l (rg false) (rg true) (p true) ⟨w.cut,w.clear⟩).iso iso
  | andOr U W g e out cuts iso =>
    have eq := (Formula.conj.inj (Option.some.inj (form.symm.trans e))).1
    subst A
    cases out
    have r : J = {0::c,1::c} := by simpa [start] using cuts
    subst J
    exact (second_and g e l (rg true) (rg false) (p false) ⟨w.cut,w.clear⟩).iso iso

theorem initial_gap (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (n : NoMix P Q)
    (a : Big A) (r : Reduce (start f h (ofAnnals P) (ofAnnals Q)) t) (k : Reduce t u) :
    GapAt t.X t.cuts ∨ GapAt u.X u.cuts := by
  obtain ⟨d,m,k⟩ := k
  exact or_iff_not_imp_left.mpr fun z => first_split f h n a r z m k

/-- With the early states embedded in their matching late states, the
same alternative gives a strict pair no later than the second step. -/
theorem initial_strict (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (n : NoMix P Q)
    (a : Big A) (r : Reduce (start f h (ofAnnals P) (ofAnnals Q)) t) (k : Reduce t u)
    {t' u' : State} (e : Mend.Below t' t) (v : Mend.Below u' u)
    (l : t'.X.Lifts Set.univ) (m : u'.X.Lifts Set.univ) :
    Strict t t' ∨ Strict u u' :=
  (initial_gap f h n a r k).imp (strict_of_gap e l) (strict_of_gap v m)

end PWS.LKStar.G12.Outer
