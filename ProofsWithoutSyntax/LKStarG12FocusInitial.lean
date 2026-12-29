import ProofsWithoutSyntax.LKStarG12FocusSecond

/-!
# An initial resolved witness for Mix-free inputs

Either the split itself or the very next reduction has a resolved
part outside the ordinary hub. We do not have to wait for a literal. In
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

lemma NextMissing.iso (g : NextMissing X K) (e : X.Iso Y) : NextMissing Y K :=
  fun n _ m _ k => g (fun a => n (a.iso e)) m (cut_pre e k)

theorem first_focus (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (n : NoMix P Q)
    (a : Big A) (r : Reduce (start f h (ofAnnals P) (ofAnnals Q)) t) :
    NextMissing t.X t.cuts := by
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
    exact (focus_second_or g e l (rg false) (rg true) (p true) ⟨w.cut,w.clear⟩).iso iso
  | andOr U W g e out cuts iso =>
    have eq := (Formula.conj.inj (Option.some.inj (form.symm.trans e))).1
    subst A
    cases out
    have r : J = {0::c,1::c} := by simpa [start] using cuts
    subst J
    exact (focus_second_and g e l (rg true) (rg false) (p false) ⟨w.cut,w.clear⟩).iso iso

theorem initial_missing (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (n : NoMix P Q)
    (a : Big A) (r : Reduce (start f h (ofAnnals P) (ofAnnals Q)) t) (k : Reduce t u) :
    Missing t.X t.cuts ∨ Missing u.X u.cuts := by
  obtain ⟨d,m,k⟩ := k
  exact or_iff_not_imp_left.mpr fun z => first_focus f h n a r z m k

end PWS.LKStar.G12.Outer
