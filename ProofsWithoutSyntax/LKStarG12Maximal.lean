import ProofsWithoutSyntax.LKStarG12Peak
import ProofsWithoutSyntax.LKStarAgreementBetween
import ProofsWithoutSyntax.LKStarG12Statements

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking Mend
open Image (Annals)
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A : Formula} {c i j : Addr} {s t u : State} {n : ℕ}

lemma below_core (g : Below s t) (l : s.X.Lifts Set.univ) : Mend.Sub s.X t.X.core := by
  obtain ⟨Γ,K,X⟩ := s
  obtain ⟨_,_,Y⟩ := t
  obtain ⟨rfl,rfl,a⟩ := g
  exact a.core l

/-- The lower bound needs only an embedding of the early endpoint. -/
theorem tight (f : Final t) (g : Below t u) (h : Ceiling u (count t.X)) :
    count u.X.core = count t.X :=
  le_antisymm (h.core (g.2.1.symm.trans f.1)) (below_core g f.2).card

/-- Insensitivity forces a maximal early run tight against its late extension. -/
theorem maximal {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ}
    (k : Clear Ω c) (h : Insensitive f P Q) :
    let s := start f k (ofAnnals P) (ofAnnals Q)
    ∃ t u, Relation.ReflTransGen Eager s t ∧ Final t ∧ Ceiling s (count t.X) ∧
      Relation.ReflTransGen Reduce s u ∧ Below t u ∧ count u.X.core = count t.X := by
  obtain ⟨t,r,g,b⟩ := early_peak (start_ok k) (start_lax (f:=f) k P Q) (start_rest k)
    (fun Z hZ => (eliminateEarly_iff k).mp ((h Z).mp ((eliminate_iff k).mpr hZ)))
  obtain ⟨u,p,a⟩ := run_above (Relation.ReflTransGen.mono (p:=Step)
    (fun _ _ => Eager.step) _ _ r)
  exact ⟨t,u,r,g,b,p,a,tight g a (b.reduce p)⟩

end PWS.LKStar.G12.Outer
