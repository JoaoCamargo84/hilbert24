import ProofsWithoutSyntax.LKStarG10Free
import ProofsWithoutSyntax.LKStarG9RawSchemes
import ProofsWithoutSyntax.LKStarG9Family
import ProofsWithoutSyntax.LKStarG9Directed
import ProofsWithoutSyntax.LKStarN2Schemes

/-!
# Which moves present the kernel (G10, part B)

The kernel of the translation is one equivalence. Global excision and marked moves describe it.
Three statements say when finitely many local schemes do so as well. They are about unit-free
calculi with Mix.

| Theorem | Marks | How a scheme meets its context | Finite complete family |
|---|---|---|---|
| `linear_kernel` | yes, no `∗` | linear marked schemes, LK\*W | yes |
| `transport_incomplete` | no | the hole moves by transport, full LK | no |
| `raw_kernel` | no | stored addresses may be exchanged, full LK | yes |

So marks are needed only for schemes under transport, and nothing here says that `∗` is needed.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unified

open Perm (ASeq)
open MixFree (PathIn)
open Weak.Full (FProves piY SigmaY Scheme SchemeMove RawSchemeMove)

variable {Γ : ASeq}

theorem linear_kernel (h : Finitary Γ) (p q : (weak Γ h).Proof) : (weak Γ h).eqv p q ↔
    PathIn (Weak.Marked.Free.FreeVertex Γ) (Syn.Edge Syn.linear)
      (Weak.Marked.embed p.1) (Weak.Marked.embed q.1) :=
  ((weak Γ h).kernel p q).symm.trans ((Weak.annalsIso_iff_hubIso p.2 q.2).trans
    (Syn.linear_presents Γ p.1 q.1 p.2 q.2))

theorem raw_kernel (h : Finitary Γ) (p q : (full Γ h).Proof) : (full Γ h).eqv p q ↔
    PathIn (fun t => FProves t Γ ∧ t.MarkFree) (RawSchemeMove Syn.rawFamily) p.tree q.tree :=
  ((full Γ h).kernel p q).symm.trans
    ((Weak.Full.annalsIso_iff_hubIso p.proves q.proves p.ord q.ord).trans
      (Syn.raw_presentation.2 Γ p.tree q.tree p.proves q.proves p.ord q.ord))

/-- The conclusion of a proof is always finitary. -/
theorem Finitary.of_weak {p : Weak.WPT} (h : Weak.WProves p Γ) : Finitary Γ :=
  ⟨h.2.2,(Weak.candidates p).finite_toSet.subset fun _ m => Weak.covered (by rw [h.2.1]; exact m)⟩

theorem Finitary.of_paper (p : Gentzen.Paper Γ) : Finitary Γ :=
  .of_weak (Weak.Full.normalForm_spec p.proves p.ord).1

/-- **The obstruction.** For every finite family of sound ordinary schemes, whose holes move by
transport, there is a sequent with two proofs of one class that the family does not join. The
paths may use the 24 permutations, E, binary D and O1 to O5 in any context and in both
directions, and all their vertices are proofs of the sequent without marks. The sequent depends
on the family: its size grows with the largest scheme. -/
theorem transport_incomplete (𝓜 : List Scheme) : ∃ (Γ : ASeq) (h : Finitary Γ)
    (p q : (full Γ h).Proof), (full Γ h).proof p = (full Γ h).proof q ∧
      ¬PathIn (fun t => FProves t Γ ∧ t.MarkFree) (SchemeMove 𝓜) p.tree q.tree := by
  let s := Weak.Full.schemeBound 𝓜
  let p : Gentzen.Paper (SigmaY s) := ⟨piY s,Weak.Full.piY_proves s,Weak.Full.piY_ordinary s⟩
  let q : Gentzen.Paper (SigmaY s) :=
    ⟨Weak.Full.gc (piY s),Weak.Full.gc_piY_proves s,Weak.Full.gc_piY_ordinary s⟩
  obtain ⟨e,n⟩ := Weak.Full.theoremNDE_finite 𝓜 (Weak.Full.four_le_schemeBound 𝓜)
    fun _ m => Weak.Full.size_le_schemeBound m
  exact ⟨_,.of_paper p,p,q,System.proof_eq.mpr (((full _ (.of_paper p)).kernel p q).mp
    ((Weak.Full.annalsIso_iff_hubIso p.proves q.proves p.ord q.ord).mpr e)),n⟩

/-- Collection to the normal form gc is directed with M3. Without M3 the same proofs are joined
by an equivalence, and the directed form is false. -/
theorem collection :
    (∀ t : Weak.Full.FPT, Weak.Full.FGood t → t.Ordinary → Weak.Full.LRed t (Weak.Full.gc t)) ∧
    (∀ t : Weak.Full.FPT, Weak.Full.FGood t → t.Ordinary → Weak.Full.L'Eq t (Weak.Full.gc t)) ∧
    ¬∀ t : Weak.Full.FPT, Weak.Full.FGood t → t.Ordinary →
      Relation.ReflTransGen Weak.Full.LStep' t (Weak.Full.gc t) :=
  ⟨fun _ => Weak.Full.theoremL_F,fun _ => Weak.Full.theoremL'_F,Weak.Full.no_directed_collection⟩

end PWS.LKStar.Unified
