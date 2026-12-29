import ProofsWithoutSyntax.LKStarG12PathRead

/-!
# Completeness of unary and binary tests on input terms
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A B : Formula}
  {T : Table κ} {w v : Word κ} {X : Linking Γ} {Y : Linking Δ}

theorem match_iff (a : Reads X T w) (b : Reads Y T v) :
    Match T w v ↔ X.Iso Y := by
  obtain ⟨f,hf,gf⟩ := a
  obtain ⟨g,hg,gg⟩ := b
  constructor
  · rintro ⟨e,loc,adj⟩
    refine ⟨f.symm.trans (e.trans g),?_,?_⟩
    · rintro ⟨u,s⟩ ⟨z,t⟩
      obtain ⟨i,rfl⟩ := f.surjective u
      obtain ⟨j,rfl⟩ := f.surjective z
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      refine (hf (i,s) (j,t)).trans (Iff.trans ?_ (hg (e i,s) (e j,t)).symm)
      change i.val.near T s j.val t = true ↔ (e i).val.near T s (e j).val t = true
      rw [adj]
    · rintro ⟨u,s⟩
      obtain ⟨i,rfl⟩ := f.surjective u
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      exact (gg (e i,s)).trans ((loc i s).trans (gf (i,s)).symm)
  · rintro ⟨e,h,k⟩
    refine ⟨f.trans (e.trans g.symm),?_,?_⟩
    · intro i s
      have z := gg (g.symm (e (f i)),s)
      simp only [Equiv.apply_symm_apply] at z
      exact z.symm.trans ((k (f i,s)).trans (gf (i,s)))
    · intro i s j t
      have z := hg (g.symm (e (f i)),s) (g.symm (e (f j)),t)
      simp only [Equiv.apply_symm_apply] at z
      exact Bool.eq_iff_iff.mpr (z.symm.trans ((h (f i,s) (f j,t)).symm.trans (hf (i,s) (j,t))))

end PWS.LKStar.G12.Fibres
