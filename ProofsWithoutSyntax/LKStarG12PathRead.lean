import ProofsWithoutSyntax.LKStarG12Incidence

/-!
# Interpreting ranked path constraints in a linking
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A B : Formula}
  {T : Table κ} {w v : Word κ} {X : Linking Γ} {Y : Linking Δ}

/-- Used only in the proof of the criterion. The test functions live
on the entire term algebra, independently of any order. -/
def queries (T : Table κ) : Table (Strand κ) where
  loc u := u.1.site T u.2
  adj u v := u.1.near T u.2 v.1 v.2

abbrev Reads (X : Linking Γ) (T : Table κ) (w : Word κ) : Prop :=
  X.ShowsOn (queries T) (Strand.fits T w)

lemma Reads.iso (h : Reads X T w) (i : X.Iso Y) : Reads Y T w :=
  Shows.iso h i

lemma Reads.nil (h : X.Shows T) : Reads X T [] := by
  obtain ⟨g,a,l⟩ := h
  let f (i : κ) : Language T [] := ⟨.atom i,by simp [Strand.fits]⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact Strand.atom.inj (congrArg Subtype.val e)
    · rintro ⟨u,m⟩
      cases u with
      | atom i => exact ⟨i,rfl⟩
      | _ => simp [Strand.fits] at m
  let e := Equiv.ofBijective f bij
  refine ⟨e.symm.trans g,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,d⟩
    obtain ⟨k,rfl⟩ := e.surjective i
    obtain ⟨m,rfl⟩ := e.surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact a (k,b) (m,d)
  · rintro ⟨i,b⟩
    obtain ⟨k,rfl⟩ := e.surjective i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact l (k,b)

lemma Reads.defect (h : Reads X T w) (x : Language T w) :
    Defect T Γ w x.val ↔ X.Fails Set.univ (h.choose x) := by
  have adj (i : Language T w) b (j : Language T w) d :
      X.C.Adj (h.choose i,b) (h.choose j,d) ↔ i.val.near T b j.val d = true :=
    h.choose_spec.1 (i,b) (j,d)
  have loc (i : Language T w) b : X.loc (h.choose i,b) = i.val.site T b :=
    h.choose_spec.2 (i,b)
  constructor
  · rintro ⟨b,y,r,g⟩
    refine ⟨b,y,by rwa [loc],?_⟩
    rintro ⟨j,d⟩ _ a
    obtain ⟨k,rfl⟩ := h.choose.surjective j
    rw [loc]
    exact g k.val k.property d ((adj _ _ _ _).mp a)
  · rintro ⟨b,y,r,g⟩
    rw [loc] at r
    refine ⟨b,y,r,fun j m d a => ?_⟩
    let k : Language T w := ⟨j,m⟩
    have e := g (h.choose k,d) (Set.mem_univ _) ((adj _ _ k d).mpr a)
    rwa [loc] at e

lemma Reads.covered (h : Reads X T w) : Covered T Γ w ↔ X.Lifts Set.univ := by
  rw [lifts_iff]
  constructor
  · intro a j _
    obtain ⟨k,rfl⟩ := h.choose.surjective j
    exact mt (h.defect k).mpr (a _ k.property)
  exact fun a x m => mt (h.defect ⟨x,m⟩).mp (a _ trivial)

lemma Reads.delete (h : Reads X T w) (x : Language T w) :
    Reads (X.keep {h.choose x}ᶜ) T (.veto x.val :: w) := by
  let f (i : Language T (.veto x.val :: w)) : Language T w :=
    ⟨i.val,(show Strand.fits T w i.val ∧ i.val ≠ x.val by
      simpa only [Strand.fits] using i.property).1⟩
  refine Shows.keep (φ:=f) h (fun i j e => Subtype.ext (congrArg (fun u : Language T w => u.val) e)) ?_ ?_
  · intro i m
    obtain ⟨j,rfl⟩ := h.choose.surjective i
    exact ⟨⟨j.val,by
      rw [Strand.fits]
      exact ⟨j.property,fun e => m (congrArg h.choose (Subtype.ext e))⟩⟩,rfl⟩
  · intro i e
    have z : f i = x := h.choose.injective e
    have a := i.property
    rw [Strand.fits] at a
    exact a.2 (congrArg Subtype.val z)

end PWS.LKStar.G12.Fibres
