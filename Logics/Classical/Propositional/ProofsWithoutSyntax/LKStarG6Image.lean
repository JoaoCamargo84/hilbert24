import ProofsWithoutSyntax.LKStarFHub
import ProofsWithoutSyntax.LKStarG6Trace

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (Site FG Edge Record)

variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

open Weak (WPT WProves WGood)
variable {t : PT} {p : WPT} {X Y : Annals Γ}

section Isomorphisms
variable {P : SimpleGraph V} {ℓ : V → Atom ℕ} {D E F : CPData P ℓ}

lemma iso_refl (D : CPData P ℓ) : D.Iso D :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩

lemma iso_symm (h : D.Iso E) : E.Iso D := by
  obtain ⟨e,a,b,c⟩ := h
  refine ⟨e.symm,?_,?_,?_⟩
  · intro u v
    simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using (a (e.symm u) (e.symm v)).symm
  · intro u v
    simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using (b (e.symm u) (e.symm v)).symm
  · intro u
    simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using (c (e.symm u)).symm

lemma iso_trans (h : D.Iso E) (k : E.Iso F) : D.Iso F := by
  obtain ⟨e,a,b,c⟩ := h
  obtain ⟨f,d,g,m⟩ := k
  exact ⟨e.trans f,fun u v => (a u v).trans (d _ _),fun u v => (b u v).trans (g _ _),
    fun u => (m _).trans (c u)⟩

lemma iso_index (i : W ≃ D.W) (j : W ≃ E.W)
    (a : ∀ x y, D.C.Adj (i x) (i y) ↔ E.C.Adj (j x) (j y))
    (c : ∀ x y, D.colouring.r (i x) (i y) ↔ E.colouring.r (j x) (j y))
    (m : ∀ x, E.h (j x) = D.h (i x)) : D.Iso E := by
  refine ⟨i.symm.trans j,?_,?_,?_⟩
  · intro u v
    simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using a (i.symm u) (i.symm v)
  · intro u v
    simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using c (i.symm u) (i.symm v)
  · intro u
    simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using m (i.symm u)
end Isomorphisms

theorem joinOK_iff_of_iso (i : X.toData.Iso Y.toData) : JoinOK X ↔ JoinOK Y :=
  ⟨joinOK_of_iso i,joinOK_of_iso (iso_symm i)⟩

theorem covers_iff_of_iso (i : X.toData.Iso Y.toData) : Covers X ↔ Covers Y :=
  ⟨covers_of_iso i,covers_of_iso (iso_symm i)⟩

theorem iso_of_core (hp : WProves p Γ) (k : Weak.core p = t)
    (d : Signing X ι) (f : t.Wire ≃ ι) (r : Decodes d.C d.tips (Perm.annotate t f)) :
    X.toData.Iso (Weak.toCombinatorialProof hp).toData := by
  obtain ⟨e,adj,col,tip⟩ := trace_core hp k f
  have w : t.WF := k ▸ (Weak.core_proves hp.good).1
  rw [Perm.direct_eq_E w] at adj tip
  refine iso_index d.e e (fun _ _ => (r.edge (fun _ _ => d.hom)).symm.trans (adj _ _))
    (fun _ _ => (d.colour _ _).trans (col _ _)) ?_
  intro u
  have m := (tip u (d.tips u).z (d.tips u).path).mp (r.record.mpr ⟨rfl,rfl⟩)
  exact Site.unique m.1 m.2

theorem strong_covers (h : Perm.Proves t Γ) : Covers (strongProof h) := by
  intro z m
  apply ((core_decode (strong_proves h)).live z).mp
  rw [coreNet,ne_eq,Perm.annotate_eq_none,core_strong h.1,h.2.1]
  exact m

/-- LK* on the given addresses. Coverage itself forces finite support. -/
theorem strong_image_iff (hi : Perm.Incomp Γ) (X : Annals Γ) :
    (∃ (t : PT) (h : Perm.Proves t Γ), X.toData.Iso (strongProof h).toData) ↔
    Covers X ∧ JoinOK X := by
  constructor
  · rintro ⟨t,h,i⟩
    exact ⟨(covers_iff_of_iso i).mpr (strong_covers h),
      (joinOK_iff_of_iso i).mpr (weak_test (strong_proves h))⟩
  · rintro ⟨cover,test⟩
    obtain ⟨d,N,a,r,used,_⟩ := (reconstruction X hi).mp test
    obtain ⟨t,f,h,m⟩ := sequentialize_all a used
    rw [d.target_eq r cover] at h
    exact ⟨t,h,iso_of_core (strong_proves h) (core_strong h.1) d f (m.symm ▸ r)⟩

/-- LK*W may add arbitrary unhit roots to the reconstructed proof. -/
theorem weak_image_iff (hi : Perm.Incomp Γ) (hf : (rootsOf Γ).Finite) (X : Annals Γ) :
    (∃ (p : WPT) (hp : WProves p Γ), X.toData.Iso (Weak.toCombinatorialProof hp).toData) ↔
    JoinOK X := by
  constructor
  · rintro ⟨p,h,i⟩
    exact (joinOK_iff_of_iso i).mpr (weak_test h)
  · intro test
    obtain ⟨d,N,a,r,used,_⟩ := (reconstruction X hi).mp test
    obtain ⟨t,f,h,m⟩ := sequentialize_all a used
    have sub (z) : t.concl z = none ∨ t.concl z = Γ z := by
      rw [h.2.1,targetOf]
      cases n : N z with
      | none => exact .inl rfl
      | some v => exact .inr (r.type n).symm
    obtain ⟨p,hp,k⟩ := restore_core hi hf h.1 sub
    exact ⟨p,hp,iso_of_core hp k d f (m.symm ▸ r)⟩

open Weak

/-- Exact image of ordinary, cut-free, unit-free LK with Mix. -/
theorem full_image_iff (hi : Perm.Incomp Γ) (hf : Set.Finite {z | Γ z ≠ none}) (X : Annals Γ) :
    (∃ (p : Full.FPT) (hp : Full.FProves p Γ) (op : p.Ordinary),
      X.toData.Iso (Full.toCombinatorialProof hp op).toData) ↔ JoinOK X := by
  rw [← weak_image_iff hi hf]
  constructor
  · rintro ⟨p,hp,op,i⟩
    exact ⟨_,(Full.normalForm_spec hp op).1,i⟩
  · rintro ⟨p,hp,i⟩
    have h : Full.FProves (Full.ofW p) Γ :=
      ⟨Full.ofW_wf hp.1,(Full.ofW_concl hp.1).trans hp.2.1,hp.2.2⟩
    exact ⟨_,h,Full.ofW_ordinary p,iso_trans i (iso_symm
      (Full.toCombinatorialProof_indep h (Full.ofW_ordinary p) hp (Full.LaxEq.refl _)))⟩

end PWS.LKStar.Image
