import ProofsWithoutSyntax.LKStarG12Windows

/-!
# Reading two incidence tests against an arbitrary root colouring
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

variable {Γ : ASeq} {X : Image.Annals Γ} {κ : Type} [DecidableEq κ] {N : Perm.NetAt ℕ}
  {zs : List Addr} {l : Rows}

open Hughes Hughes.Linking Fibres
open Image (Annals row)

/-- Incidence constraints on a colouring of root occurrences. The same
number at two leaves must correspond to the same input term. -/
def Realizes (N : Perm.NetAt ℕ) (T : Table κ) (w : Word κ) : Prop :=
  ∃ e : Vertices N ≃ Token (Language T w),
    (∀ u v, Weak.Edge (Perm.E N) u.val v.val ↔
      (e u).1.val.near T (e u).2 (e v).1.val (e v).2 = true) ∧
    (∀ u v, u.val.1 = v.val.1 ↔ (e u).1 = (e v).1) ∧
    (∀ u z s, Weak.Record (Perm.E N) u.val z s ↔ (e u).1.val.site T (e u).2 = (z,s))

def ReadsAt (Γ : ASeq) (zs : List Addr) (T : Table κ) (w : Word κ) (l : Rows) : Prop :=
  FitsAt Γ zs l ∧ ∃ N, Layout zs l N ∧ Realizes N T w

variable {T : Table κ} {w : Word κ}

lemma numbered_terms (h : Reads (ofAnnals X) T w) :
    ∃ e : Token (Language T w) ≃ X.W,
      (∀ u v, X.C.Adj (e u) (e v) ↔ u.1.val.near T u.2 v.1.val v.2 = true) ∧
      (∀ u v, X.colouring.r (e u) (e v) ↔ u.1 = v.1) ∧
      (∀ u z s, row X.h z (e u) s ↔ u.1.val.site T u.2 = (z,s)) := by
  obtain ⟨e,a,m⟩ := h
  obtain ⟨f,b,c,l⟩ := ofAnnals_data X
  let g : Token (Language T w) ≃ X.W := (e.prodCongr (Equiv.refl Bool)).trans f
  refine ⟨g,fun u v => (b _ _).symm.trans (a u v),?_,?_⟩
  · intro u v
    exact (c _ _).symm.trans e.injective.eq_iff
  · intro u z s
    have k : X.h (g u) = (ofAnnals X).site (e u.1,u.2) := l (e u.1,u.2)
    have t : (ofAnnals X).loc (e u.1,u.2) = u.1.val.site T u.2 := m u
    rw [← t,← (ofAnnals X).site_loc]
    change (X.h (g u)).z = z ∧ (X.h (g u)).path = s ↔ _
    rw [k]
    exact Prod.mk_inj.symm

theorem realizes_iff (h : Reads (ofAnnals X) T w) :
    Realizes N T w ↔ Picture X N := by
  obtain ⟨e,a,b,d⟩ := numbered_terms h
  constructor
  · rintro ⟨g,i,j,k⟩
    exact ⟨g.trans e,fun u v => (i u v).trans (a _ _).symm,
      fun u v => (j u v).trans (b _ _).symm,fun u z s => (k u z s).trans (d _ _ _).symm⟩
  · rintro ⟨g,i,j,k⟩
    let r := g.trans e.symm
    have m (u) : e (r u) = g u := e.apply_symm_apply _
    refine ⟨r,fun u v => ?_,fun u v => ?_,fun u z s => ?_⟩
    · rw [← a (r u) (r v),m,m]; exact i u v
    · rw [← b (r u) (r v),m,m]; exact j u v
    · rw [← d (r u) z s,m]; exact k u z s

theorem readsAt_iff (h : Reads (ofAnnals X) T w) : ReadsAt Γ zs T w l ↔ View X zs l := by
  simp only [ReadsAt,View,realizes_iff h]

end PWS.LKStar.G12.Probes
