import ProofsWithoutSyntax.LKStarG12PathRealize
import ProofsWithoutSyntax.LKStarG12PathCompare

/-!
# Comparison of ranked words with saturated words
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A B : Formula}
  {T : Table κ} {w v : Word κ} {X : Linking Γ} {Y : Linking Δ}
  {z : Addr} {D E : Formula} {r s t : State} {full : Bool} {K : Finset Addr}
  {i j : Addr} {f : Compound.Frame Γ Δ Ω i j A} {P : Image.Annals Γ} {Q : Image.Annals Δ}

open Image (Annals)

def Realized (r : State) (full : Bool) (Z : Annals Ω) :=
  ∃ t, Relation.ReflTransGen (Moves full) r t ∧ Final t ∧ t.X.Iso (ofAnnals Z)

lemma ranked_word {Z : Annals Ω} (h : Clear Ω c)
    (a : ((ofAnnals P).encode (ofAnnals Q) f h).Shows T)
    (k : Realized (start f h (ofAnnals P) (ofAnnals Q)) full Z) :
    ∃ w, Complete T Ω c A full w ∧ Reads (ofAnnals Z) T w := by
  obtain ⟨t,p,d,g⟩ := k
  obtain ⟨w,b,n⟩ := order_of_path (Ω:=Ω) (A:=A) (c:=c) _ a p
  have e : t.Γ = Ω := (State.rest_empty d.1).symm.trans
    (((forget_moves p).sound (start_ok h) (start_lax (f:=f) h P Q)).2.1.trans (start_rest h))
  refine ⟨w,⟨?_,?_⟩,n.iso g⟩
  · rwa [e,d.1] at b
  · rw [← e]
    exact n.covered.mpr d.2

lemma word_realized (h : Clear Ω c)
    (a : ((ofAnnals P).encode (ofAnnals Q) f h).Shows T)
    (k : Complete T Ω c A full w) :
    ∃ Z : Annals Ω, Realized (start f h (ofAnnals P) (ofAnnals Q)) full Z ∧
      Reads (ofAnnals Z) T w := by
  obtain ⟨U,p,b⟩ := path_of_order _ a h (start_lax (f:=f) h P Q) k.1
  have l : U.Lifts Set.univ := b.covered.mp k.2
  have ne : Nonempty U.ι := by
    have ok : (start f h (ofAnnals P) (ofAnnals Q)).Ok := start_ok h
    obtain ⟨x,_⟩ := ((forget_moves p).sound ok (start_lax (f:=f) h P Q)).2.2
    exact ⟨x⟩
  have iso := (ofAnnals_proof U ne l).symm
  exact ⟨_,⟨_,p,⟨rfl,l⟩,iso⟩,b.iso iso⟩

theorem saturates_iff (h : Clear Ω c)
    (a : ((ofAnnals P).encode (ofAnnals Q) f h).Shows T) :
    Insensitive f P Q ↔ Saturates T Ω c A := by
  constructor
  · intro k w d
    obtain ⟨Z,r,u⟩ := word_realized h a d
    have b : Realized (start f h (ofAnnals P) (ofAnnals Q)) true Z := by
      unfold Realized at r ⊢
      rw [freely] at r
      rw [wholly]
      exact (eliminateEarly_iff h).mp ((k Z).mp ((eliminate_iff h).mpr r))
    obtain ⟨v,f,l⟩ := ranked_word h a b
    exact ⟨v,f,(match_iff u l).mpr (.refl _)⟩
  · intro k Z
    rw [eliminate_iff h,eliminateEarly_iff h]
    refine ⟨fun r => ?_,Early.outcome⟩
    have b : Realized (start f h (ofAnnals P) (ofAnnals Q)) false Z := by
      unfold Realized
      rw [freely]
      exact r
    obtain ⟨w,d,u⟩ := ranked_word h a b
    obtain ⟨v,g,m⟩ := k w d
    obtain ⟨Y,p,l⟩ := word_realized h a g
    unfold Realized at p
    rw [wholly] at p
    exact Early.iso p ((match_iff u l).mp m).symm

end PWS.LKStar.G12.Fibres
