import ProofsWithoutSyntax.LKStarG12ProbeScale
import ProofsWithoutSyntax.LKStarG12ProbeDetect

/-!
# Checking a finite profile of term counts
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

open Hughes Hughes.Linking Fibres
open Image (Annals)

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula}
  {f : Frame Γ Δ Ω i j A} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {L : List ℕ} {n m : ℕ} {full : Bool}

/-- Proof interface for certifying a scale. The size and uniqueness
bounds concern only the test side. A coincidence of weights has to be
justified at every weight used by the decider. -/
structure Evidence {Ω : ASeq} (R S : Annals Ω → Prop) (n : ℕ) (L : List ℕ)
    (full : Bool) : Prop where
  size : ∀ Z, S Z → Fintype.card (ofAnnals Z).ι = n
  unique : ∀ Z W, S Z → S W → Z.toData.Iso W.toData
  sample : ∀ m ∈ L, ∃ Z, R Z ∧ Fintype.card (ofAnnals Z).ι = m ∧ (m = n → S Z)
  cover : full = true → ∀ Z, R Z →
    Fintype.card (ofAnnals Z).ι ∈ L ∧ (Fintype.card (ofAnnals Z).ι = n → S Z)
  present : L ≠ []

lemma read_count {κ : Type} [DecidableEq κ] {T : Table κ} {w : Word κ}
    (h : Reads (ofAnnals Z) T w) :
    Nat.card (Language T w) = Fintype.card (ofAnnals Z).ι := by
  obtain ⟨e,_⟩ := h
  exact (Nat.card_congr e).trans Nat.card_eq_fintype_card

theorem scale_of_evidence (g : Input f)
    (b : Evidence (EliminateEarly f X Y) (Compound.Reduce f X Y) n L full) :
    Scale f X Y n L full := by
  have shows (c) (h : Clear Ω c) :
      ((ofAnnals X).encode (ofAnnals Y) f h).Shows (portTable f X Y c) :=
    (indices_spec X).encode (indices_spec Y) f h
  refine ⟨f.finite g.first g.second,?_,?_,?_,?_,b.present⟩
  · intro c h w k v
    obtain ⟨Z,_,d⟩ := terms_early h (shows c h) k
    exact (read_count d).trans (b.size _ ((detect_word g d).mp v))
  · intro c h w k v p
    obtain ⟨Z,t,d⟩ := terms_early h (shows c h) k
    have a := (detect_word g d).mp v
    have bad : ∃ W, Compound.Reduce f X Y W ∧ ¬ EliminateEarly f X Y W :=
      (detect_iff g (H:=fun zs l => ¬ Recognized Ω c A (portTable f X Y c) zs l)
        (fun _ _ _ r => not_congr (recognized_iff h (shows c h) r))).mp p
    obtain ⟨W,z,e⟩ := bad
    exact e ((eliminateEarly_iff h).mpr (((eliminateEarly_iff h).mp t).iso
      (ofAnnals_iso.mpr (b.unique Z W a z))))
  · intro c h m p
    obtain ⟨Z,t,d,j⟩ := b.sample m p
    obtain ⟨w,k,u⟩ := early_terms h (shows c h) t
    exact ⟨w,k,(read_count u).trans d,fun e => (detect_word g u).mpr (j e)⟩
  · intro a c h w k
    obtain ⟨Z,t,d⟩ := terms_early h (shows c h) k
    rw [read_count d,detect_word g d]
    exact b.cover a _ t

end PWS.LKStar.G12.Probes
