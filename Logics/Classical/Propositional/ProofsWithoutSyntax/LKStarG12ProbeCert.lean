import ProofsWithoutSyntax.LKStarG12ProbeCheck

/-!
# Certificates for concrete inputs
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

open Hughes.Eval
open Image (strongProof)

variable {G H : Ctx} {x y : Perm.PT} {rs : List (List ℕ)}

lemma sceneInput (s : Scene G H f) : Input f := by
  refine ⟨?_,?_,?_,s.incomp⟩
  · have k := s.parts.2.2.2.2.1
    cases A with
    | lit => cases k
    | conj | disj => intro a b e; cases e
  · rw [s.first]; exact ⟨flat_incomp s.parts.1,seqOf_finite _⟩
  · rw [s.second]; exact ⟨flat_incomp s.parts.2.1,seqOf_finite _⟩

lemma card_tab {R : Tab} (p : (ofAnnals Z).Shows R.table) :
    Fintype.card (ofAnnals Z).ι = R.length := p.card.trans (Fintype.card_fin _)

theorem certify_scale (s : Scene G H f) (p : (ofAnnals X).Shows (table x).table)
    (q : (ofAnnals Y).Shows (table y).table) (fx : Atomic.StrongAt X 0)
    (fy : Atomic.StrongAt Y 0) (h : certify A x y G H rs n L = true)
    (short : ∀ a ∈ rs, a.length < 8) (l : L ≠ []) :
    Scale f X Y n L rs.isEmpty := by
  apply scale_of_evidence (sceneInput s)
  unfold certify at h
  dsimp only at h
  cases e : Eval.target A G H (remain 1 2 G H) (table x) (table y)
      (join 128 1 2 (table x) (table y)) with
  | none => rw [e] at h; cases h
  | some C =>
    rw [e] at h
    have k : checkSizes C (selectTests A x y (remain 1 2 G H) rs) n L = true := h
    obtain ⟨sz,row,member⟩ := check_spec k
    have spec := s.large p q fx fy e
    refine ⟨fun Z u => (card_tab ((spec Z).mp u)).trans sz,
      fun Z W u v => ofAnnals_iso.mp (shows_iso ((spec Z).mp u) ((spec W).mp v)),?_,?_,l⟩
    · intro m a
      obtain ⟨R,g,d⟩ := member m a
      obtain ⟨ne,_,tie⟩ := row R g
      obtain ⟨Z,u,v⟩ := ((s.early p q).2 R (select_mem g ne short)).resolve_left ne
      exact ⟨Z,u,(card_tab v).trans d,fun t => (spec Z).mpr (v.like (tie (d.trans t)))⟩
    · intro all Z u
      obtain ⟨R,m,v⟩ := (s.early p q).1 Z u
      have mem : R ∈ selectTests A x y (remain 1 2 G H) rs := by
        rw [selectTests,ite_eq_left all]; exact m
      obtain ⟨ne,g,tie⟩ := row R mem
      have a := v.resolve_left ne
      rw [card_tab a]
      exact ⟨g,fun t => (spec Z).mpr (a.like (tie t))⟩

theorem trial_scale {k : Trial} (c : k.Cut) (h : trialCheck k rs n L = true)
    (short : ∀ a ∈ rs, a.length < 8) (l : L ≠ []) :
    Scale c.frame (strongProof c.left) (strongProof c.right) n L rs.isEmpty := by
  unfold trialCheck at h
  cases e : setting k with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    obtain ⟨z,scene,bx,by_⟩ := setting_spec (G:=s.1) (H:=s.2) e
    exact certify_scale scene (strong_shows c.left bx) (strong_shows c.right by_)
      (strong_free c.left bx) (strong_free c.right by_) h short l

end PWS.LKStar.G12.Probes
