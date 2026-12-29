import ProofsWithoutSyntax.LKStarShortestMix

/-!
# A single admissibility test for four calculi

The syntax of ordinary LK is used only in the correctness proofs.
The table itself will store finite labelled drawings.
-/
namespace PWS.LKStar.Shortest.DP
open Perm Weak Weak.Full Image

structure Mode where
  full : Bool
  mix : Bool

variable {p q : FPT} {w : WPT} {r : URule} {x : Addr} {Γ : ASeq} {s : Mode}

def permits (s : Mode) (r : URule) (x : Addr) (Γ : ASeq) :=
  s.full = true ∨ r.seq x Γ ≠ none

def Fragment (s : Mode) : FPT → Prop
  | .ax .. => True
  | .ident .. => s.full = true
  | .wk _ _ p => Fragment s p
  | .un r x p => Fragment s p ∧ permits s r x p.concl
  | .and _ p q | .mix p q => Fragment s p ∧ Fragment s q
  | .star | .mark .. => False

def Valid (s : Mode) (p : FPT) :=
  p.WF ∧ p.Ordinary ∧ Fragment s p ∧ Allows s.mix (fMixes p)

lemma valid_full {mix : Bool} (h : p.WF) (o : p.Ordinary) (m : Allows mix (fMixes p)) :
    Valid ⟨true,mix⟩ p := by
  refine ⟨h,o,?_,m⟩
  clear h m
  induction p <;> simp_all [Fragment,FPT.Ordinary,permits]

lemma frag_embed (s : Mode) (h : w.WF) : Fragment s (ofW w) := by
  induction w with
  | ax => trivial
  | wk _ _ _ i => exact i h.1
  | un r x w i =>
    exact ⟨i h.1,.inr (by erw [ofW_concl h.1]; exact h.2.1)⟩
  | and _ _ _ i j | mix _ _ i j => exact ⟨i h.1,j h.2.1⟩

lemma valid_weak {mix : Bool} (h : w.WF) (m : Allows mix (MixFree.wMixes w)) :
    Valid ⟨false,mix⟩ (ofW w) :=
  ⟨ofW_wf h,ofW_ordinary _,frag_embed _ h,by rw [fMixes_ofW]; exact m⟩

lemma as_weak (h : p.WF) (v : Fragment s p) (b : s.full = false) :
    ∃ w : WPT, w.WF ∧ p = ofW w := by
  induction p with
  | star | mark => cases v
  | ax x y n => exact ⟨.ax x y n,h,rfl⟩
  | ident => simp [Fragment,b] at v
  | wk x A p i =>
    obtain ⟨u,k,rfl⟩ := i h.1 v
    exact ⟨.wk x A u,⟨k,by rw [← ofW_concl k]; exact h.2⟩,rfl⟩
  | un r x p i =>
    obtain ⟨u,k,rfl⟩ := i h.1 v.1
    have t := v.2.resolve_left (by simp [b])
    exact ⟨.un r x u,⟨k,by rwa [← ofW_concl k],by rw [← ofW_concl k]; exact h.2.2⟩,rfl⟩
  | mix p q i j =>
    obtain ⟨u,k,rfl⟩ := i h.1 v.1
    obtain ⟨w,l,rfl⟩ := j h.2.1 v.2
    exact ⟨.mix u w,⟨k,l,by rw [← ofW_concl k,← ofW_concl l]; exact h.2.2⟩,rfl⟩
  | and x p q i j =>
    obtain ⟨u,k,rfl⟩ := i h.1 v.1
    obtain ⟨w,l,rfl⟩ := j h.2.1 v.2
    refine ⟨.and x u w,⟨k,l,?_⟩,rfl⟩
    rw [← ofW_concl k,← ofW_concl l]
    exact h.2.2

def lengths (s : Mode) (X : Annals Γ) : Set ℕ :=
  if s.full then fullLengths s.mix X else weakLengths s.mix X

theorem length_iff {X : Annals Γ} {n : ℕ} :
    n ∈ lengths s X ↔
    ∃ (p : FPT) (h : FProves p Γ) (o : p.Ordinary), Valid s p ∧
      X.toData.Iso (Full.toCombinatorialProof h o).toData ∧ size p = n := by
  obtain ⟨_|_,mix⟩ := s
  · constructor
    · rintro ⟨u,h,m,i,rfl⟩
      exact ⟨_,embed h,ofW_ordinary _,valid_weak h.1 m,iso_trans i (iso_symm
        (Full.toCombinatorialProof_indep (embed h) (ofW_ordinary u) h (LaxEq.refl _))),
        embed_size _⟩
    · rintro ⟨p,h,o,v,i,rfl⟩
      obtain ⟨u,k,rfl⟩ := as_weak h.1 v.2.2.1 rfl
      have g : WProves u Γ := ⟨k,(ofW_concl k).symm.trans h.2.1,h.2.2⟩
      exact ⟨u,g,by rw [← fMixes_ofW]; exact v.2.2.2,
        iso_trans i (Full.toCombinatorialProof_indep h o g (LaxEq.refl _)),(embed_size _).symm⟩
  · constructor
    · rintro ⟨p,h,o,m,i,rfl⟩
      exact ⟨p,h,o,valid_full h.1 o m,i,rfl⟩
    · rintro ⟨p,h,o,v,i,rfl⟩
      exact ⟨p,h,o,v.2.2.2,i,rfl⟩

end PWS.LKStar.Shortest.DP
