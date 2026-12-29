import ProofsWithoutSyntax.LKStarG12FocusGate

/-!
# Forcing an occupied child from the absence of a resolved witness
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c d i j : Addr} {b : Bool}
  {X : Linking Γ} {Y : Linking Δ} {Z : Linking Ω} {M K : Set X.ι} {U : Set Y.ι} {D : Finset Addr}

def Covered (X : Linking Γ) (c d : Addr) : Prop :=
  ∀ M, Inside (· ≠ d) X M → Resolved (· ≠ c) X M → ∃ N, Off (· ≠ d) X N ∧ M ⊆ N

lemma covered (m : c ∈ D) (only : ∀ z ∈ D, z ≠ d → z = c)
    (h : ¬ Missing X D) : Covered X c d := by
  intro M i f
  have r : Resolved (· ∉ D) X M := f.restrict fun v k =>
    ⟨fun n h => n (only _ h (i v k)),fun n h => n (h.symm ▸ m)⟩
  exact ⟨X.hub,fun _ k _ _ t => X.lifts_hub k t,by_contra fun a => h ⟨M,r,a⟩⟩

lemma covered_back {R : X.ι → Y.ι → Prop} (p : c ∈ D)
    (only : ∀ z ∈ D, z ≠ d → z = c) (a : ¬ Missing Y D)
    (h : Transfer (· ≠ d) X Y R) : Covered X c d := by
  intro M i f
  obtain ⟨j,k⟩ := h.resolved i f
  obtain ⟨N,g,sub⟩ := covered p only a _ j k
  refine ⟨_,h.pull g,?_⟩
  intro v t
  obtain ⟨j,w⟩ := h.total v (fun b => i (v,b) t)
  exact ⟨j,sub ⟨v,t,w⟩,w⟩

lemma just_low : ∀ z ∈ ({0::c,1::c} : Finset Addr), z ≠ 1::c → z = 0::c := by
  intro z m n
  exact (Finset.mem_insert.mp m).resolve_right fun k => n (Finset.mem_singleton.mp k)

lemma just_high : ∀ z ∈ ({0::c,1::c} : Finset Addr), z ≠ 0::c → z = 1::c := by
  intro z m n
  exact Finset.mem_singleton.mp ((Finset.mem_insert.mp m).resolve_left n)

lemma covers_left (f : Plant Γ Ω c c false A B) (g : Plant Δ Ω j c true A B)
    (e : c ≠ d) (n : Δ d = none) (p : Feeds Y j)
    (a : Covered (X.conjoin Y f g) c d) : X.Reaches Set.univ c := by
  obtain ⟨J,l,t,m,r⟩ := p
  obtain ⟨N,o,w⟩ := a (Sum.inr '' J) (by
    rintro ⟨_,s⟩ ⟨k,_,rfl⟩
    exact plant_away g e n (X:=Y) (k,s)) (planted_resolved g l _ (fun _ _ z => z) (fun _ => rfl))
  obtain ⟨u,_,k⟩ := (reach_iff f g o e).mpr ⟨t,w ⟨_,m,rfl⟩,r⟩
  exact ⟨u,trivial,k⟩

lemma covers_right (f : Plant Γ Ω i c false A B) (g : Plant Δ Ω c c true A B)
    (e : c ≠ d) (n : Γ d = none) (p : Feeds X i)
    (a : Covered (X.conjoin Y f g) c d) : Y.Reaches Set.univ c := by
  obtain ⟨J,l,t,m,r⟩ := p
  obtain ⟨N,o,w⟩ := a (Sum.inl '' J) (by
    rintro ⟨_,s⟩ ⟨k,_,rfl⟩
    exact plant_away f e n (X:=X) (k,s)) (planted_resolved f l _ (fun _ _ z => z) (fun _ => rfl))
  obtain ⟨u,_,k⟩ := (reach_iff f g o e).mp ⟨t,w ⟨_,m,rfl⟩,r⟩
  exact ⟨u,trivial,k⟩

end PWS.LKStar.G12.Outer
