import ProofsWithoutSyntax.LKStarG12Fork

/-!
# When the root split does not already exhibit a gap

If every free part is in the hub, each projection supplied by the
conjunction forces a matching port in the opened disjunction.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c d i j : Addr} {b : Bool}
  {X : Linking Γ} {Y : Linking Δ} {D : Finset Addr}

def Held (X : Linking Γ) (c d : Addr) : Prop :=
  ∀ M, Inside (· ≠ d) X M → Free X {c} M → ∃ N, Off (· ≠ d) X N ∧ M ⊆ N

lemma held_of_no_gap (m : c ∈ D) (h : ¬ GapAt X D) : Held X c d := by
  intro M _ f
  exact ⟨X.hub,fun _ k _ _ r => X.lifts_hub k r,
    (f.mono (Finset.singleton_subset_iff.mpr m)).sub.trans (not_not.mp h)⟩

lemma held_back {R : X.ι → Y.ι → Prop} (p : c ∈ D) (a : ¬ GapAt Y D)
    (h : Transfer (· ≠ d) X Y R) : Held X c d := by
  intro M i f
  obtain ⟨_,k⟩ := h.forward i f
  have sub := (k.mono (Finset.singleton_subset_iff.mpr p)).sub.trans (not_not.mp a)
  refine ⟨_,h.pull (N:=Y.hub) (fun _ m _ _ r => Y.lifts_hub m r),?_⟩
  intro v t
  obtain ⟨j,w⟩ := h.total v (fun b => i (v,b) t)
  exact ⟨j,sub ⟨v,t,w⟩,w⟩

lemma Supplies.hit (p : Supplies X i) : X.Reaches Set.univ i := by
  obtain ⟨_,_,u,_,e⟩ := p
  exact ⟨u,trivial,e⟩

lemma opens_left (f : Plant Γ Ω c c false A B) (g : Plant Δ Ω j c true A B)
    (e : c ≠ d) (n : Δ d = none) (p : Supplies Y j)
    (a : Held (X.conjoin Y f g) c d) : X.Reaches Set.univ c := by
  obtain ⟨J,l,t,m,r⟩ := p
  obtain ⟨N,o,w⟩ := a (Sum.inr '' J) (by
    rintro ⟨_,s⟩ ⟨k,_,rfl⟩
    exact plant_away g e n (X:=Y) (k,s)) (planted_free g l _ (fun _ _ z => z) (fun _ => rfl))
  obtain ⟨u,_,k⟩ := (reach_iff f g o e).mpr ⟨t,w ⟨_,m,rfl⟩,r⟩
  exact ⟨u,trivial,k⟩

lemma opens_right (f : Plant Γ Ω i c false A B) (g : Plant Δ Ω c c true A B)
    (e : c ≠ d) (n : Γ d = none) (p : Supplies X i)
    (a : Held (X.conjoin Y f g) c d) : Y.Reaches Set.univ c := by
  obtain ⟨J,l,t,m,r⟩ := p
  obtain ⟨N,o,w⟩ := a (Sum.inl '' J) (by
    rintro ⟨_,s⟩ ⟨k,_,rfl⟩
    exact plant_away f e n (X:=X) (k,s)) (planted_free f l _ (fun _ _ z => z) (fun _ => rfl))
  obtain ⟨u,_,k⟩ := (reach_iff f g o e).mp ⟨t,w ⟨_,m,rfl⟩,r⟩
  exact ⟨u,trivial,k⟩

lemma from_left (f : Plant Γ Ω c c false A B) (g : Plant Δ Ω j c true A B)
    (e : d ≠ c) (n : Δ d = none)
    (a : (X.conjoin Y f g).Reaches Set.univ d) : X.Reaches Set.univ d := by
  obtain ⟨⟨k|k,b⟩,_,w⟩ := a
  · exact ⟨(k,b),trivial,plant_was e w⟩
  · have z : (Y.loc (k,b)).1 = d := plant_was e w
    exact ((Y.leaf (k,b)).live (z.symm ▸ n)).elim

lemma from_right (f : Plant Γ Ω i c false A B) (g : Plant Δ Ω c c true A B)
    (e : d ≠ c) (n : Γ d = none)
    (a : (X.conjoin Y f g).Reaches Set.univ d) : Y.Reaches Set.univ d := by
  obtain ⟨⟨k|k,b⟩,_,w⟩ := a
  · have z : (X.loc (k,b)).1 = d := plant_was e w
    exact ((X.leaf (k,b)).live (z.symm ▸ n)).elim
  · exact ⟨(k,b),trivial,plant_was e w⟩

/-- Occupied even after deleting every couple touching the opposite branch. -/
def Occupied (X : Linking Γ) (c : Addr) : Prop :=
  ∀ q, ∃ u : Token X.ι, Under c q (X.loc u) ∧ u.1 ∈ X.avoids c (!q)

lemma Occupied.hit (a : Occupied X c) (h : Γ c = some (conj A B)) (q : Bool) :
    ∃ u, ((X.project h q).loc u).1 = c := by
  obtain ⟨u,w,m⟩ := a q
  exact ⟨(⟨u.1,m⟩,u.2),(strip_root _ _).trans w.1⟩

lemma occupied (f : Plant Γ Ω i c false A B) (g : Plant Δ Ω j c true A B)
    (x : X.Reaches Set.univ i) (y : Y.Reaches Set.univ j) : Occupied (X.conjoin Y f g) c := by
  rintro (_|_)
  · obtain ⟨u,_,p⟩ := x
    exact ⟨(.inl u.1,u.2),(plant_side f (X.leaf u)).mpr ⟨p,rfl⟩,
      fun t r => Bool.false_ne_true ((plant_side f (X.leaf (u.1,t))).mp r).2⟩
  · obtain ⟨u,_,p⟩ := y
    exact ⟨(.inr u.1,u.2),(plant_side g (Y.leaf u)).mpr ⟨p,rfl⟩,
      fun t r => (Ne.symm Bool.false_ne_true) ((plant_side g (Y.leaf (u.1,t))).mp r).2⟩

lemma occupied_left (f : Plant Γ Ω d d false A B) (g : Plant Δ Ω j d true A B)
    (e : d ≠ c) (a : Occupied X c) : Occupied (X.conjoin Y f g) c := by
  intro q
  obtain ⟨u,w,m⟩ := a q
  refine ⟨(.inl u.1,u.2),plant_keep (b:=false) e w,fun t r => m t ?_⟩
  change Under c (!q) (plant d d false (X.loc (u.1,t))) at r
  rwa [plant_off (show (X.loc (u.1,t)).1 ≠ d from
    fun z => e (by simpa [plant,z] using r.1))] at r

lemma occupied_right (f : Plant Γ Ω i d false A B) (g : Plant Δ Ω d d true A B)
    (e : d ≠ c) (a : Occupied Y c) : Occupied (X.conjoin Y f g) c := by
  intro q
  obtain ⟨u,w,m⟩ := a q
  refine ⟨(.inr u.1,u.2),plant_keep (b:=true) e w,fun t r => m t ?_⟩
  change Under c (!q) (plant d d true (Y.loc (u.1,t))) at r
  rwa [plant_off (show (Y.loc (u.1,t)).1 ≠ d from
    fun z => e (by simpa [plant,z] using r.1))] at r

end PWS.LKStar.G12.Outer
