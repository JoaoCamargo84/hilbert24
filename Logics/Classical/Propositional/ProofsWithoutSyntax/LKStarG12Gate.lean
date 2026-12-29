import ProofsWithoutSyntax.LKStarG12Supply

/-!
# The two possible orders of the children

The disjunctive side is on the left for an or-and step and on the
right for an and-or step. The active child can be planted first or last.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c d i j : Addr} {b q : Bool}
  {X : Linking Γ} {Y : Linking Δ} {Z : Linking Ω}

lemma plant_keep {l : Loc} (e : d ≠ c) (a : Under c q l) : Under c q (plant d d b l) := by
  rw [plant_off (show l.1 ≠ d from fun h => e (h.symm.trans a.1))]
  exact a

lemma plant_was {l : Loc} (e : d ≠ c) (a : (plant i c b l).1 = d) : l.1 = d := by
  by_cases f : l.1 = i
  · simp [plant,f] at a
    exact (e a.symm).elim
  · rwa [plant_off f] at a

lemma active_left (f : Plant Γ Ω c c false A B) (g : Plant Δ Ω j c true A B)
    (e : d ≠ c) (n : Δ d = none) (h : ∀ z, z ≠ c → Ω z = Γ z)
    (a : Demand X c d (Away X c)) :
    Demand (X.conjoin Y f g) c d ((X.conjoin Y f g).avoids c false) := by
  intro N l t r
  have u := transfer_left X Y f g (P:=(· ≠ c)) (fun k => k rfl) h
  apply a (u.pull l)
  · rintro k ⟨_,m,rfl⟩ b v
    exact t m b ((plant_side f (X.leaf (k,b))).mpr ⟨v,rfl⟩)
  · obtain ⟨⟨k|k,b⟩,m,w⟩ := r
    · exact ⟨(k,b),⟨_,m,rfl⟩,plant_was e w⟩
    · have z : (Y.loc (k,b)).1 = d := plant_was e w
      exact ((Y.leaf (k,b)).live (z.symm ▸ n)).elim

lemma active_right (f : Plant Γ Ω i c false A B) (g : Plant Δ Ω c c true A B)
    (e : d ≠ c) (n : Γ d = none) (h : ∀ z, z ≠ c → Ω z = Δ z)
    (a : Demand Y c d (Away Y c)) :
    Demand (X.conjoin Y f g) c d ((X.conjoin Y f g).avoids c true) := by
  intro N l t r
  have u := transfer_right X Y f g (P:=(· ≠ c)) (fun k => k rfl) h
  apply a (u.pull l)
  · rintro k ⟨_,m,rfl⟩ b v
    exact t m b ((plant_side g (Y.leaf (k,b))).mpr ⟨v,rfl⟩)
  · obtain ⟨⟨k|k,b⟩,m,w⟩ := r
    · have z : (X.loc (k,b)).1 = d := plant_was e w
      exact ((X.leaf (k,b)).live (z.symm ▸ n)).elim
    · exact ⟨(k,b),⟨_,m,rfl⟩,plant_was e w⟩

lemma last_left (f : Plant Γ Ω c c false A B) (g : Plant Δ Ω j c true A B)
    (h : ∀ z, z ≠ c → Ω z = Γ z) (a : Stock X c d (Away X c)) :
    Stock (X.conjoin Y f g) c d ((X.conjoin Y f g).avoids c false) := by
  refine a.transfer (transfer_left X Y f g (fun k => k rfl) h) ?_
  rintro i _ rfl m b v
  exact m b ((plant_side f (X.leaf (i,b))).mpr ⟨v,rfl⟩)

lemma last_right (f : Plant Γ Ω i c false A B) (g : Plant Δ Ω c c true A B)
    (h : ∀ z, z ≠ c → Ω z = Δ z) (a : Stock Y c d (Away Y c)) :
    Stock (X.conjoin Y f g) c d ((X.conjoin Y f g).avoids c true) := by
  refine a.transfer (transfer_right X Y f g (fun k => k rfl) h) ?_
  rintro i _ rfl m b v
  exact m b ((plant_side g (Y.leaf (i,b))).mpr ⟨v,rfl⟩)

lemma stock_low_right (f : Plant Γ Ω d d false A B) (g : Plant Δ Ω j d true A B)
    (e : d ≠ c) (n : Δ c = none) (a : Demand X c d (Away X c)) (p : Supplies Y j) :
    Stock (X.conjoin Y f g) c d (Away (X.conjoin Y f g) c) := by
  refine stock_right f g e n a p ?_
  intro k m t u
  apply m t
  change (plant d d false (X.loc (k,t))).1 = c
  rwa [plant_off (show (X.loc (k,t)).1 ≠ d from fun h => e (h.symm.trans u))]

lemma stock_low_left (f : Plant Γ Ω i d false A B) (g : Plant Δ Ω d d true A B)
    (e : d ≠ c) (n : Γ c = none) (a : Demand Y c d (Away Y c)) (p : Supplies X i) :
    Stock (X.conjoin Y f g) c d (Away (X.conjoin Y f g) c) := by
  refine stock_left f g e n a p ?_
  intro k m t u
  apply m t
  change (plant d d true (Y.loc (k,t))).1 = c
  rwa [plant_off (show (Y.loc (k,t)).1 ≠ d from fun h => e (h.symm.trans u))]

lemma stock_high_right (f : Plant Γ Ω d d false A B) (g : Plant Δ Ω j d true A B)
    (e : d ≠ c) (n : Δ c = none) (a : Demand X c d (X.avoids c false)) (p : Supplies Y j) :
    Stock (X.conjoin Y f g) c d ((X.conjoin Y f g).avoids c false) :=
  stock_right f g e n a p (fun _ m t u => m t (plant_keep (b:=false) e u))

lemma stock_high_left (f : Plant Γ Ω i d false A B) (g : Plant Δ Ω d d true A B)
    (e : d ≠ c) (n : Γ c = none) (a : Demand Y c d (Y.avoids c true)) (p : Supplies X i) :
    Stock (X.conjoin Y f g) c d ((X.conjoin Y f g).avoids c true) :=
  stock_left f g e n a p (fun _ m t u => m t (plant_keep (b:=true) e u))

end PWS.LKStar.G12.Outer
