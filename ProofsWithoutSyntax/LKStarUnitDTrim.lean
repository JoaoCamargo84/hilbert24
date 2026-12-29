import ProofsWithoutSyntax.LKStarUnitDBridge

/-! Restrict only the target sequent to the hit roots. Every source
vertex and every leaf path is kept. The final comparison is always
on the entire original addressed target. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (PT ASeq Addr)
open PWS.LKStar.Units.Structural.Weak (WPT WProves WGood)
open PWS.LKStar.Units.Image (Annals Site target target_here Signing Matches row
  JoinOK UnitOK Covers pairs singles shape UnitsOK)
open PWS.LKStar.Image (hit Test)
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable {ι κ : Type} {Γ Δ : ASeq} {X Y : Annals Γ} {t : PT} {p : WPT}
  {z : Addr} {A : Formula} {u v : Token ι} {s : Path}

def trimmed (X : Annals Γ) : ASeq :=
  fun z => if ∃ x, (X.h x).z = z then Γ z else none

lemma trimmed_sub (X : Annals Γ) (z : Addr) :
    trimmed X z = none ∨ trimmed X z = Γ z := by
  unfold trimmed
  split <;> simp

lemma trimmed_at (X : Annals Γ) (x : X.W) :
    trimmed X (X.h x).z = some (X.h x).A := by
  rw [trimmed,ite_eq_left (show ∃ y, (X.h y).z = (X.h x).z from ⟨_,rfl⟩)]
  exact (X.h x).live

lemma untrim {m : trimmed X z = some A} : Γ z = some A :=
  ((trimmed_sub X z).resolve_left (by simp [m])).symm.trans m

def up (X : Annals Γ) (v : Site (trimmed X)) : Site Γ :=
  ⟨v.z,v.A,untrim (m:=v.live),v.v⟩

lemma up_adj {a b : Site (trimmed X)} :
    (target Γ).Adj (up X a) (up X b) ↔ (target (trimmed X)).Adj a b := by
  constructor
  · obtain ⟨z,A,m,v⟩ := a
    obtain ⟨w,B,n,u⟩ := b
    intro k
    have eq : z = w := by
      suffices ∀ a b : Site Γ, (target Γ).Adj a b → a.z = b.z from this _ _ k
      rintro _ _ ⟨_,_⟩
      rfl
    subst w
    obtain rfl := Option.some.inj (m.symm.trans n)
    exact target_here.mpr (target_here.mp k)
  · rintro ⟨_,e⟩
    exact target_here.mpr e

def trim (X : Annals Γ) : Annals (trimmed X) where
  W := X.W
  C := X.C
  colouring := X.colouring
  h x := ⟨(X.h x).z,(X.h x).A,trimmed_at X x,(X.h x).v⟩
  isCograph := X.isCograph
  isColouring := X.isColouring
  isNice := X.isNice
  isSkewFibration := by
    refine ⟨fun _ _ e => up_adj.mp (X.isSkewFibration.1 e),?_⟩
    intro x b d
    obtain ⟨u,k,m⟩ := X.isSkewFibration.2 x (up X b) (up_adj.mpr d)
    exact ⟨u,k,fun e => m (up_adj.mpr e)⟩
  axiomatic := X.axiomatic

lemma trim_covers (X : Annals Γ) : Covers (trim X) := by
  intro z m
  by_contra h
  apply m
  exact ite_eq_right h

lemma trim_incomp (X : Annals Γ) (hi : Perm.Incomp Γ) : Perm.Incomp (trimmed X) := by
  have lift (z) (m : trimmed X z ≠ none) : Γ z ≠ none :=
    fun n => m (((trimmed_sub X z).resolve_left m).trans n)
  exact fun x y a b => hi x y (lift x a) (lift y b)

variable [pol : Policy]

theorem trim_criterion (X : Annals Γ) : Criterion (trim X) ↔ Criterion X := by
  have dead (z : Addr) (e : ¬ ∃ x, (X.h x).z = z) : ∀ u, u ∉ hit (row X.h z) :=
    fun u m => e ⟨u,(Units.Image.hit_row.mp m)⟩
  constructor
  · rintro ⟨j,k⟩
    constructor
    · intro z A m
      by_cases e : ∃ x, (X.h x).z = z
      · exact j _ _ (by rw [trimmed,ite_eq_left e,m])
      exact Test.empty (dead z e)
    intro a z A m
    by_cases e : ∃ x, (X.h x).z = z
    · exact k a _ _ (by rw [trimmed,ite_eq_left e,m])
    exact UnitsOK.empty (dead z e)
  exact fun h => ⟨fun _ _ m => h.1 _ _ (untrim (m:=m)),
    fun a _ _ m => h.2 a _ _ (untrim (m:=m))⟩

/-- A change of the proof of root membership does not affect a signing. -/
def signTrim (d : Signing X ι) : Signing (trim X) ι :=
  ⟨d.name,d.e,d.live,d.label,d.colour⟩
def signUp (d : Signing (trim X) ι) : Signing X ι :=
  ⟨d.name,d.e,d.live,d.label,d.colour⟩

lemma realizes_trim (t : PT) (X : Annals Γ) :
    Wide.Realizes t (trim X) ↔ Wide.Realizes t X := by
  constructor
  · rintro ⟨ι,d,f,r⟩
    exact ⟨ι,signUp d,f,r.records,r.edges⟩
  rintro ⟨ι,d,f,r⟩
  exact ⟨ι,signTrim d,f,r.records,r.edges⟩

end PWS.LKStar.Units.Structural.Image
