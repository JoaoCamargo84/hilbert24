import ProofsWithoutSyntax.LKStarG6Recover

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (Site FG Edge Record)

variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

abbrev Annals (Γ : ASeq) := PWS.CombinatorialProof (Weak.target Γ) Site.label

def row (m : V → Site Γ) (z : Addr) (v : V) (s : Path) : Prop :=
  (m v).z = z ∧ (m v).path = s

@[simp] lemma hit_row {m : V → Site Γ} {x : V} : x ∈ hit (row m z) ↔ (m x).z = z :=
  ⟨fun ⟨_,a,_⟩ => a,fun a => ⟨_,a,rfl⟩⟩

/-- The graph criterion on an arbitrary Annals proof. -/
def JoinOK (X : Annals Γ) : Prop :=
  ∀ z A, Γ z = some A → Test X.C A (row X.h z)

/-- Only whole roots have to be hit, never all their individual leaves. -/
def Covers (X : Annals Γ) : Prop :=
  ∀ z, Γ z ≠ none → ∃ v, (X.h v).z = z

variable {X Y : Annals Γ}

lemma joinOK_of_iso (e : X.toData.Iso Y.toData) (t : JoinOK X) : JoinOK Y := by
  obtain ⟨f,a,_,c⟩ := e
  let g : X.W ≃ Y.W := f
  have ce (x : X.W) : Y.h (g x) = X.h x := c x
  intro z A m
  exact (t z A m).map g a (fun x s => by simp only [row,ce])

lemma covers_of_iso (e : X.toData.Iso Y.toData) (t : Covers X) : Covers Y := by
  obtain ⟨f,_,_,c⟩ := e
  let g : X.W ≃ Y.W := f
  have ce (x : X.W) : Y.h (g x) = X.h x := c x
  intro z m
  obtain ⟨x,a⟩ := t z m
  exact ⟨g x,(congrArg Site.z (ce x)).trans a⟩

lemma label_ne_one (a : Site Γ) : a.label ≠ .one := by
  suffices ∀ (A : Formula) (x : (FG A).V), (FG A).label x ≠ .one from this a.A a.v
  intro A
  induction A with
  | lit a b => cases b <;> intro x e <;> cases e
  | conj A B i j | disj A B i j =>
    rintro (x|x)
    · exact i x
    · exact j x

/-- A unit-free Annals proof can be indexed by two signed tokens per
colour, with the literal name recovered from either member. -/
structure Signing (X : Annals Γ) (ι : Type) where
  name : ι → ℕ
  e : Token ι ≃ X.W
  label : ∀ u, (X.h (e u)).label = litLabel name u
  colour : ∀ u v, X.colouring.r (e u) (e v) ↔ u.1 = v.1

theorem signing (X : Annals Γ) : Nonempty (Signing X (Quotient X.colouring)) := by
  classical
  let I := Quotient X.colouring
  let q : X.W → I := Quotient.mk X.colouring
  have classes (i : I) : ∃ (a : ℕ) (p n : X.W),
      (∀ x, q x = i ↔ x = p ∨ x = n) ∧
      (X.h p).label = .pos a ∧ (X.h n).label = .neg a := by
    obtain ⟨w,rfl⟩ := Quotient.exists_rep i
    rcases X.axiomatic w with ⟨x,_,l⟩|⟨p,n,_,m,a,r⟩
    · exact (label_ne_one _ l).elim
    have eq (x) : q x = q w ↔ x = p ∨ x = n := by
      have k : q w = q x ↔ x ∈ colourClass X.colouring w := Quotient.eq
      rw [eq_comm,k,m]
      exact Iff.rfl
    rcases r with d|d
    · exact ⟨a,p,n,eq,d⟩
    · exact ⟨a,n,p,fun x => (eq x).trans or_comm,d.symm⟩
  choose a p n all labels using classes
  let f : Token I → X.W := fun u => if u.2 then n u.1 else p u.1
  have key (u) : q (f u) = u.1 := by
    apply (all _ _).mpr
    unfold f
    split <;> simp
  have sign (u) : (X.h (f u)).label = litLabel a u := by
    rcases u with ⟨i,_|_⟩
    · exact (labels i).1
    · exact (labels i).2
  have i : Function.Injective f := by
    intro u v eq
    have l := (sign u).symm.trans ((congrArg (fun w => (X.h w).label) eq).trans (sign v))
    apply Prod.ext ((key u).symm.trans ((congrArg q eq).trans (key v)))
    unfold litLabel at l
    cases hu : u.2 <;> cases hv : v.2 <;> simp [hu,hv] at l ⊢
  have s : Function.Surjective f := by
    intro x
    rcases (all (q x) x).mp rfl with h|h
    · exact ⟨(q x,false),h.symm⟩
    · exact ⟨(q x,true),h.symm⟩
  refine ⟨a,Equiv.ofBijective f ⟨i,s⟩,sign,?_⟩
  intro u v
  change X.colouring.r (f u) (f v) ↔ _
  rw [← show q (f u) = q (f v) ↔ X.colouring.r (f u) (f v) from Quotient.eq,key,key]

namespace Signing

variable (d : Signing X ι)

def C : SimpleGraph (Token ι) where
  Adj x y := X.C.Adj (d.e x) (d.e y)
  symm := ⟨fun _ _ r => r.symm⟩
  loopless := ⟨fun _ => X.C.irrefl⟩
def tips : Token ι → Site Γ := X.h ∘ d.e

theorem nice : Weak.NiceGraph d.C (wireColour ι) :=
  Weak.nice_reindex d.e.symm (fun x y => by
    change _ ↔ X.C.Adj (d.e (d.e.symm x)) (d.e (d.e.symm y))
    simp) (fun x y => by
      change X.colouring.r x y ↔ (d.e.symm x).1 = (d.e.symm y).1
      simpa only [Equiv.apply_symm_apply] using d.colour (d.e.symm x) (d.e.symm y))
    ⟨X.isCograph,X.isColouring,X.isNice⟩

lemma hom {x y} (e : d.C.Adj x y) :
    (Weak.target Γ).Adj (d.tips x) (d.tips y) := X.isSkewFibration.1 e

lemma rows (m : Γ z = some A) : Rows d.name d.C (row d.tips z) A := by
  refine ⟨fun u s t a b => a.2.symm.trans b.2,?_,?_⟩
  · intro u s p
    have eq : (d.tips u).A = A := Option.some.inj
      ((d.tips u).live.symm.trans (by rw [p.1,m]))
    subst A
    exact ⟨(d.tips u).v,p.2,d.label u⟩
  · intro u v a b p q e
    have l : d.tips u = ⟨z,A,m,a⟩ := Site.unique p.1 p.2
    have r : d.tips v = ⟨z,A,m,b⟩ := Site.unique q.1 q.2
    have k := d.hom e
    rw [l,r] at k
    exact Weak.target_here.mp k

lemma test (t : JoinOK X) (m : Γ z = some A) : Test d.C A (row d.tips z) :=
  (t z A m).map d.e.symm
    (fun u v => by
      change _ ↔ X.C.Adj (d.e (d.e.symm u)) (d.e (d.e.symm v))
      simp)
    (fun u s => by simp [row,tips])

end Signing

end PWS.LKStar.Image
