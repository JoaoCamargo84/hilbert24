import ProofsWithoutSyntax.LKStarUnitImageSite

/-! G7c. A coordinate for every actual vertex of an arbitrary Annals proof. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit hit_recs recs Represents Legal localJoins Piece)
open Weak (Edge Record)

variable {ι : Type} {Γ : ASeq} {X Y : Annals Γ} {z : Addr} {A : Formula}
  {N : NetAt ι} {a : Val ι} {u v : Token ι} {s : Path}


/-- This is a bijection onto the live endpoints. The unused sign of
a singleton is absent from the range. -/
structure Signing (X : Annals Γ) (ι : Type) where
  name : ι → Option ℕ
  e : X.W ↪ Token ι
  live : ∀ u, u ∈ Set.range e ↔ hasEnd (name u.1) u.2
  label : ∀ x, (X.h x).label = unitLabel name (e x)
  colour : ∀ x y, X.colouring.r x y ↔ (e x).1 = (e y).1

def neg : Atom ℕ → Bool
  | .neg _ => true
  | _ => false

def variableOf : Atom ℕ → Option ℕ
  | .neg n | .pos n => some n
  | _ => none

theorem signing (X : Annals Γ) : Nonempty (Signing X (Quotient X.colouring)) := by
  classical
  let I := Quotient X.colouring
  let q : X.W → I := Quotient.mk X.colouring
  let label := fun x => (X.h x).label
  have classes (i : I) : ∃ a : Option ℕ,
      (∀ x, q x = i → variableOf (label x) = a ∧ label x ≠ .zero) ∧
      (∀ b : Bool, hasEnd a b → ∃ x, q x = i ∧ neg (label x) = b) ∧
      (∀ x y, q x = i → q y = i → neg (label x) = neg (label y) → x = y) := by
    obtain ⟨w,rfl⟩ := Quotient.exists_rep i
    have k (x) : q x = q w ↔ x ∈ colourClass X.colouring w :=
      eq_comm.trans Quotient.eq
    rcases X.axiomatic w with ⟨x,m,l⟩|⟨p,n,_,m,a,r⟩
    · have h (y) : q y = q w ↔ y = x := by rw [k,m]; rfl
      change label x = .one at l
      refine ⟨none,?_,?_,?_⟩
      · intro y e
        rw [(h y).mp e,l]
        exact ⟨rfl,by decide⟩
      · rintro (_|_) b
        · exact ⟨x,(h x).mpr rfl,by rw [l]; rfl⟩
        · contradiction
      · exact fun u v c d _ => ((h u).mp c).trans ((h v).mp d).symm
    · have h (y) : q y = q w ↔ y = p ∨ y = n := by rw [k,m]; rfl
      have f : ∃ u v, (∀ y, q y = q w ↔ y = u ∨ y = v) ∧
          label u = .pos a ∧ label v = .neg a := by
        rcases r with b|b
        · exact ⟨p,n,h,b⟩
        · exact ⟨n,p,fun y => (h y).trans or_comm,b.symm⟩
      obtain ⟨u,v,g,l,t⟩ := f
      refine ⟨some a,?_,?_,?_⟩
      · intro y e
        rcases (g y).mp e with rfl|rfl <;> simp [l,t,variableOf]
      · rintro (_|_) _
        · exact ⟨u,(g _).mpr (.inl rfl),by rw [l]; rfl⟩
        · exact ⟨v,(g _).mpr (.inr rfl),by rw [t]; rfl⟩
      · intro x y c d
        rcases (g x).mp c with rfl|rfl <;> rcases (g y).mp d with rfl|rfl <;> simp [l,t,neg]
  choose name law using classes
  let e : X.W → Token I := fun x => (q x,neg (label x))
  have inj : Function.Injective e := by
    intro x y a
    exact (law (q x)).2.2 x y rfl (congrArg Prod.fst a.symm) (congrArg Prod.snd a)
  refine ⟨name,⟨e,inj⟩,?_,?_,fun _ _ => Quotient.eq.symm⟩
  · rintro ⟨i,b⟩
    constructor
    · rintro ⟨x,k⟩
      change (q x,neg (label x)) = (i,b) at k
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
      rw [← ((law _).1 x rfl).1]
      cases label x <;> rfl
    · intro l
      obtain ⟨x,p,s⟩ := (law i).2.1 b l
      exact ⟨x,Prod.ext p s⟩
  · intro x
    change label x = unitLabel name (q x,neg (label x))
    obtain ⟨a,b⟩ := (law _).1 x rfl
    simp only [unitLabel,← a]
    cases h : label x <;> first | rfl | exact (b h).elim

namespace Signing

variable (d : Signing X ι)

def C : SimpleGraph (Token ι) where
  Adj u v := ∃ x y, X.C.Adj x y ∧ d.e x = u ∧ d.e y = v
  symm := ⟨by rintro _ _ ⟨x,y,h,a,b⟩; exact ⟨y,x,h.symm,b,a⟩⟩
  loopless := ⟨by
    rintro _ ⟨x,y,h,rfl,m⟩
    obtain rfl := d.e.injective m
    exact X.C.irrefl h⟩

def rows (z : Addr) (u : Token ι) (s : Path) : Prop :=
  ∃ x, d.e x = u ∧ row X.h z x s

lemma row_iff (x : X.W) : d.rows z (d.e x) s ↔ row X.h z x s := by
  simp [rows]

lemma adj (x y : X.W) : d.C.Adj (d.e x) (d.e y) ↔ X.C.Adj x y := by
  change (∃ u v, X.C.Adj u v ∧ d.e u = d.e x ∧ d.e v = d.e y) ↔ _
  simp

lemma transfer (z : Addr) : Transfer X.C (row X.h z) d.C (d.rows z) d.e :=
  ⟨fun x y => (d.adj x y).symm,fun x _ => (d.row_iff x).symm,
    fun _ ⟨_,x,k,_⟩ => ⟨x,k⟩⟩

lemma representative (i : ι) : (i,false) ∈ Set.range d.e :=
  (d.live _).mpr (by simp [hasEnd])

include d in
lemma colourEquiv_exists : Nonempty (Quotient X.colouring ≃ ι) := by
  let g : Quotient X.colouring → ι :=
    Quotient.lift (fun x => (d.e x).1) (fun x y h => (d.colour x y).mp h)
  have e (x : X.W) : g (Quotient.mk X.colouring x) = (d.e x).1 := rfl
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩⟩
  · intro a b
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep b
    exact fun k => Quotient.sound ((d.colour x y).mpr k)
  · intro i
    obtain ⟨x,m⟩ := d.representative i
    exact ⟨_,(e x).trans (congrArg Prod.fst m)⟩

end Signing

end PWS.LKStar.Units.Image
