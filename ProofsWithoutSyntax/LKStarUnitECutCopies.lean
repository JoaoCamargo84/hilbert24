import ProofsWithoutSyntax.LKStarUnitECutIdentity
import ProofsWithoutSyntax.LKStarCutRows

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open Ports (flip)
open PWS.LKStar.Image (hit down Test localJoins hit_down)
open PWS.LKStar.Atomic (pull Copies)

/-! ## Independent copies in a unit occurrence

The G8a lemma on copied components mentions no formula. It applies to
graphs with singleton colours without change. -/

variable {W ι : Type} {H : SimpleGraph W} {A B : Formula} {name : ι → Option ℕ}
  {C : SimpleGraph (Token ι)} {D : Token ι → Path → Prop} {p : W → Token ι → Prop}

theorem copies_preserve (c : Copies C H D p) (r : Rows name C D A) (t : Test C (shape A) D) :
    Test H (shape A) (pull p D) ∧
      localJoins H (shape A) (pull p D) = localJoins C (shape A) D := by
  induction A generalizing D with
  | lit | top | bot => exact ⟨trivial,rfl⟩
  | disj A B l k =>
    change Table name C D (connect false (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at r
    obtain ⟨a,b⟩ := l (c.restrict false) r.left t.1
    obtain ⟨d,e⟩ := k (c.restrict true) r.right t.2
    exact ⟨⟨a,d⟩,congrArg₂ (· + ·) b e⟩
  | conj A B l k =>
    change Table name C D (connect true (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at r
    obtain ⟨a,b⟩ := l (c.restrict false) r.left t.2.1
    obtain ⟨d,e⟩ := k (c.restrict true) r.right t.2.2
    refine ⟨⟨c.join t.1,a,d⟩,congrArg₂ (· + ·) (c.count ?_) (congrArg₂ (· + ·) b e)⟩
    rintro x ⟨_|⟨i,s⟩,m⟩
    · exact (r.no_nil x m).elim
    obtain ⟨y,n,h⟩ := t.1.crosses i x ⟨s,m⟩
    exact ⟨y,hit_down n,h⟩

/-- One copy also keeps the test at the constant leaves. Only singleton
colours have to be copied at most once. -/
lemma copies_units (c : Copies C H D p) (r : Rows name C D A) (t : UnitsOK C A D)
    (inj : ∀ ⦃u v x⦄, name x.1 = none → p u x → p v x → u = v) :
    UnitsOK H A (pull p D) := by
  induction A generalizing D with
  | lit => trivial
  | bot =>
    rw [UnitsOK] at t ⊢
    intro u m
    obtain ⟨x,n,_⟩ := Copies.mem m
    exact t x n
  | top =>
    rw [UnitsOK] at t ⊢
    intro u m v n
    obtain ⟨x,a,b⟩ := Copies.mem m
    obtain ⟨y,d,e⟩ := Copies.mem n
    obtain rfl := t a d
    obtain ⟨s,k⟩ := a
    obtain ⟨_,_,l,_⟩ := r.typed k
    refine inj ?_ b e
    change (.one : Atom ℕ) = unitLabel name x at l
    cases g : name x.1 with
    | none => rfl
    | some a => cases f : x.2 <;> simp [unitLabel,g,f] at l
  | disj A B l k =>
    rw [UnitsOK] at t ⊢
    change Table name C D (connect false (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at r
    exact ⟨l (c.restrict false) r.left t.1,k (c.restrict true) r.right t.2⟩
  | conj A B l k =>
    rw [UnitsOK] at t ⊢
    change Table name C D (connect true (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at r
    intro u m
    obtain ⟨x,n,b⟩ := Copies.mem m
    let S := PWS.LKStar.Image.block C (hit D) x
    have cS : Copies C H (PWS.LKStar.Image.keepOn D S) p :=
      ⟨c.single,c.adj,fun _ m => c.onto ⟨m.choose,m.choose_spec.2⟩⟩
    obtain ⟨a,d⟩ := t x n
    have sub : ∀ ⦃v s⦄, PWS.LKStar.Image.keepOn (pull p D)
        (PWS.LKStar.Image.block H (hit (pull p D)) u) v s →
          pull p (PWS.LKStar.Image.keepOn D S) v s := by
      rintro v s ⟨g,y,e,q⟩
      exact ⟨y,e,c.back b e g,q⟩
    exact ⟨(l (cS.restrict false) (r.keep S).left a).mono (fun _ _ m => sub m),
      (k (cS.restrict true) (r.keep S).right d).mono (fun _ _ m => sub m)⟩

end PWS.LKStar.Units.Structural.Atomic
