import ProofsWithoutSyntax.LKStarUnitEGentzenSteps
import ProofsWithoutSyntax.LKStarUnitEGentzenCount

/-! The one directed rule which LK*W needs in addition. Two truth axioms
joined by Mix and contraction become one truth axiom. Full LK keeps both. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Gentzen (Shuffle)

variable {L M : Seq} {p q a b : Code} {C : Code → Code} {w : List Bool}

inductive Trim : Seq → Code → Code → Prop
  | idem : Trim [top] (.ctr (.mix 1 .one .one)) .one
  | under {L M : Seq} {p q : Code} {C : Code → Code} :
      Shell L M C → Trim L p q → Trim M (C p) (C q)

theorem Trim.typed (h : Trim L a b) : LK a L ∧ LK b L := by
  induction h with
  | idem => exact ⟨.ctr (Judges.mix (l:=[top]) (m:=[top]) .one .one),.one⟩
  | under c _ i => exact ⟨c.typed i.1,c.typed i.2⟩

/-! ## No garbage is created or removed -/

lemma light_ex {s : Shuffle} (h : Light (.ex s p) M w) :
    ∃ l u, M = s.act l ∧ w = s.act u ∧ Light p l u := by
  cases h with | ex _ h => exact ⟨_,_,rfl,rfl,h⟩

lemma light_mix {n : ℕ} (h : Light (.mix n p q) M w) :
    ∃ l m u v, M = l ++ m ∧ w = u ++ v ∧ n = l.length ∧ Light p l u ∧ Light q m v := by
  cases h with | mix h g => exact ⟨_,_,_,_,rfl,rfl,rfl,h,g⟩

lemma light_tensor {n : ℕ} (h : Light (.tensor n p q) M w) :
    ∃ A B l m u v, M = conj A B :: (l ++ m) ∧ w = true :: (u ++ v) ∧ n = l.length ∧
      Light p (A::l) (true::u) ∧ Light q (B::m) (true::v) := by
  cases h with | tensor h g => exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,h,g⟩

lemma act_inj {α : Type} (s : Shuffle) {l m : List α} (h : s.act l = s.act m) : l = m := by
  have := congrArg s.rev.act h
  simpa using this

lemma Shell.light (c : Shell L M C) (h : ∀ w, Light p L w → Light q L w)
    (g : Light (C p) M w) : Light (C q) M w := by
  cases c with
  | ex s =>
    obtain ⟨l,u,e,rfl,k⟩ := light_ex g
    obtain rfl := act_inj s e
    exact .ex s (h _ k)
  | wk A => cases g with | wk _ k => exact .wk A (h _ k)
  | par => cases g with | par k => exact .par (h _ k)
  | ctr => cases g with | ctr k => exact .ctr (h _ k)
  | mixL =>
    obtain ⟨l,m,u,v,e,rfl,n,k,r⟩ := light_mix g
    obtain ⟨rfl,rfl⟩ := List.append_inj e n
    exact .mix (h _ k) r
  | mixR =>
    obtain ⟨l,m,u,v,e,rfl,n,k,r⟩ := light_mix g
    obtain ⟨rfl,rfl⟩ := List.append_inj e n
    exact .mix k (h _ r)
  | tensorL =>
    obtain ⟨A,B,l,m,u,v,e,rfl,n,k,r⟩ := light_tensor g
    obtain ⟨e,f⟩ := List.cons.inj e
    cases e
    obtain ⟨rfl,rfl⟩ := List.append_inj f n
    exact .tensor (h _ k) r
  | tensorR =>
    obtain ⟨A,B,l,m,u,v,e,rfl,n,k,r⟩ := light_tensor g
    obtain ⟨e,f⟩ := List.cons.inj e
    cases e
    obtain ⟨rfl,rfl⟩ := List.append_inj f n
    exact .tensor k (h _ r)
  | cutL | cutR => cases g

lemma light_idem : Light (.ctr (.mix 1 .one .one)) [top] w ↔ Light .one [top] w := by
  constructor
  · intro h
    cases h with
    | ctr h =>
      obtain ⟨l,m,u,v,e,f,_,h,g⟩ := light_mix h
      cases h
      cases g
      simp only [List.singleton_append,List.cons.injEq] at e f
      obtain ⟨rfl,rfl,rfl⟩ := f
      exact .one
  · intro h
    cases h
    exact Light.ctr (a:=true) (b:=true) (.mix .one .one)

theorem Trim.light (h : Trim L a b) : ∀ w, Light a L w ↔ Light b L w := by
  induction h with
  | idem => exact fun _ => light_idem
  | under c _ i =>
    exact fun w => ⟨c.light fun w => (i w).mp,c.light fun w => (i w).mpr⟩

/-- A clean proof stays clean, with the same live conclusions. -/
theorem Trim.clean (h : Trim L a b) : Clean a L ↔ Clean b L := exists_congr h.light

/-! ## The measure -/

/-- Truth axioms, also those in discarded branches. -/
def Code.truths : Code → ℕ
  | .one => 1
  | .ax _ => 0
  | .ex _ p | .wk _ p | .par p | .ctr p => p.truths
  | .tensor _ p q | .mix _ p q | .cut _ p q => p.truths + q.truths

theorem Trim.truths (h : Trim L a b) : a.truths = b.truths + 1 := by
  induction h with
  | idem => rfl
  | under c _ i => cases c <;> simp only [Code.truths,i] <;> omega

/-- Merging does not touch a cut. -/
theorem Trim.cuts (h : Trim L a b) : a.cuts = b.cuts := by
  induction h with
  | idem => rfl
  | under c _ i => cases c <;> simp only [Code.cuts,i]

end PWS.LKStar.Units.Structural.Gentzen
