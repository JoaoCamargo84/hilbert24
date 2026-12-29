import ProofsWithoutSyntax.LKStarUnitEGentzenSettle

/-! Completed phases inside actual cut contexts. Two disjoint subtrees
can run in any shuffle of their respective phase orders. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)

namespace Schedule

variable {E : Type} {e d : E} {es fs l : List E}
  {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {x y z : Term E Γ} {p q : Term E Δ} {w : Bool}

/-- Eliminate one named cut whose premises are ordinary proofs. The bit w
chooses full LK or LK*W. -/
inductive Act {E : Type} (w : Bool) (e : E) : {Γ : ASeq} → Term E Γ → Term E Γ → Prop
  | here {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
      {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω}
      {p : Paper Γ} {q : Paper Δ} {r : Paper Ω} :
      Outcome w f p q r → Act w e (.cut e f o (.leaf p) (.leaf q)) (.leaf r)
  | left {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
      {d : E} {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω}
      {x y : Term E Γ} {p : Term E Δ} :
      Act w e x y → Act w e (.cut d f o x p) (.cut d f o y p)
  | right {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
      {d : E} {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω}
      {p : Term E Γ} {x y : Term E Δ} :
      Act w e x y → Act w e (.cut d f o p x) (.cut d f o p y)

theorem Act.directed (h : Act w e x y) : Directed w x y := by
  induction h with
  | here k => exact k.expands _ _
  | left _ i => exact i.left _ _ _ _
  | right _ i => exact i.right _ _ _ _

theorem Act.count (h : Act w e x y) : y.cuts + 1 = x.cuts := by
  induction h with
  | here => rfl
  | left _ i | right _ i => simp only [Term.cuts]; omega

inductive Program {E : Type} (w : Bool) {Γ : ASeq} : Term E Γ → List E → Term E Γ → Prop
  | nil {x : Term E Γ} : Program w x [] x
  | cons {x y z : Term E Γ} {e : E} {l : List E} :
      Act w e x y → Program w y l z → Program w x (e::l) z

lemma Program.only (h : Program w x [e] y) : Act w e x y := by
  cases h with
  | cons a b => cases b; exact a

lemma Program.append (h : Program w x es y) (g : Program w y fs z) : Program w x (es ++ fs) z := by
  induction h with
  | nil => exact g
  | cons a _ i => exact .cons a (i g)

lemma Program.left (d : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω) (p : Term E Δ)
    (h : Program w x es y) : Program w (.cut d f o x p) es (.cut d f o y p) := by
  induction h with
  | nil => exact .nil
  | cons a _ i => exact .cons (.left a) i

lemma Program.right (d : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω) (x : Term E Γ)
    (h : Program w p es q) : Program w (.cut d f o x p) es (.cut d f o x q) := by
  induction h with
  | nil => exact .nil
  | cons a _ i => exact .cons (.right a) i

inductive Interleave {E : Type} : List E → List E → List E → Prop
  | nil : Interleave [] [] []
  | left {a b c : List E} (e : E) : Interleave a b c → Interleave (e::a) b (e::c)
  | right {a b c : List E} (e : E) : Interleave a b c → Interleave a (e::b) (e::c)

theorem interleave (d : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (k : Interleave es fs l) (h : Program w x es y) (g : Program w p fs q) :
    Program w (.cut d f o x p) l (.cut d f o y q) := by
  induction k generalizing x p with
  | nil => cases h; cases g; exact .nil
  | left _ _ i =>
    cases h with
    | cons a b => exact .cons (.left a) (i b g)
  | right _ _ i =>
    cases g with
    | cons a b => exact .cons (.right a) (i h b)

theorem Program.travel (h : Program w x es y) : Travel w x y := by
  induction h with
  | nil => exact .refl
  | cons k _ i => exact k.directed.travel.trans i

theorem Program.count (h : Program w x es y) : y.cuts + es.length = x.cuts := by
  induction h with
  | nil => rfl
  | cons k _ i => rw [List.length_cons,← Nat.add_assoc,i,k.count]

theorem termination (w : Bool) (E : Type) (Γ : ASeq) :
    WellFounded (fun y x : Term E Γ => ∃ e, Act w e x y) :=
  (measure (fun t : Term E Γ => t.cuts)).wf.mono fun _ _ ⟨_,h⟩ =>
    show Term.cuts _ < Term.cuts _ from h.count ▸ Nat.lt_succ_self _

end Schedule

end PWS.LKStar.Units.Structural.Gentzen
