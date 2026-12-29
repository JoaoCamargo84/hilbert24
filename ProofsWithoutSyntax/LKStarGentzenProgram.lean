import ProofsWithoutSyntax.LKStarGentzenSingle

/-! Completed phases inside actual cut contexts. Two disjoint subtrees
can run in any shuffle of their respective phase orders. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Gentzen

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Perm (Addr ASeq Val)
open Compound Cell

open Weak.Full (FPT FProves FGood)


namespace Schedule

variable {E : Type} {e d : E} {es fs l : List E}
  {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
  {x y z : Term E Γ} {p q : Term E Δ}

inductive Act {E : Type} (e : E) : {Γ : ASeq} → Term E Γ → Term E Γ → Prop
  | here {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
      {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω}
      {p : Paper Γ} {q : Paper Δ} {r : Paper Ω} :
      Elim f p q r → Act e (.cut e f o (.leaf p) (.leaf q)) (.leaf r)
  | left {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
      {d : E} {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω}
      {x y : Term E Γ} {p : Term E Δ} :
      Act e x y → Act e (.cut d f o x p) (.cut d f o y p)
  | right {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
      {d : E} {f : Frame Γ Δ Ω i j A} {o : Perm.Incomp Ω}
      {p : Term E Γ} {x y : Term E Δ} :
      Act e x y → Act e (.cut d f o p x) (.cut d f o p y)

theorem Act.directed (h : Act e x y) : Directed x y := by
  induction h with
  | here k => exact k.expands _ _
  | left _ i => exact i.left _ _ _ _
  | right _ i => exact i.right _ _ _ _

theorem Act.count (h : Act e x y) : y.cuts + 1 = x.cuts := by
  induction h with
  | here => rfl
  | left _ i | right _ i => simp only [Term.cuts]; omega

inductive Program {E : Type} {Γ : ASeq} : Term E Γ → List E → Term E Γ → Prop
  | nil {x : Term E Γ} : Program x [] x
  | cons {x y z : Term E Γ} {e : E} {l : List E} :
      Act e x y → Program y l z → Program x (e::l) z

lemma Program.only (h : Program x [e] y) : Act e x y := by
  cases h with
  | cons a b => cases b; exact a

lemma Program.append (h : Program x es y) (g : Program y fs z) : Program x (es ++ fs) z := by
  induction h with
  | nil => exact g
  | cons a _ i => exact .cons a (i g)

lemma Program.left (d : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω) (p : Term E Δ)
    (h : Program x es y) : Program (.cut d f o x p) es (.cut d f o y p) := by
  induction h with
  | nil => exact .nil
  | cons a _ i => exact .cons (.left a) i

lemma Program.right (d : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω) (x : Term E Γ)
    (h : Program p es q) : Program (.cut d f o x p) es (.cut d f o x q) := by
  induction h with
  | nil => exact .nil
  | cons a _ i => exact .cons (.right a) i

inductive Interleave {E : Type} : List E → List E → List E → Prop
  | nil : Interleave [] [] []
  | left {a b c : List E} (e : E) : Interleave a b c → Interleave (e::a) b (e::c)
  | right {a b c : List E} (e : E) : Interleave a b c → Interleave a (e::b) (e::c)

theorem interleave (d : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (k : Interleave es fs l) (h : Program x es y) (g : Program p fs q) :
    Program (.cut d f o x p) l (.cut d f o y q) := by
  induction k generalizing x p with
  | nil => cases h; cases g; exact .nil
  | left _ _ i =>
    cases h with
    | cons a b => exact .cons (.left a) (i b g)
  | right _ _ i =>
    cases g with
    | cons a b => exact .cons (.right a) (i h b)

theorem Program.travel (h : Program x es y) : Travel x y := by
  induction h with
  | nil => exact .refl
  | cons k _ i => exact k.directed.travel.trans i

theorem Program.count (h : Program x es y) : y.cuts + es.length = x.cuts := by
  induction h with
  | nil => rfl
  | cons k _ i => rw [List.length_cons,← Nat.add_assoc,i,k.count]

theorem termination (E : Type) (Γ : ASeq) :
    WellFounded (fun y x : Term E Γ => ∃ e, Act e x y) :=
  (measure (fun t : Term E Γ => t.cuts)).wf.mono fun _ _ ⟨_,h⟩ =>
    show Term.cuts _ < Term.cuts _ from h.count ▸ Nat.lt_succ_self _

end Schedule

end PWS.LKStar.Gentzen
