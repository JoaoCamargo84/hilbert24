import ProofsWithoutSyntax.LKStarG12Corners

/-!
# Closed families of independent input tests
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

abbrev Board := Marks → Spectrum

def ink (a i : ℕ) (b : Bool) := hit (Image.atom a b i)

def Marked (x : Slot) (w : Marks) := (x,true) :: w

def Unmarked (x : Slot) (w : Marks) := (x,false) :: w

def Top (K : Slot → Rows → Prop) (l : Rows) : Prop :=
  ∃ a r, l = a :: r ∧ K a r

def Two (K : Slot → Slot → Rows → Prop) (l : Rows) : Prop :=
  ∃ a b r, l = a :: b :: r ∧ K a b r

/-- Closure tests on the two ports. Members of W assert positivity
of pairs of independent windows. Closure is by inverse image under
ordinary unmarked structural operations. The marked conditions use
the opposite input labels at points and the two corner tests at
a tensor. We will quantify over *all* families satisfying these laws. -/
structure Closed (D : Matrix) (A : Formula) (z : Slot) (f : Rows) (W : Board) : Prop where
  pair : ∀ a i U V, Within U [ink a i false,ink a i true] → Within V (blanks (ctx f)) →
    W [(ink a i false,false),(ink a i true,false)] U V
  negative : ∀ a i U V, lit a false = A → Within U [z] → Within V f →
    W [(ink a i false,true),(ink a i true,false)] U V
  positive : ∀ a i U V, lit a true = A → Within U [z] → Within V f →
    W [(ink a i false,false),(ink a i true,true)] U V
  exchange : ∀ w t U V, Forces (W w) (fun l d => (∃ m, Route w t l m ∧ Within U m) ∧ Within V d) →
    W t U V
  weaken : ∀ B w U V, Forces (W w) (fun l d => Within U (gap B :: l) ∧ Within V d) →
    W (Unmarked (gap B) w) U V
  disjoin : ∀ x y w U V, Forces (W (Unmarked x (Unmarked y w))) (fun r d =>
      Two (fun a b l => Within U (par a b :: l)) r ∧ Within V d) →
    W (Unmarked (par x y) w) U V
  add : ∀ x y u w U V, AddCell x y u →
    Forces (W (Unmarked x (Unmarked y w))) (fun r d =>
      Two (fun a b l => ∃ c, AddCell a b c ∧ Within U (c :: l)) r ∧ Within V d) →
    W (Unmarked u w) U V
  distribute : ∀ x y u w U V, AddCell x y u →
    W (Marked x (Marked y w)) U V → W (Marked u w) U V
  independent : ∀ w t U V, Forces (W w) (fun l d =>
    Forces (W t) (fun m e => Meets (Parallel l d m e) U V)) → W (w ++ t) U V
  together : ∀ (a b : Val ℕ) w t U V, Forces (W (Unmarked (hit a) w)) (fun r d =>
      Top (fun x l => Forces (W (Unmarked (hit b) t)) (fun s e =>
        Top (fun y m => Meets (fun p k => ∃ u l', p = u :: l' ∧ Rejoin x l d y m e u l' k)
          U V) s)) r) →
    W (Unmarked (hit (Perm.andVal a b)) (w ++ t)) U V
  cross : ∀ (a b : Val ℕ) w t U V, conj a.1 b.1 = A →
    Forces (W (Unmarked (hit a) w)) (fun r d =>
      Top (fun x l => Forces (W (Unmarked (hit b) t)) (fun s e =>
        Top (fun y m => Tiled D z f U V x l d y m e) s)) r) →
    W (Marked (hit (Perm.andVal a b)) (w ++ t)) U V

/-- Every closed family must accept this rectangle. -/
def Mandatory (D : Matrix) (x : Slot) (l : Rows) (z : Slot) (f : Rows) : Spectrum :=
  fun U V => ∀ W, Closed D x.ty z f W → W (Marked x (quiet l)) U V

def polar (D : Matrix) (x : Slot) (l : Rows) (z : Slot) (f : Rows) : Spectrum :=
  fun U V => x.val ≠ none ∧ z.val ≠ none ∧ Positive x.ty ∧ Mandatory D x l z f U V

/-- A hierarchy of tests graded by formula rank. At an absent root
only the opposite window of empty labels is relevant. -/
def spectrum : ℕ → Matrix
  | 0 => fun _ _ _ _ _ _ => False
  | n+1 => fun x l y m U V =>
    (x.val = none ∧ Within U l ∧ Within V (blanks (ctx m))) ∨
    (y.val = none ∧ Within U (blanks (ctx l)) ∧ Within V m) ∨
    polar (spectrum n) x l y m U V ∨ polar (spectrum n) y m x l V U

end PWS.LKStar.G12.Probes
