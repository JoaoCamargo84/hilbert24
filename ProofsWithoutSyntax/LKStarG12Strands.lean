import ProofsWithoutSyntax.LKStarG12Statements
import ProofsWithoutSyntax.LKStarHughesRounds

/-!
# Incidence queries on terms over two input ports
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type}

/-- Products record the two input strands and retain the name of the
first as a copy index. A colour distinguishes summands at a connective.
The only atoms of a term are indices of input couples. -/
inductive Strand (κ : Type) where
  | atom : κ → Strand κ
  | colour : Addr → Option Bool → Strand κ → Strand κ
  | plain : Strand κ → Strand κ
  | pair : Addr → Strand κ → Strand κ → Strand κ
  deriving DecidableEq

/-- An order on nodes of the formula with optional exclusions of paths
interleaved. The Boolean at a leaf is a sign, at a fork it names the
disjunctive side. -/
inductive Mark (κ : Type) where
  | fork : Addr → Bool → Mark κ
  | point : Addr → Bool → Mark κ
  | veto : Strand κ → Mark κ
  deriving DecidableEq

abbrev Word (κ : Type) := List (Mark κ)

namespace Strand

variable (T : Table κ)

/-- Follow one end down to an input location. -/
def site : Strand κ → Bool → Loc
  | atom i,b => T.loc (i,b)
  | colour c _ x,b => move c (site x b)
  | plain x,b => site x b
  | pair c x y,b => if (site y b).1 = c then site x b else site y b

/-- Two ends can see one another only within the same copy. At a
difference of colours, test whether they share a child address. -/
def near [DecidableEq κ] : Strand κ → Bool → Strand κ → Bool → Bool
  | atom i,b,atom j,d => T.adj (i,b) (j,d)
  | colour c t x,b,colour _ s y,d =>
      if t = s then near x b y d else
      decide ((move c (x.site T b)).1 = (move c (y.site T d)).1 ∧
        ((move c (x.site T b)).1 = 0 :: c ∨ (move c (x.site T b)).1 = 1 :: c))
  | plain x,b,plain y,d => near x b y d
  | plain x,b,pair c y z,d => if (z.site T d).1 = c then near x b y d else false
  | pair c x y,b,plain z,d => if (y.site T b).1 = c then near x b z d else false
  | pair c x y,b,pair _ z w,d =>
      if (y.site T b).1 = c then
        if (w.site T d).1 = c then near x b z d else false
      else if (w.site T d).1 = c then false else decide (x = z) && near y b w d
  | _,_,_,_ => false

/-- Membership of an individual term in the language of an order.
Read the word backwards, checking the corresponding letter on each
branch of this term. A veto excludes an exact subterm. -/
def fits : Word κ → Strand κ → Prop
  | [],atom _ => True
  | .veto u :: l,x => fits l x ∧ x ≠ u
  | .fork c o :: l,colour z t x => z = c ∧ fits l x ∧
      match t with
      | none => ∀ b, ¬ Below c [!o] (x.site T b)
      | some a => ∀ b, ¬ Below c [o] (x.site T b) ∧ ¬ Below c [!o,!a] (x.site T b)
  | .point c t :: l,plain x =>
      fits l x ∧ (x.site T t).1 ≠ c ∧ (x.site T (!t)).1 ≠ c
  | .point c t :: l,pair z x y =>
      z = c ∧ fits l x ∧ fits l y ∧ (x.site T t).1 = c ∧ (x.site T (!t)).1 ≠ c ∧
        (y.site T t).1 ≠ c
  | _,_ => False

end Strand

end PWS.LKStar.G12.Fibres
