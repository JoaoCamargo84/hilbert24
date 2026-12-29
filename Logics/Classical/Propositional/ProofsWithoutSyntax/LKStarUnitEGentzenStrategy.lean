import ProofsWithoutSyntax.LKStarUnitEGentzenCopies
import ProofsWithoutSyntax.LKStarUnitEGentzenPaper

/-! The phase strategy. All choices here concern syntax, ordinary
cut-free equations, occurrence order and Boolean activity. The definition
is independent of the graph and expansion evaluations. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Wide (Enumerates)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

abbrev Mask := List (Formula × Bool)

def source (w : Mask) := w.map Prod.fst
def flags (w : Mask) := w.map Prod.snd
def rest (w : Mask) := w.filterMap (fun x => if x.2 then none else some x.1)
def port (A : Formula) (L : Seq) : Mask := (A,true) :: L.map (·,false)

def face : Formula → Prop
  | .disj .. => False
  | _ => True

abbrev Method := Formula → Seq → Seq → Code → Code → Code → Prop

/-- At a principal cut, the second proof really is the result of the first
subcut, exchanged to expose the residual port. -/
inductive Pairing (R : Method) (X Y : Formula) (L M D : Seq) (p q s : Code) : Code → Prop
  | first {a b : Code} :
      R X L (Y.dual :: D) p s a → R Y M (L ++ D) q (a.pivot L.length) b →
      Pairing R X Y L M D p q s (b.roll M.length L.length)
  | second {a b : Code} :
      R Y M (X.dual :: D) q (.ex .swap s) a → R X L (M ++ D) p (a.pivot M.length) b →
      Pairing R X Y L M D p q s b

def route (s : Shuffle) (w : Mask) := (s.residual (flags w)).front (rest w).length

def Code.fuse (n m d : ℕ) (p q : Code) :=
  (Code.mix (n+d) p q).combine n m d
def Code.rebuild (n m d : ℕ) (p q : Code) :=
  (Code.tensor (n+d) p q).combine (n+1) m d

/-- Trace every marked occurrence upwards in the supplied receiver. Each
constructor processes one inference. The opposing tree Q is copied literally. -/
inductive Send (R : Method) (A : Formula) (D : Seq) (Q : Code) :
    Mask → Code → Code → Prop
  | one : Send R A D Q [(top,false)] .one (Code.one.fill 1 D)
  | ax (a : ℕ) : Send R A D Q [(lit a false,false),(lit a true,false)]
      (.ax a) ((Code.ax a).fill 2 D)
  | plugL (a : ℕ) : lit a false = A →
      Send R A D Q [(lit a false,true),(lit a true,false)] (.ax a) Q
  | plugR (a : ℕ) : lit a true = A →
      Send R A D Q [(lit a false,false),(lit a true,true)] (.ax a) Q
  | ex (s : Shuffle) {w p r} : Send R A D Q w p r →
      Send R A D Q (s.act w) (.ex s p) (.ex (route s w) r)
  | wk (B : Formula) {w p r} : Send R A D Q w p r →
      Send R A D Q ((B,false)::w) (.wk B p) (.wk B r)
  | par {X Y w p r} : Send R A D Q ((X,false)::(Y,false)::w) p r →
      Send R A D Q ((disj X Y,false)::w) (.par p) (.par r)
  | ctr {X w p r} : Send R A D Q ((X,false)::(X,false)::w) p r →
      Send R A D Q ((X,false)::w) (.ctr p) (.ctr r)
  | split {w p r} : Send R A D Q ((A,true)::(A,true)::w) p r →
      Send R A D Q ((A,true)::w) (.ctr p) r
  | mix {w t p q r s} : Send R A D Q w p r → Send R A D Q t q s →
      Send R A D Q (w ++ t) (.mix w.length p q)
        (.fuse (rest w).length (rest t).length D.length r s)
  | tensor {X Y w t p q r s} : Send R A D Q ((X,false)::w) p r →
      Send R A D Q ((Y,false)::t) q s →
      Send R A D Q ((conj X Y,false)::(w ++ t)) (.tensor w.length p q)
        (.rebuild (rest w).length (rest t).length D.length r s)
  | fire {X Y w t p q r s b c} : conj X Y = A →
      Send R A D Q ((X,false)::w) p r → Send R A D Q ((Y,false)::t) q s →
      Convert (disj X.dual Y.dual :: D) Q (.par b) →
      Clean (.par b) (disj X.dual Y.dual :: D) →
      Pairing R X Y (rest w ++ D) (rest t ++ D) D r s b c →
      Send R A D Q ((conj X Y,true)::(w ++ t)) (.tensor w.length p q)
        (c.triple (rest w).length (rest t).length D.length)

inductive Choose (R : Method) (A : Formula) (L M : Seq) : Code → Code → Code → Prop
  | dropL {p q} : Clean p L → Free q (A.dual::M) →
      Choose R A L M (.wk A p) q (p.fill L.length M)
  | dropR {p q} : Free p (A::L) → Clean q M →
      Choose R A L M p (.wk A.dual q) (q.pad L)
  | left {p q r} : LitHead p (A::L) → LitHead q (A.dual::M) → face A →
      Send R A M q (port A L) p r → Choose R A L M p q r
  | right {p q r} : LitHead p (A::L) → LitHead q (A.dual::M) → face A.dual →
      Send R A.dual L p (port A.dual M) q r → Choose R A L M p q (r.roll M.length L.length)

/-- Finite preliminary paths are parameters. No loop of arbitrary equation
choices is part of the recursive procedure. -/
def Stage (R : Method) : Method := fun A L M p q r =>
  ∃ p' q', Convert (A::L) p p' ∧ Convert (A.dual::M) q q' ∧ Choose R A L M p' q' r

def solve : ℕ → Method
  | 0 => fun _ _ _ _ _ _ => False
  | n+1 => Stage (solve n)

def Solve : Method := fun A => solve (Wide.rank A) A

end PWS.LKStar.Units.Structural.Gentzen
