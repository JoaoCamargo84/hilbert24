import ProofsWithoutSyntax.LKStarUnitEElementaryLinks

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell

/-! # Directed redexes on decorated drawings

All tests concern the link and its incident charts. Names on different
branches are private until the parity embeddings on reattachment.
The two outputs of a marked panel are the unmarked ports and the
accumulated copies of the opposite context, in their original order. -/

def collectCopies (r : Bool) (p q a b c : Rows) : Panel :=
  .one (.again c) (.zip (joinOrder r p q) (if r then b else a) (if r then a else b))

/-- The second cut is suspended at the first socket of the second
output bank. This socket can change its entire preimage. -/
def expose (r : Bool) (n : ℕ) (x : Slot) (l d : Rows) (y : Slot) (m e : Rows)
    (u v : Slot) (f : Rows) : Panel :=
  .one (.wait r n (ctx l) (ctx d) (ctx m) (ctx e) y (m ++ e))
    (.cut n x (l ++ d) u (v :: f))

inductive Redex : Panel → Panel → Prop
  -- Select a receiver or erase at a blank socket.
  | eraseL {n : ℕ} {y : Slot} {l m : Rows} {A : Formula} :
      Redex (.cut (n+1) (gap A) l y m) (.val l (blanks (ctx m)))
  | eraseR {n : ℕ} {x : Slot} {l m : Rows} {B : Formula} :
      Redex (.cut (n+1) x l (gap B) m) (.val (blanks (ctx l)) m)
  | left {n : ℕ} {x y : Slot} {l m : Rows} : x.val ≠ none → y.val ≠ none → Positive x.ty →
      Redex (.cut (n+1) x l y m) (.send n x.ty y m ((x,true)::quiet l))
  | right {n : ℕ} {x y : Slot} {l m : Rows} : x.val ≠ none → y.val ≠ none → Positive y.ty →
      Redex (.cut (n+1) x l y m) (.one .swap (.send n y.ty x l ((y,true)::quiet m)))
  | swap {l m : Rows} : Redex (.one .swap (.val l m)) (.val m l)

  -- A truth axiom is never marked, since the dual port is blank.
  | one {n : ℕ} {z : Slot} {f : Rows} {A : Formula} {n' : ℕ} :
      Redex (.send n A z f [(hit (truth n'),false)]) (.val [hit (truth n')] (blanks (ctx f)))
  -- Marks at a literal axiom select exactly one partner.
  | ax {n : ℕ} {z : Slot} {f : Rows} {A : Formula} {i n' : ℕ} :
      Redex (.send n A z f [(hit (atom i false n'),false),(hit (atom i true n'),false)])
        (.val [hit (atom i false n'),hit (atom i true n')] (blanks (ctx f)))
  | plugL {n : ℕ} {z : Slot} {f : Rows} {A : Formula} {i n' : ℕ} : lit i false = A →
      Redex (.send n A z f [(hit (atom i false n'),true),(hit (atom i true n'),false)]) (.val [z] f)
  | plugR {n : ℕ} {z : Slot} {f : Rows} {A : Formula} {i n' : ℕ} : lit i true = A →
      Redex (.send n A z f [(hit (atom i false n'),false),(hit (atom i true n'),true)]) (.val [z] f)

  -- Open or close a unary context link.
  | route {n : ℕ} {z : Slot} {f : Rows} {A : Formula} {t w : Marks} : w.Perm t →
      Redex (.send n A z f t) (.one (.route w t) (.send n A z f w))
  | returnRoute {l m d : Rows} {t w : Marks} : Route w t l m →
      Redex (.one (.route w t) (.val l d)) (.val m d)
  | pad {n : ℕ} {z : Slot} {f : Rows} {A B : Formula} {w : Marks} :
      Redex (.send n A z f ((gap B,false)::w)) (.one (.pad B) (.send n A z f w))
  | returnPad {l d : Rows} {B : Formula} : Redex (.one (.pad B) (.val l d)) (.val (gap B::l) d)
  | par {n : ℕ} {x y z : Slot} {f : Rows} {A : Formula} {w : Marks} :
      Redex (.send n A z f ((Compound.par x y,false)::w))
        (.one .par (.send n A z f ((x,false)::(y,false)::w)))
  | returnPar {x y : Slot} {l d : Rows} :
      Redex (.one .par (.val (x::y::l) d)) (.val (Compound.par x y::l) d)
  | add {n : ℕ} {x y z u : Slot} {f : Rows} {A : Formula} {w : Marks} : AddCell x y u →
      Redex (.send n A z f ((u,false)::w))
        (.one .sum (.send n A z f ((x,false)::(y,false)::w)))
  | returnAdd {x y u : Slot} {l d : Rows} : AddCell x y u →
      Redex (.one .sum (.val (x::y::l) d)) (.val (u::l) d)
  | split {n : ℕ} {x y z u : Slot} {f : Rows} {A : Formula} {w : Marks} : AddCell x y u →
      Redex (.send n A z f ((u,true)::w))
        (.send n A z f ((x,true)::(y,true)::w))

  -- Split only at boundaries closed under wire partners.
  | mix {n : ℕ} {z : Slot} {f : Rows} {A : Formula} {t w : Marks} :
      Paired (input w) → Paired (input t) →
      Redex (.send n A z f (w ++ t))
        (.two .mix (.send n A z f w) (.send n A z f t))
  | tensor {n : ℕ} {z : Slot} {f : Rows} {A : Formula} {t w : Marks} {j h : Val ℕ} :
      Paired (hit j :: input w) → Paired (hit h :: input t) →
      Redex (.send n A z f ((hit (Perm.andVal j h),false)::(w ++ t)))
        (.two .tensor (.send n A z f ((hit j,false)::w)) (.send n A z f ((hit h,false)::t)))
  | fire {n : ℕ} {z : Slot} {f : Rows} {A : Formula} {t w : Marks} {j h : Val ℕ} :
      conj j.1 h.1 = A → Paired (hit j :: input w) → Paired (hit h :: input t) →
      Redex (.send n A z f ((hit (Perm.andVal j h),true)::(w ++ t)))
        (.two (.fire n z f) (.send n A z f ((hit j,false)::w)) (.send n A z f ((hit h,false)::t)))

  -- Reattach the two banks in disjoint coordinates.
  | combine {l m d e : Rows} : Redex (.two .mix (.val l d) (.val m e))
      (.zip (tag even l ++ tag odd m) (tag even d) (tag odd e))
  | rebuild {x y : Slot} {l m d e : Rows} : Redex (.two .tensor (.val (x::l) d) (.val (y::m) e))
      (.one (.weave (ctx l) (ctx d) (ctx m) (ctx e))
        (.joint (x.rename even) (tag even l ++ tag even d)
          (y.rename odd) (tag odd m ++ tag odd e)))

  -- Join two live heads or propagate loss through one input.
  | join {l m : Rows} {j h : Val ℕ} :
      Redex (.joint (hit j) l (hit h) m) (.val [hit (Perm.andVal j h)] (l ++ m))
  | brokenL {y : Slot} {l m : Rows} {A : Formula} :
      Redex (.joint (gap A) l y m) (.one (.dropL A l y.ty) (.loss y m Set.univ))
  | brokenR {x : Slot} {l m : Rows} {B : Formula} :
      Redex (.joint x l (gap B) m) (.one (.dropR x.ty B m) (.loss x l Set.univ))
  | delete {x : Slot} {l : Rows} {i : ℕ} {K : Set ℕ} : Forced x l K i →
      Redex (.loss x l K) (.loss x l (eraseWire K i))
  | clear {x : Slot} {l m : Rows} {K : Set ℕ} : ClosedAway x l K → Slices K l m →
      Redex (.loss x l K) (.val m [])
  | dropL {l m : Rows} {A B : Formula} :
      Redex (.one (.dropL A l B) (.val m [])) (.val [gap (conj A B)] (l ++ m))
  | dropR {l m : Rows} {A B : Formula} :
      Redex (.one (.dropR A B m) (.val l [])) (.val [gap (conj A B)] (l ++ m))
  | weave {z : Slot} {a b c g : Rows} {L D M E : Seq} :
      ctx a = L → ctx b = D → ctx c = M → ctx g = E →
      Redex (.one (.weave L D M E) (.val [z] (a ++ b ++ (c ++ g)))) (.zip (z::(a ++ c)) b g)

  -- Install a principal pair of cuts in the chosen order.
  | firstL {n : ℕ} {x y u v : Slot} {l m d e f : Rows} :
      Redex (.two (.fire n (Compound.par u v) f) (.val (x::l) d) (.val (y::m) e))
        (expose false n x l d y m e u v f)
  | firstR {n : ℕ} {x y u v : Slot} {l m d e f : Rows} :
      Redex (.two (.fire n (Compound.par u v) f) (.val (x::l) d) (.val (y::m) e))
        (expose true n y m e x l d v u f)
  | second {n : ℕ} {y v : Slot} {m a b : Rows} {r : Bool} {L D M E : Seq} :
      Redex (.one (.wait r n L D M E y m) (.val a (v::b)))
        (.one (.seal r L D M E) (.cut n y m v (a ++ b)))
  | seal {p q a b c : Rows} {r : Bool} {L D M E : Seq} :
      ctx p = L → ctx q = M → ctx (p ++ a) = L ++ D →
      Redex (.one (.seal r L D M E) (.val (q ++ b) (p ++ a ++ c))) (collectCopies r p q a b c)

  -- Add copies in parallel over the same sockets.
  | again {l d c : Rows} : Redex (.one (.again c) (.val l d)) (.zip l d c)
  | nil {l : Rows} : Redex (.zip l [] []) (.val l [])
  | merge {x y z : Slot} {l m p : Rows} : AddCell x y z →
      Redex (.zip p (x::l) (y::m)) (.one (.push z) (.zip p l m))
  | push {z : Slot} {l d : Rows} : Redex (.one (.push z) (.val l d)) (.val l (z::d))

/-- Closure at every child, including independent work in either branch. -/
inductive Tick : Panel → Panel → Prop
  | root {a b} : Redex a b → Tick a b
  | one {o a b} : Tick a b → Tick (.one o a) (.one o b)
  | left {o a b c} : Tick a b → Tick (.two o a c) (.two o b c)
  | right {o a b c} : Tick a b → Tick (.two o c a) (.two o c b)

abbrev Steps := Relation.ReflTransGen Tick

end PWS.LKStar.Units.Structural.Elementary
