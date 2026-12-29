import ProofsWithoutSyntax.LKStarUnitEGentzenControl
import ProofsWithoutSyntax.LKStarUnitEGentzenSubject
import ProofsWithoutSyntax.LKStarUnitEElementaryProper

/-! # The syntactic state inside one phase

A state is the tree of frames that the strategy of G8e has opened. Its
leaves are finished proofs, single cuts and packets of cuts. Erasure
returns the present expression with its actual binary cuts. Labels
name the rule and record the direction flag of `Gentzen.Step`. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Elementary (joinOrder)

inductive Ctl
  | done (r : Code)
  | cut (A : Formula) (L M : Seq) (p q : Code)
  | send (A : Formula) (D : Seq) (Q : Code) (w : Mask) (p : Code)
  | ex (s : Shuffle) (w : Mask) (c : Ctl)
  | wk (B : Formula) (c : Ctl)
  | par (c : Ctl)
  | ctr (c : Ctl)
  | mix (n m d : ℕ) (a b : Ctl)
  | tensor (n m d : ℕ) (a b : Ctl)
  | fire (A : Formula) (L M D : Seq) (Q : Code) (a b : Ctl)
  | turn (n m : ℕ) (c : Ctl)
  | wait (r : Bool) (B : Formula) (K H D : Seq) (q : Code) (c : Ctl)
  | seal (r : Bool) (K H D : Seq) (c : Ctl)

/-- Return the banks K and H of a principal pair and contract its three
copies of D. The bit tells which premise was cut first. -/
def seam (r : Bool) (K H D : Seq) (p : Code) : Code :=
  if r then p.triple H.length K.length D.length
  else (p.roll (H ++ D).length (K ++ D).length).triple K.length H.length D.length

/-- The present expression. No frame changes an operand. -/
def Ctl.code : Ctl → Code
  | .done r => r
  | .cut A _ _ p q => .cut A p q
  | .send A D Q w p => packet A D Q w p
  | .ex s w c => .ex (route s w) c.code
  | .wk B c => .wk B c.code
  | .par c => .par c.code
  | .ctr c => .ctr c.code
  | .mix n m d a b => .fuse n m d a.code b.code
  | .tensor n m d a b => .rebuild n m d a.code b.code
  | .fire A L M D Q a b => focus A L M D Q a.code b.code
  | .turn n m c => c.code.roll n m
  | .wait r B K H D q c => seam r K H D (.cut B q (c.code.pivot (K ++ D).length))
  | .seal r K H D c => seam r K H D c.code

inductive Rule
  | one | ax | ex | wk | par | ctr | mix | tensor | turn | pair
  deriving DecidableEq

/-- What a single move does. Only `silent` is invisible. -/
inductive Label
  | silent
  | take (left : Bool)
  | drop
  | cross (r : Rule) (busy : Bool)
  | split
  | plug
  | meet
  | main (second : Bool)
  | resume
  | close (r : Rule)
  deriving DecidableEq

/-- The direction flag on `Gentzen.Step` and `Gentzen.Motion`. -/
def Label.flag : Label → Bool
  | .drop | .split | .plug | .meet | .main _ => true
  | .cross _ b => b
  | _ => false

/-- The moves of the strategy, one rule at a time. An equation may be
applied to an operand of a cut before a rule is read from it. The
receiver of a packet must be clean when a rule is crossed. -/
inductive Go : Label → Ctl → Ctl → Prop
  -- Expose an operand.
  | exposeL {A : Formula} {L M : Seq} {p p' q : Code} : Convert (A::L) p p' →
      Go .silent (.cut A L M p q) (.cut A L M p' q)
  | exposeR {A : Formula} {L M : Seq} {p q q' : Code} : Convert (A.dual::M) q q' →
      Go .silent (.cut A L M p q) (.cut A L M p q')
  | receive {A : Formula} {D : Seq} {Q : Code} {w : Mask} {p p' : Code} :
      Convert (source w) p p' → Go .silent (.send A D Q w p) (.send A D Q w p')
  | reveal {A : Formula} {L M D : Seq} {Q Q' : Code} {a b : Ctl} :
      Convert (A.dual::D) Q Q' → Go .silent (.fire A L M D Q a b) (.fire A L M D Q' a b)

  -- Start at one cut.
  | dropL {A : Formula} {L M : Seq} {p q : Code} : Clean p L →
      Go .drop (.cut A L M (.wk A p) q) (.done (p.fill L.length M))
  | dropR {A : Formula} {L M : Seq} {p q : Code} : Clean q M →
      Go .drop (.cut A L M p (.wk A.dual q)) (.done (q.pad L))
  | left {A : Formula} {L M : Seq} {p q : Code} : LitHead p (A::L) → LitHead q (A.dual::M) →
      face A → Go (.take true) (.cut A L M p q) (.send A M q (port A L) p)
  | right {A : Formula} {L M : Seq} {p q : Code} : LitHead p (A::L) → LitHead q (A.dual::M) →
      face A.dual → Go (.take false) (.cut A L M p q)
        (.turn M.length L.length (.send A.dual L p (port A.dual M) q))

  -- Move a packet across the last rule of its receiver.
  | one {A : Formula} {D : Seq} {Q : Code} :
      Go (.cross .one false) (.send A D Q [(top,false)] .one) (.done (Code.one.fill 1 D))
  | ax {A : Formula} {D : Seq} {Q : Code} (a : ℕ) :
      Go (.cross .ax false) (.send A D Q [(lit a false,false),(lit a true,false)] (.ax a))
        (.done ((Code.ax a).fill 2 D))
  | plugL {A : Formula} {D : Seq} {Q : Code} {a : ℕ} : lit a false = A →
      Go .plug (.send A D Q [(lit a false,true),(lit a true,false)] (.ax a)) (.done Q)
  | plugR {A : Formula} {D : Seq} {Q : Code} {a : ℕ} : lit a true = A →
      Go .plug (.send A D Q [(lit a false,false),(lit a true,true)] (.ax a)) (.done Q)
  | ex {A : Formula} {D : Seq} {Q : Code} {s : Shuffle} {w : Mask} {p : Code} :
      Clean (.ex s p) (source (s.act w)) →
      Go (.cross .ex (busy (s.act w))) (.send A D Q (s.act w) (.ex s p))
        (.ex s w (.send A D Q w p))
  | wk {A B : Formula} {D : Seq} {Q : Code} {w : Mask} {p : Code} :
      Clean (.wk B p) (source ((B,false)::w)) →
      Go (.cross .wk (busy w)) (.send A D Q ((B,false)::w) (.wk B p))
        (.wk B (.send A D Q w p))
  | par {A X Y : Formula} {D : Seq} {Q : Code} {w : Mask} {p : Code} :
      Clean (.par p) (source ((disj X Y,false)::w)) →
      Go (.cross .par (busy w)) (.send A D Q ((disj X Y,false)::w) (.par p))
        (.par (.send A D Q ((X,false)::(Y,false)::w) p))
  | ctr {A X : Formula} {D : Seq} {Q : Code} {w : Mask} {p : Code} :
      Clean (.ctr p) (source ((X,false)::w)) →
      Go (.cross .ctr (busy w)) (.send A D Q ((X,false)::w) (.ctr p))
        (.ctr (.send A D Q ((X,false)::(X,false)::w) p))
  | split {A : Formula} {D : Seq} {Q : Code} {w : Mask} {p : Code} :
      Clean (.ctr p) (source ((A,true)::w)) →
      Go .split (.send A D Q ((A,true)::w) (.ctr p))
        (.send A D Q ((A,true)::(A,true)::w) p)
  | mix {A : Formula} {D : Seq} {Q : Code} {w t : Mask} {p q : Code} :
      Clean (.mix w.length p q) (source (w ++ t)) →
      Go (.cross .mix (busy (w ++ t))) (.send A D Q (w ++ t) (.mix w.length p q))
        (.mix (rest w).length (rest t).length D.length (.send A D Q w p) (.send A D Q t q))
  | tensor {A X Y : Formula} {D : Seq} {Q : Code} {w t : Mask} {p q : Code} :
      Clean (.tensor w.length p q) (source ((conj X Y,false)::(w ++ t))) →
      Go (.cross .tensor (busy (w ++ t)))
        (.send A D Q ((conj X Y,false)::(w ++ t)) (.tensor w.length p q))
        (.tensor (rest w).length (rest t).length D.length
          (.send A D Q ((X,false)::w) p) (.send A D Q ((Y,false)::t) q))
  | meet {A X Y : Formula} {D : Seq} {Q : Code} {w t : Mask} {p q : Code} : conj X Y = A →
      Clean (.tensor w.length p q) (source ((conj X Y,true)::(w ++ t))) →
      Go .meet (.send A D Q ((conj X Y,true)::(w ++ t)) (.tensor w.length p q))
        (.fire A (rest w) (rest t) D Q
          (.send A D Q ((X,false)::w) p) (.send A D Q ((Y,false)::t) q))

  -- Replace a principal cut by two smaller ones, one after the other.
  | first {X Y : Formula} {L M D : Seq} {s a b : Code} :
      Clean (.par s) (disj X.dual Y.dual::D) →
      Go (.main false) (.fire (conj X Y) L M D (.par s) (.done a) (.done b))
        (.wait false Y L M D b (.cut X (L ++ D) (Y.dual::D) a s))
  | second {X Y : Formula} {L M D : Seq} {s a b : Code} :
      Clean (.par s) (disj X.dual Y.dual::D) →
      Go (.main true) (.fire (conj X Y) L M D (.par s) (.done a) (.done b))
        (.wait true X M L D a (.cut Y (M ++ D) (X.dual::D) b (.ex .swap s)))
  | resume {r : Bool} {B : Formula} {K H D : Seq} {q c : Code} :
      Go .resume (.wait r B K H D q (.done c))
        (.seal r K H D (.cut B (H ++ D) (K ++ D ++ D) q (c.pivot (K ++ D).length)))

  -- Close a frame whose premises are finished.
  | closeEx {s : Shuffle} {w : Mask} {r : Code} :
      Go (.close .ex) (.ex s w (.done r)) (.done (.ex (route s w) r))
  | closeWk {B : Formula} {r : Code} : Go (.close .wk) (.wk B (.done r)) (.done (.wk B r))
  | closePar {r : Code} : Go (.close .par) (.par (.done r)) (.done (.par r))
  | closeCtr {r : Code} : Go (.close .ctr) (.ctr (.done r)) (.done (.ctr r))
  | closeMix {n m d : ℕ} {a b : Code} :
      Go (.close .mix) (.mix n m d (.done a) (.done b)) (.done (.fuse n m d a b))
  | closeTensor {n m d : ℕ} {a b : Code} :
      Go (.close .tensor) (.tensor n m d (.done a) (.done b)) (.done (.rebuild n m d a b))
  | closeTurn {n m : ℕ} {r : Code} :
      Go (.close .turn) (.turn n m (.done r)) (.done (r.roll n m))
  | closeSeal {r : Bool} {K H D : Seq} {c : Code} :
      Go (.close .pair) (.seal r K H D (.done c)) (.done (seam r K H D c))

  -- Work under any open frame.
  | underEx {k : Label} {s : Shuffle} {w : Mask} {c c' : Ctl} : Go k c c' →
      Go k (.ex s w c) (.ex s w c')
  | underWk {k : Label} {B : Formula} {c c' : Ctl} : Go k c c' → Go k (.wk B c) (.wk B c')
  | underPar {k : Label} {c c' : Ctl} : Go k c c' → Go k (.par c) (.par c')
  | underCtr {k : Label} {c c' : Ctl} : Go k c c' → Go k (.ctr c) (.ctr c')
  | mixL {k : Label} {n m d : ℕ} {a a' b : Ctl} : Go k a a' →
      Go k (.mix n m d a b) (.mix n m d a' b)
  | mixR {k : Label} {n m d : ℕ} {a b b' : Ctl} : Go k b b' →
      Go k (.mix n m d a b) (.mix n m d a b')
  | tensorL {k : Label} {n m d : ℕ} {a a' b : Ctl} : Go k a a' →
      Go k (.tensor n m d a b) (.tensor n m d a' b)
  | tensorR {k : Label} {n m d : ℕ} {a b b' : Ctl} : Go k b b' →
      Go k (.tensor n m d a b) (.tensor n m d a b')
  | fireL {k : Label} {A : Formula} {L M D : Seq} {Q : Code} {a a' b : Ctl} : Go k a a' →
      Go k (.fire A L M D Q a b) (.fire A L M D Q a' b)
  | fireR {k : Label} {A : Formula} {L M D : Seq} {Q : Code} {a b b' : Ctl} : Go k b b' →
      Go k (.fire A L M D Q a b) (.fire A L M D Q a b')
  | underTurn {k : Label} {n m : ℕ} {c c' : Ctl} : Go k c c' →
      Go k (.turn n m c) (.turn n m c')
  | underWait {k : Label} {r : Bool} {B : Formula} {K H D : Seq} {q : Code} {c c' : Ctl} :
      Go k c c' → Go k (.wait r B K H D q c) (.wait r B K H D q c')
  | underSeal {k : Label} {r : Bool} {K H D : Seq} {c c' : Ctl} :
      Go k c c' → Go k (.seal r K H D c) (.seal r K H D c')

/-- The interface of a state. The first list has the residual sockets
and the second the accumulated copies of the opposite context. -/
inductive Fine : Ctl → Seq → Seq → Prop
  | done {r : Code} {L D : Seq} : Free r (L ++ D) → Fine (.done r) L D
  | cut {A : Formula} {L M : Seq} {p q : Code} : Free p (A::L) → Free q (A.dual::M) →
      Fine (.cut A L M p q) L M
  | send {A : Formula} {D L : Seq} {Q : Code} {w : Mask} {p : Code} : Charged A w →
      Free p (source w) → Free Q (A.dual::D) → L = rest w → Fine (.send A D Q w p) L D
  | ex {s : Shuffle} {w : Mask} {c : Ctl} {L K D : Seq} : L = rest (s.act w) → K = rest w →
      Fine c K D → Fine (.ex s w c) L D
  | wk {B : Formula} {c : Ctl} {L D : Seq} : Fine c L D → Fine (.wk B c) (B::L) D
  | par {A B : Formula} {c : Ctl} {L D : Seq} : Fine c (A::B::L) D →
      Fine (.par c) (disj A B::L) D
  | ctr {A : Formula} {c : Ctl} {L D : Seq} : Fine c (A::A::L) D → Fine (.ctr c) (A::L) D
  | mix {a b : Ctl} {K L M D : Seq} {n m d : ℕ} : n = L.length → m = M.length → d = D.length →
      K = L ++ M → Fine a L D → Fine b M D → Fine (.mix n m d a b) K D
  | tensor {a b : Ctl} {A B : Formula} {K L M D : Seq} {n m d : ℕ} :
      n = L.length → m = M.length → d = D.length → K = L ++ M →
      Fine a (A::L) D → Fine b (B::M) D → Fine (.tensor n m d a b) (conj A B::K) D
  | fire {a b : Ctl} {X Y A : Formula} {K L M D : Seq} {Q : Code} : A = conj X Y → K = L ++ M →
      Free Q (A.dual::D) → Fine a (X::L) D → Fine b (Y::M) D → Fine (.fire A L M D Q a b) K D
  | turn {c : Ctl} {L D : Seq} {n m : ℕ} : n = L.length → m = D.length → Fine c L D →
      Fine (.turn n m c) D L
  | wait {r : Bool} {B : Formula} {G K H D E F : Seq} {q : Code} {c : Ctl} :
      G = joinOrder r K H → E = K ++ D → F = B.dual::D → Free q (B::(H ++ D)) → Fine c E F →
      Fine (.wait r B K H D q c) G D
  | seal {r : Bool} {G K H D E F : Seq} {c : Ctl} : G = joinOrder r K H → E = H ++ D →
      F = K ++ D ++ D → Fine c E F → Fine (.seal r K H D c) G D

end PWS.LKStar.Units.Structural.Stepwise
