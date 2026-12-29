import ProofsWithoutSyntax.Converse
import ProofsWithoutSyntax.LKStarAgreementOrdered
import ProofsWithoutSyntax.LKStarAgreementEmpire
import ProofsWithoutSyntax.LKStarOpaque
import ProofsWithoutSyntax.LKStarDerivationContext
import ProofsWithoutSyntax.LKStarDerivationUnitTreks
import ProofsWithoutSyntax.LKStarDerivationUnitNeat
import ProofsWithoutSyntax.LKStarUnitEProgramStore
import ProofsWithoutSyntax.LKStarFLPrime
import ProofsWithoutSyntax.LKStarG9RawSchemes
import ProofsWithoutSyntax.LKStarFreeMFFamily

/-!
# The statements of G12

One `Q…` for each yes-or-no question of `goals/G12_GOAL.md`. A verdict is a theorem of type
`Q…` or `¬ Q…`. For the criterion questions a3, a4, a6 and d1 the file has the relation and
its domain. Nothing is proved here.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12

open PWS.LKStar.Formula
open Perm (Addr ASeq)

/-! ## a · Hughes, McKinley and G8b -/

section A

open Image (Annals JoinOK)
open Atomic (StrongAt)
open Hughes (Eliminate EliminateEarly OnceEach Clean Ordered Meets)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}

/-- No literal. -/
def Big (A : Formula) : Prop := ∀ a s, A ≠ lit a s

/-- The common hypotheses on the input of a compound cut. -/
structure Input (_f : Compound.Frame Γ Δ Ω i j A) : Prop where
  big : Big A
  first : Compound.Target Γ
  second : Compound.Target Δ
  out : Perm.Incomp Ω

/-- Both inputs are LK* proofs without Mix that use every root. -/
def NoMix (X : Annals Γ) (Y : Annals Δ) : Prop := StrongAt X 0 ∧ StrongAt Y 0

/-- Relation of a1 and a3. -/
def Agreement (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) : Prop :=
  ∀ Z, EliminateEarly f X Y Z ↔ Compound.Reduce f X Y Z

/-- Relation of a2 and a4. -/
def Contact (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) : Prop :=
  ∃ Z, EliminateEarly f X Y Z ∧ Compound.Reduce f X Y Z

/-- Relation of a5 and a6. -/
def Insensitive (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) : Prop :=
  ∀ Z, Eliminate f X Y Z ↔ EliminateEarly f X Y Z

/-- Domain of a3 and a4. -/
def DomainMixFree (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) : Prop :=
  Input f ∧ NoMix X Y

/-- Domain of a6. Mix and unused roots are allowed. -/
def DomainMeets (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) : Prop :=
  Input f ∧ {z | Ω z ≠ none}.Finite ∧ Meets X i ∧ Meets Y j

def Qa1 : Prop := ∀ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) (f : Compound.Frame Γ Δ Ω i j A)
  (X : Annals Γ) (Y : Annals Δ), Input f → NoMix X Y → OnceEach X Y i j A →
    Agreement f X Y → Clean f X Y

def Qa2 : Prop := ∀ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) (f : Compound.Frame Γ Δ Ω i j A)
  (X : Annals Γ) (Y : Annals Δ), Input f → NoMix X Y → OnceEach X Y i j A →
    Contact f X Y → Ordered f X Y

def Qa5 : Prop := ∀ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) (f : Compound.Frame Γ Δ Ω i j A)
  (X : Annals Γ) (Y : Annals Δ), Input f → NoMix X Y → ¬ Insensitive f X Y

def Qa7 : Prop := ∀ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) (f : Compound.Frame Γ Δ Ω i j A)
  (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω), Compound.Target Γ → Compound.Target Δ →
    Compound.Target Ω → JoinOK X → JoinOK Y → (Opaque.Shallow f X Y Z ↔ Compound.Reduce f X Y Z)

section Empire

open McKinley PWS.LKStar.Image

variable {ι : Type}

/-- Definition 42(a) for a part G of the forest: from x a switching path inside G leads to every
other node of G. The switchings of G are the restrictions of those of the forest. -/
def ContiguousAt (l : List (Perm.Val ι)) (G : Set (Node ι)) (x : Node ι) : Prop :=
  ∀ y ∈ G, y ≠ x → ∃ σ, Switching l σ ∧ ∃ p : (switchGraph l σ).Walk x y, p.IsPath ∧
    ∀ z ∈ p.support, z ∈ G

/-- The subnets of Definition 42(b), with Definitions 31 and 32. -/
structure Candidate (l : List (Perm.Val ι)) (x : Node ι) (G : Set (Node ι)) : Prop where
  net : Def32 l G
  nodes : ∀ n ∈ G, ∃ m, Arc l m n ∨ Arc l n m
  root : IsRoot l G x
  near : ContiguousAt l G x

/-- a8. Definition 43 gives the largest subnet of Definition 42. Mix is allowed. -/
def Qa8 : Prop := ∀ (ι : Type) (l : List (Perm.Val ι)) (x : Node ι),
  (bag l).Nodup → Paired l → ACCorrect l → (∃ m, Arc l m x ∨ Arc l x m) →
    Candidate l x {n | Contiguous l x n} ∧
      ∀ G, Candidate l x G → G ⊆ {n | Contiguous l x n}

end Empire

end A

/-! ## b · Derivations with cuts -/

section B

open Gentzen Derivation

/-- b1 for weakening, in the left and in the right premise. -/
def Qb1Weakening : Prop := ∀ (A B : Formula) (L M : Seq) (p q : Code),
  LK p (A::L) → LK q (A.dual::M) →
    Same (B::(L ++ M)) (.cut A (.ex .swap (.wk B p)) q) (.wk B (.cut A p q)) ∧
    Same (L ++ B::M) (.cut A p (.ex .swap (.wk B q)))
      (.ex (.roll 1 L.length) (.wk B (.cut A p q)))

/-- b1 for contraction. The exchanges bring the two copies to the front and the result back. -/
def Qb1Contraction : Prop := ∀ (A B : Formula) (L M : Seq) (p q : Code),
  (LK p (A::B::B::L) → LK q (A.dual::M) →
    Same (B::(L ++ M)) (.cut A (.ex .swap (.ctr (.ex (.roll 1 2) p))) q) (.ctr (.cut A p q))) ∧
  (LK p (A::L) → LK q (A.dual::B::B::M) →
    Same (L ++ B::M) (.cut A p (.ex .swap (.ctr (.ex (.roll 1 2) q))))
      (.ex (.roll 1 L.length) (.ctr (.ex (.roll L.length 2) (.cut A p q)))))

/-- b1 for the rule of ∨. -/
def Qb1Or : Prop := ∀ (A B C : Formula) (L M : Seq) (p q : Code),
  (LK p (A::B::C::L) → LK q (A.dual::M) →
    Same (disj B C::(L ++ M)) (.cut A (.ex .swap (.par (.ex (.roll 1 2) p))) q)
      (.par (.cut A p q))) ∧
  (LK p (A::L) → LK q (A.dual::B::C::M) →
    Same (L ++ disj B C::M) (.cut A p (.ex .swap (.par (.ex (.roll 1 2) q))))
      (.ex (.roll 1 L.length) (.par (.ex (.roll L.length 2) (.cut A p q)))))

end B

section BUnits

open Units.Structural.Derivation

/-- The vertex is alone in its colour class, so it is a truth axiom. -/
def Alone (G : Figure ℕ) (u : G.V) : Prop := ∀ v, G.same u v → v = u

def TwinIn (G : Figure ℕ) (u v : G.V) : Prop :=
  Alone G u ∧ Alone G v ∧ G.spot u = G.spot v ∧ ∀ w, G.adj u w ↔ G.adj v w

/-- H keeps exactly one vertex of every class of twins of G and all other vertices. -/
def FigureCollapse (G H : Figure ℕ) : Prop :=
  (∃ e : H.V → G.V, Function.Injective e ∧ (∀ u, H.spot u = G.spot (e u)) ∧
    (∀ u v, H.adj u v ↔ G.adj (e u) (e v)) ∧ (∀ u v, H.same u v ↔ G.same (e u) (e v)) ∧
    ∀ x, ∃ u, x = e u ∨ TwinIn G x (e u)) ∧
  ∀ u v, TwinIn H u v → u = v

/-- b2. -/
def Qb2 : Prop := ∀ (p : Units.Structural.Gentzen.Code) (L : List Units.Formula)
  (F : Figure ℕ), Slim True p L →
  (Value true p L F ↔ ∃ G, Value false p L G ∧ FigureCollapse G F)

/-- b3 for full LK (`w = false`) and for LK*W (`w = true`). A strategy step is answered by the
graph steps with the same label and conversely, from the initial pair on, and both sides
are the same proof whenever no cut is active. -/
def Qb3 (w : Bool) : Prop := ∀ (K : List Units.Formula),
  (∀ p, Units.Structural.Gentzen.LK p K → Meet K (.rest p) (.rest (Half.start p))) ∧
  (∀ x g y l, Meet K x g → Admit w l x y →
    ∃ g', Units.Structural.Stepwise.Follow (Allow w) l g g' ∧ Meet K y g') ∧
  (∀ x g g' l, Meet K x g → Allow w l g g' →
    ∃ y, Units.Structural.Stepwise.Follow (Admit w) l x y ∧ Meet K y g') ∧
  ∀ q h, Meet K (.rest q) (.rest h) → Units.Structural.Gentzen.LK q K ∧ h.Suits q

end BUnits

section BProgram

open Units.Structural Units.Structural.Program
open Units.Structural.Compound (Frame Target Reduce)
open Units.Image (Annals)
open Units.Structural.Atomic (FullImage)

/-- Two stored proofs in the image of full LK and their cut at the roots k and m. -/
structure Stored {Γ Δ Ω : Units.Structural.Perm.ASeq} {i j : Addr} {A : Units.Formula}
    (_f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) (zs ws : List Addr) (x y : Sheet)
    (k m : ℕ) : Prop where
  first : Target Γ
  second : Target Δ
  out : Units.Structural.Perm.Incomp Ω
  left : FullImage X
  right : FullImage Y
  nodup : zs.Nodup ∧ ws.Nodup
  holds : Stores x zs X ∧ Stores y ws Y
  ports : zs[k]? = some i ∧ ws[m]? = some j

/-- b4, soundness. The roots of the result are those of x without k and then those of y without m. -/
def Qb4Sound : Prop := ∀ (Γ Δ Ω : Units.Structural.Perm.ASeq) (i j : Addr) (A : Units.Formula)
  (f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) (zs ws : List Addr) (x y z : Sheet)
  (k m n : ℕ) (σ : Strategy), Stored f X Y zs ws x y k m → run σ n (.cut x k y m) = some z →
    ∃ Z : Annals Ω, Stores z (zs.eraseIdx k ++ ws.eraseIdx m) Z ∧ Reduce f X Y Z

/-- b4, totality of the four standard strategies. -/
def Qb4Total : Prop := ∀ (Γ Δ Ω : Units.Structural.Perm.ASeq) (i j : Addr) (A : Units.Formula)
  (f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) (zs ws : List Addr) (x y : Sheet)
  (k m : ℕ) (copy reverse : Bool), Stored f X Y zs ws x y k m →
    ∃ n z, run (standard copy reverse) n (.cut x k y m) = some z

end BProgram

/-! ## c · Local moves -/

section C

open Perm Weak Weak.Full
open Weak.Marked (MPT MGood)

/-- The names of the moves. -/
inductive Move | O1 | O2 | O3 | O4 | M1 | M2 | M3 | M4 | M5
  deriving DecidableEq

/-- The constructors of `LRule`, each with its move. -/
inductive Ruled : Move → FPT → FPT → Prop where
  | o2 {x A p d c} (b : Copies d c) :
      Ruled .O2 (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x y A B p} : Ruled .O1 (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x y A r p} (b : y ∉ Inputs r x) : Ruled .O1 (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x A p q} : Ruled .O1 (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x A p q} : Ruled .O1 (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x y A p q} (b : y ≠ 0::x) : Ruled .O1 (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x y B p q} (b : y ≠ 1::x) : Ruled .O1 (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o4 {x A B p q} :
      Ruled .O4 (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o3a {x A p} : Ruled .O3 (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x B p} : Ruled .O3 (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x A B p} : Ruled .O3 (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x A B p} : Ruled .O3 (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x r p} : Ruled .M2 (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x y r p} (n : y ≠ x) : Ruled .M2 (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x y A p} (n : y ≠ x) : Ruled .M2 (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x p q} :
      Ruled .M2 (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2mixL {y} {p q : FPT} (a : p.concl y ≠ none) :
      Ruled .M2 (.mark y (.mix p q)) (.mix (.mark y p) q)
  | m2mixR {y} {p q : FPT} (a : q.concl y ≠ none) :
      Ruled .M2 (.mark y (.mix p q)) (.mix p (.mark y q))
  | m2andL {x y} {p q : FPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      Ruled .M2 (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x y} {p q : FPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      Ruled .M2 (.mark y (.and x p q)) (.and x p (.mark y q))
  | m2comm {x y p} : Ruled .M2 (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x p} : Ruled .M2 (.mark x (.mark x p)) (.mark x p)
  | m3 {x A p} : Ruled .M3 (.mark x (.wk x A p)) (.wk x A p)
  | m5L {p} : Ruled .M5 (.mix .star p) p
  | m5R {p} : Ruled .M5 (.mix p .star) p
  | m1R {x A p q} : Ruled .M1 (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x B p q} : Ruled .M1 (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | m4 {x y z n} (b : z = x ∨ z = y) : Ruled .M4 (.mark z (.ax x y n)) (axPad x y n)
  | m4id {x y z A} (b : z = x ∨ z = y) : Ruled .M4 (.mark z (.ident x y A)) (idPad x y A)

/-- One step in a context with a rule that does not belong to the move m. -/
inductive StepWithout (m : Move) : FPT → FPT → Prop where
  | rule {n p q} : n ≠ m → Ruled n p q → FGood p → StepWithout m p q
  | ctx {p q} (C : Full.Context) : StepWithout m p q → StepWithout m (C.plug p) (C.plug q)

/-- c1. The move m cannot be omitted: some ordinary u is not equivalent to `gc u` without it. -/
def Qc1 (m : Move) : Prop := ∃ u : FPT, FGood u ∧ u.Ordinary ∧
  ¬ Relation.EqvGen (StepWithout m) u (Full.gc u)

/-- The addition to c1: u can be chosen in LK*W. -/
def Qc1Weak (m : Move) : Prop := ∃ w : WPT, WGood w ∧
  ¬ Relation.EqvGen (StepWithout m) (ofW w) (Full.gc (ofW w))

/-- c2, termination. -/
def Qc2Termination : Prop := ¬ ∃ f : ℕ → FPT, FGood (f 0) ∧ ∀ n, LStep (f n) (f (n+1))

/-- c2, confluence. -/
def Qc2Confluence : Prop := ∀ u v w : FPT, FGood u → LRed u v → LRed u w →
  ∃ t, LRed v t ∧ LRed w t

/-- c3, for one member S of `Syn.linear`. -/
def Qc3 (S : Syn.Schema) : Prop := ¬ Syn.Presents (Syn.linear.erase S)

/-- c3, a part of the family that presents equality and has no superfluous member. -/
def Qc3Part (𝓝 : List Syn.Schema) : Prop := 𝓝.Nodup ∧ 𝓝 ⊆ Syn.linear ∧ Syn.Presents 𝓝 ∧
  ∀ S ∈ 𝓝, ¬ Syn.Presents (𝓝.erase S)

section Raw

open Syn

/-- An instance of a raw schema at the root. -/
structure RawInstance (S : Schema) (V : Syn.Val) (θ : ℕ → FPT) : Prop where
  conds : ∀ c ∈ S.conds, c.Holds V
  fits : S.Fits V θ
  left : FGood ((S.lhs.toOT V).rawFill θ)
  right : FGood ((S.rhs.toOT V).rawFill θ)
  concl : ((S.lhs.toOT V).rawFill θ).concl = ((S.rhs.toOT V).rawFill θ).concl

/-- An application in a context without marks. -/
def RawApplies (S : Schema) (p q : FPT) : Prop := ∃ V θ, ∃ C : Full.Context, RawInstance S V θ ∧
  p = C.plug ((S.lhs.toOT V).rawFill θ) ∧ q = C.plug ((S.rhs.toOT V).rawFill θ) ∧
    FGood p ∧ FGood q

/-- The address terms that an application compares or exchanges. -/
def Reaches (S : Schema) (a : ATm) : Prop :=
  (∃ b, Cond.ne a b ∈ S.conds ∨ Cond.ne b a ∈ S.conds ∨ Cond.above a b ∈ S.conds ∨
    Cond.above b a ∈ S.conds) ∨
  ∃ h ∈ S.lhs.holes ++ S.rhs.holes, ∃ b, Clause.cone a b ∈ h.2 ∨ Clause.cone b a ∈ h.2 ∨
    Clause.point a b ∈ h.2 ∨ Clause.point b a ∈ h.2

/-- The addresses on which a rule of the frame acts. -/
def ActsAt (V : Syn.Val) : Syn.Frame → Addr → Prop
  | .hole .., _ | .star, _ => False
  | .ax a b _, z => z = a.at V ∨ z = b.at V
  | .un _ a t, z | .wk a _ t, z | .mark a t, z => z = a.at V ∨ ActsAt V t z
  | .and a t u, z => z = a.at V ∨ ActsAt V t z ∨ ActsAt V u z
  | .mix t u, z => ActsAt V t z ∨ ActsAt V u z

/-- All these addresses are at most N digits above one on which the redex acts. -/
def Near (N : ℕ) (S : Schema) : Prop := ∀ V θ, RawInstance S V θ → ∀ a, Reaches S a →
  ∃ u z, ActsAt V S.lhs z ∧ a.at V = u ++ z ∧ u.length ≤ N

/-- c4. -/
def Qc4 : Prop := ∃ (N : ℕ) (𝓜 : List Schema), (∀ S ∈ 𝓜, S.Raw ∧ S.RawSound ∧ Near N S) ∧
  ∀ (Γ : ASeq) (p q : FPT), FProves p Γ → FProves q Γ → p.Ordinary → q.Ordinary →
    (Full.HubIso p q ↔ MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree)
      (fun a b => (∃ S ∈ 𝓜, RawApplies S a b) ∨ GenMove a b) p q)

end Raw

/-- c5.1. Soundness inside the fragment is part of `FreePresents`. -/
def Qc5Linear : Prop := ∃ 𝓜 : List Syn.Schema, (∀ S ∈ 𝓜, S.Linear ∧ S.StarFree) ∧
  Syn.FreePresents 𝓜

def Qc5Deletion : Prop := ∃ 𝓜 : List Syn.Schema, (∀ S ∈ 𝓜, S.Deletion ∧ S.StarFree) ∧
  Syn.FreePresents 𝓜

def Qc5Excision : Prop := ∃ 𝓜 : List Syn.Schema, (∀ S ∈ 𝓜, S.Excision ∧ S.StarFree) ∧
  Syn.FreePresents 𝓜

/-- A scheme as in `Weak.Full.Scheme`, where soundness is asked only for applications between
proofs in `ok`. All other fields are the same. -/
structure SchemeOn (ok : FPT → Prop) where
  Param : Type
  size : ℕ
  lhs : Param → OT
  rhs : Param → OT
  ctxVar : Param → ℕ → Prop
  explicit : Param → ℕ → ℕ
  Fills : Param → (ℕ → FPT) → Prop
  lhs_inPlace : ∀ π, (lhs π).InPlace
  lhs_rules : ∀ π, (lhs π).rules ≤ size
  rhs_rules : ∀ π, (rhs π).rules ≤ size
  explicit_le : ∀ π i, explicit π i ≤ size
  rhs_idx : ∀ π, ∀ i ∈ (rhs π).idx, i ∈ (lhs π).idx
  linear : ∀ π, ∀ i ∈ (lhs π).idx, ctxVar π i → i ∈ (rhs π).idx
  width_fill : ∀ π θ, Fills π θ → ∀ i ∈ (lhs π).idx, ¬ ctxVar π i → (θ i).width ≤ explicit π i
  transport_map : ∀ π θ, Fills π θ → ∀ i f, (i, some f) ∈ (rhs π).holes → TMap (θ i).concl f
  sound : ∀ π θ (C : Full.Context), Fills π θ →
    ok (C.plug ((lhs π).fill θ)) → ok (C.plug ((rhs π).fill θ)) →
    FGood (C.plug ((lhs π).fill θ)) → FGood (C.plug ((rhs π).fill θ)) →
    (C.plug ((lhs π).fill θ)).concl = (C.plug ((rhs π).fill θ)).concl →
    Full.Iso (C.plug ((lhs π).fill θ)) (C.plug ((rhs π).fill θ))

/-- An application of a scheme. -/
def SchemeOn.Step {ok : FPT → Prop} (S : SchemeOn ok) (p q : FPT) : Prop :=
  ∃ (π : S.Param) (θ : ℕ → FPT) (C : Full.Context), S.Fills π θ ∧
    p = C.plug ((S.lhs π).fill θ) ∧ q = C.plug ((S.rhs π).fill θ) ∧
    FGood p ∧ FGood q ∧ p.concl = q.concl

/-- Ordinary proofs of full LK without Mix. `∗` is allowed, as in Theorem N. -/
def Mixless (t : FPT) : Prop := t.MarkFree ∧ fMixes t = 0

/-- c5.4. Vertices are Mix-free, also inside holes and contexts, since they are whole proofs. The
moves are the schemes and the known generators. -/
def Qc5Transport : Prop := ∀ 𝓜 : List (SchemeOn Mixless), ∃ (Γ : ASeq) (a b : FPT),
  FProves a Γ ∧ FProves b Γ ∧ a.Ordinary ∧ b.Ordinary ∧ fMixes a = 0 ∧ fMixes b = 0 ∧
    Full.HubIso a b ∧ ¬ MixFree.PathIn (fun t => FProves t Γ ∧ Mixless t)
      (fun p q => (∃ S ∈ 𝓜, S.Step p q) ∨ GenMove p q) a b

/-- c5.5. -/
def Qc5Raw : Prop := ∃ 𝓜 : List Weak.Full.RawScheme, ∀ (Γ : ASeq) (p q : FPT), FProves p Γ →
  FProves q Γ → p.Ordinary → q.Ordinary → fMixes p = 0 → fMixes q = 0 →
    (Full.HubIso p q ↔ MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree ∧ fMixes t = 0)
      (Weak.Full.RawSchemeMove 𝓜) p q)

/-- The three ways to introduce A ∨ B. -/
inductive Intro | left | right | both

namespace Intro

def rule (A B : Formula) : Intro → URule
  | .left => .or₀ B
  | .right => .or₁ A
  | .both => .or₂

/-- The rule has the input with this digit. -/
def uses : Intro → ℕ → Prop
  | .left, d => d = 0
  | .right, d => d = 1
  | .both, d => d = 0 ∨ d = 1

/-- The rule whose inputs are those of either rule. -/
def join : Intro → Intro → Intro
  | .left, .left => .left
  | .right, .right => .right
  | _, _ => .both

end Intro

/-- The readdressing κ of G5_FULL §2. The copy c of the part d becomes copy c of a contraction at
d::x, or goes to d::x if no contraction is needed. -/
def kappa (a b : Intro) (x : Addr) (z : Addr) : Addr :=
  if h : ∃ u d c, (c = 2 ∨ c = 3) ∧ (d = 0 ∨ d = 1) ∧ z = u ++ d::c::x then
    h.choose ++ (if a.uses h.choose_spec.choose ∧ b.uses h.choose_spec.choose then
      h.choose_spec.choose_spec.choose::h.choose_spec.choose::x else h.choose_spec.choose::x)
  else z

/-- A contraction at d::x if both rules have this input. -/
def merge (a b : Intro) (d : ℕ) (x : Addr) (t : FPT) : FPT :=
  if a.uses d ∧ b.uses d then .un .ctr (d::x) t else t

/-- c6. D for the rules a and b at the copies 2 and 3, in every marked context. -/
def Qc6 (a b : Intro) : Prop := ∀ (A B : Formula) (x : Addr) (ρ : FPT) (C : Full.Context),
  FGood (.un .ctr x (.un (a.rule A B) (2::x) (.un (b.rule A B) (3::x) ρ))) →
    MarkedEq (C.plug (.un .ctr x (.un (a.rule A B) (2::x) (.un (b.rule A B) (3::x) ρ))))
      (C.plug (.un ((a.join b).rule A B) x
        (merge a b 0 x (merge a b 1 x (ρ.readdress (kappa a b x))))))

/-- c7. All vertices are marked proofs of LK*W. -/
def Qc7 : Prop := ∀ w : WPT, WGood w → MixFree.PathIn MGood
  (fun p q => LStep' (ofM p) (ofM q)) (Marked.embed w) (Marked.embed (Weak.gc w))

namespace TheoremN

/-- m digits 1 above y. -/
def ones (m : ℕ) (y : Addr) : Addr := List.replicate m 1 ++ y

/-- The roots p, p̄, y and q₁, q₂, …. -/
def pp : Addr := [0]
def pn : Addr := [1]
def yy : Addr := [2]
def qq (m : ℕ) : Addr := [m+3]

/-- The atoms d, e and b₁, b₂, …. -/
def atomD : ℕ := 0
def atomE : ℕ := 1
def atomB (m : ℕ) : ℕ := m+1

/-- Z_m of Σ_n for m + k = n. -/
def zed (m : ℕ) : ℕ → Formula
  | 0 => lit (atomB m) false
  | k+1 => .disj (lit (atomB m) false) (zed (m+1) k)

/-- ρ_m of π_n for m + k = n. -/
def rho (m : ℕ) : ℕ → WPT
  | 0 => .ax (ones m yy) (qq m) (atomB m)
  | k+1 => .un .or₂ (ones m yy) (.mix (.ax (0::ones m yy) (qq m) (atomB m)) (rho (m+1) k))

/-- π_n of G5_LOCAL §5.2, for n ≥ 1. -/
def piN (n : ℕ) : WPT :=
  .and yy (.wk (0::yy) (lit atomE false) (.ax pp pn atomD)) (rho 1 (n-1))

/-- Σ_n. -/
def sigmaN (n : ℕ) : ASeq := fun z =>
  if z = pp then some (lit atomD false) else if z = pn then some (lit atomD true)
  else if z = yy then some (.conj (lit atomE false) (zed 1 (n-1)))
  else if h : ∃ m, 1 ≤ m ∧ m ≤ n ∧ z = qq m then some (lit (atomB h.choose) true) else none

end TheoremN

/-- Proofs of LK*W without marks. `∗` is allowed, as in G5_LOCAL §5.3. They are well formed in the
sense of LK*W, so no disjunction is contracted. -/
def InWeak (t : FPT) : Prop := t.MarkFree ∧ ∃ m : MPT, m.WF ∧ t = ofM m

open TheoremN in
/-- c8. -/
def Qc8 : Prop := ∀ 𝓜 : List (SchemeOn InWeak), ∃ s : ℕ, 1 ≤ s ∧
  WProves (piN (2*s)) (sigmaN (2*s)) ∧ WProves (Weak.gc (piN (2*s))) (sigmaN (2*s)) ∧
  Weak.HubIso (piN (2*s)) (Weak.gc (piN (2*s))) ∧
  ¬ MixFree.PathIn (fun t => FProves t (sigmaN (2*s)) ∧ InWeak t)
    (fun p q => (∃ S ∈ 𝓜, S.Step p q) ∨ GenMove p q)
    (ofW (piN (2*s))) (ofW (Weak.gc (piN (2*s))))

end C

/-! ## d · The calculus G3p -/

namespace G3p

open Converse (Pos)

/-- The subformula at a position. -/
def at? : Formula → List ℕ → Option Formula
  | A, [] => some A
  | .conj A _, 0::p | .disj A _, 0::p => at? A p
  | .conj _ B, 1::p | .disj _ B, 1::p => at? B p
  | _, _ => none

/-- The subformula of a sequent at a position. -/
def look (Γ : List Formula) : Pos → Option Formula
  | [] => none
  | k::p => Γ[k]?.bind fun A => at? A p

/-- Derivations with atomic axioms. Every formula is a subformula of the conclusion and is named by
its position. An axiom is given by its positive and its negative literal. -/
inductive Der
  | ax (p q : Pos)
  | or (X : Pos) (t : Der)
  | and (X : Pos) (l r : Der)

/-- `Proves Γ S d`: d derives the sequent of the positions in S. The rules are invertible and
axioms have an arbitrary context. -/
inductive Proves (Γ : List Formula) : Set Pos → Der → Prop
  | ax {S p q a} : p ∈ S → q ∈ S → look Γ p = some (lit a false) → look Γ q = some (lit a true) →
      Proves Γ S (.ax p q)
  | or {S X A B t} : X ∈ S → look Γ X = some (disj A B) →
      Proves Γ (S \ {X} ∪ {X ++ [0], X ++ [1]}) t → Proves Γ S (.or X t)
  | and {S X A B l r} : X ∈ S → look Γ X = some (conj A B) →
      Proves Γ (S \ {X} ∪ {X ++ [0]}) l → Proves Γ (S \ {X} ∪ {X ++ [1]}) r →
      Proves Γ S (.and X l r)

/-- The positions of the formulas of the sequent. -/
def roots (Γ : List Formula) : Set Pos := {z | ∃ k < Γ.length, z = [k]}

/-- d is a derivation of Γ. -/
def Derives (Γ : List Formula) (d : Der) : Prop := Proves Γ (roots Γ) d

/-- Linear saturation, Lemma 4.6 of the paper. Its proofs have the rules ∧ and mix. An ∨ that
survives is kept. -/
inductive Sat
  | ax (p q : Pos)
  | or (X : Pos) (t : Sat)
  | and (X : Pos) (l r : Sat)
  | mix (l r : Sat)

/-- A skew of the formula at X occurs in the conclusion: some axiom has a literal in it. -/
def Sat.Has (X : Pos) : Sat → Prop
  | .ax p q => X <+: p ∨ X <+: q
  | .or _ t => t.Has X
  | .and _ l r | .mix l r => l.Has X ∨ r.Has X

/-- The saturation φ is read from. A rule ∨ disappears if a principal formula is missing. A rule ∧
becomes mix if both are missing. If exactly one is missing, then the premise in which it is
missing is kept. -/
def saturate : Der → Sat
  | .ax p q => .ax p q
  | .or X t => if (saturate t).Has (X ++ [0]) ∧ (saturate t).Has (X ++ [1])
      then .or X (saturate t) else saturate t
  | .and X l r =>
      if (saturate l).Has (X ++ [0]) then
        if (saturate r).Has (X ++ [1]) then .and X (saturate l) (saturate r) else saturate r
      else if (saturate r).Has (X ++ [1]) then saturate l else .mix (saturate l) (saturate r)

/-- The saturation uses no mix. -/
def Sat.MixFree : Sat → Prop
  | .ax .. => True
  | .or _ t => t.MixFree
  | .and _ l r => l.MixFree ∧ r.MixFree
  | .mix .. => False

/-- The axioms of a saturation. -/
def Sat.Ax : Sat → Type
  | .ax .. => Unit
  | .or _ t => t.Ax
  | .and _ l r | .mix l r => l.Ax ⊕ r.Ax

/-- The two literals of an axiom. -/
def Sat.lits : (s : Sat) → s.Ax → Pos × Pos
  | .ax p q, _ => (p,q)
  | .or _ t, i => t.lits i
  | .and _ l r, i | .mix l r, i => Sum.elim l.lits r.lits i

/-- The position of a vertex. The vertices are the literals of the axioms. -/
def Sat.pos (s : Sat) (u : s.Ax × Bool) : Pos := if u.2 then (s.lits u.1).2 else (s.lits u.1).1

/-- The edges of φ. An ∧ on X joins what lies in its left part with what lies in its right part. -/
def Sat.Edge : (s : Sat) → s.Ax × Bool → s.Ax × Bool → Prop
  | .ax .., _, _ => False
  | .or _ t, u, v => t.Edge u v
  | .and X l r, (.inl i,a), (.inr j,b) => X ++ [0] <+: l.pos (i,a) ∧ X ++ [1] <+: r.pos (j,b)
  | .and X l r, (.inr j,b), (.inl i,a) => X ++ [0] <+: l.pos (i,a) ∧ X ++ [1] <+: r.pos (j,b)
  | .and _ l _, (.inl i,a), (.inl j,b) | .mix l _, (.inl i,a), (.inl j,b) => l.Edge (i,a) (j,b)
  | .and _ _ r, (.inr i,a), (.inr j,b) | .mix _ r, (.inr i,a), (.inr j,b) => r.Edge (i,a) (j,b)
  | .mix .., (.inl _,_), (.inr _,_) | .mix .., (.inr _,_), (.inl _,_) => False

/-- φ_d ≅ φ_d′ for the saturations: a bijection of the axioms that keeps the literals, and with them
the colours, and the edges. -/
def Sat.Iso (s t : Sat) : Prop := ∃ e : s.Ax ≃ t.Ax, (∀ i, t.lits (e i) = s.lits i) ∧
  ∀ u v, s.Edge u v ↔ t.Edge (e u.1,u.2) (e v.1,v.2)

/-- Relation of d1 and d3. -/
def SamePhi (d d' : Der) : Prop := (saturate d).Iso (saturate d')

/-- Domain of d1. The saturations may use mix. -/
def DomainPhi (Γ : List Formula) (d d' : Der) : Prop := Derives Γ d ∧ Derives Γ d'

/-- The tree of the rules ∧. -/
inductive Skeleton
  | ax (p q : Pos)
  | and (X : Pos) (l r : Skeleton)

def Der.skeleton : Der → Skeleton
  | .ax p q => .ax p q
  | .or _ t => t.skeleton
  | .and X l r => .and X l.skeleton r.skeleton

/-- The formula at X is used by an axiom of d. -/
def Der.Uses (X : Pos) : Der → Prop
  | .ax p q => X <+: p ∨ X <+: q
  | .or _ t => t.Uses X
  | .and _ l r => l.Uses X ∨ r.Uses X

/-- The permutations ∨/∨ and ∧/∨ of Figure 5, and the removal of an ∨ that no axiom uses, in every
context. Backwards the last one adds such a rule. -/
inductive OrStep : Der → Der → Prop
  | orOr (X Y t) : OrStep (.or X (.or Y t)) (.or Y (.or X t))
  | andOr (X Y l r) : OrStep (.and X (.or Y l) (.or Y r)) (.or Y (.and X l r))
  | unused {X t} : ¬ t.Uses X → OrStep (.or X t) t
  | or (X) {t t'} : OrStep t t' → OrStep (.or X t) (.or X t')
  | left (X) {l l'} (r) : OrStep l l' → OrStep (.and X l r) (.and X l' r)
  | right (X l) {r r'} : OrStep r r' → OrStep (.and X l r) (.and X l r')

/-- d2. All vertices of the path are derivations of the sequent. -/
def Qd2 : Prop := ∀ (Γ : List Formula) (d d' : Der), Derives Γ d → Derives Γ d' →
  (d.skeleton = d'.skeleton ↔ MixFree.PathIn (Derives Γ) OrStep d d')

/-- t is the ∧-skeleton of a saturation without mix, with names for the axioms. The names are
different at different axioms, and `lab` gives the literals. -/
inductive Named (lab : ℕ → Pos × Pos) : Sat → Converse.Tree ℕ → Prop
  | ax (i : ℕ) : Named lab (.ax (lab i).1 (lab i).2) (.leaf i)
  | or {X s t} : Named lab s t → Named lab (.or X s) t
  | and {X l r t u} : Named lab l t → Named lab r u → Disjoint t.leafSet u.leafSet →
      Named lab (.and X l r) (.node X t u)

/-- The conjunctions of the sequent. -/
def IsAnd (Γ : List Formula) (X : Pos) : Prop := ∃ A B, look Γ X = some (conj A B)

/-- d3. -/
def Qd3 : Prop := ∀ (Γ : List Formula) (d d' : Der), Derives Γ d → Derives Γ d' →
  (saturate d).MixFree → (saturate d').MixFree →
    (SamePhi d d' ↔ ∃ lab t t', Named lab (saturate d) t ∧ Named lab (saturate d') t' ∧
      Converse.RotEq (IsAnd Γ) lab (fun _ => none) t t')

/-! ### d1, the negative verdict: schemes for G3p

The schemes of G9 §1 with the rules of G3p. A position grows at its end, so digits are appended. There are
no marks, no weakening rule and no empty proof. A context is weakened in the axioms, so a hole proves a
part T of the sequent at its place. A hole states formulas of T, positions that are not in T, and whether
T may have further formulas. This allows moves with the condition that a subderivation does not use a
formula. -/

namespace Scheme

open Syn (ATm FTm Val Cond Clause)

/-- The value of a position term. -/
def pos (V : Val) (a : ATm) : Pos := V.addr a.var ++ a.digits

/-- Frames of rules with holes. A hole may carry a substitution of positions. -/
inductive Frame
  | hole (i : ℕ) (σ : List Clause)
  | ax (a b : ATm)
  | or (a : ATm) (t : Frame)
  | and (a : ATm) (t u : Frame)

/-- A list of clauses as a map of positions. The first clause that applies is used. -/
def subst (V : Val) : List Clause → Pos → Pos
  | [], z => z
  | .cone s t :: l, z =>
    if pos V s <+: z then pos V t ++ z.drop (pos V s).length else subst V l z
  | .point s t :: l, z => if z = pos V s then pos V t else subst V l z

/-- Replace every position. -/
def _root_.PWS.LKStar.G12.G3p.Der.map (f : Pos → Pos) : Der → Der
  | .ax p q => .ax (f p) (f q)
  | .or X t => .or (f X) (t.map f)
  | .and X l r => .and (f X) (l.map f) (r.map f)

namespace Frame

def fill (V : Val) (θ : ℕ → Der) : Frame → Der
  | .hole i σ => (θ i).map (subst V σ)
  | .ax a b => .ax (pos V a) (pos V b)
  | .or a t => .or (pos V a) (t.fill V θ)
  | .and a t u => .and (pos V a) (t.fill V θ) (u.fill V θ)

def holes : Frame → List (ℕ × List Clause)
  | .hole i σ => [(i,σ)]
  | .ax .. => []
  | .or _ t => t.holes
  | .and _ t u => t.holes ++ u.holes

/-- At a place with the sequent S every hole i has a sequent that contains T i. -/
def Room (V : Val) (T : ℕ → Set Pos) : Frame → Set Pos → Prop
  | .hole i _, S => T i ⊆ S
  | .ax .., _ => True
  | .or a t, S => t.Room V T (S \ {pos V a} ∪ {pos V a ++ [0],pos V a ++ [1]})
  | .and a t u, S => t.Room V T (S \ {pos V a} ∪ {pos V a ++ [0]}) ∧
      u.Room V T (S \ {pos V a} ∪ {pos V a ++ [1]})

end Frame

/-- What a scheme says about a hole. -/
structure Hole where
  explicit : List (ATm × FTm)
  absent : List ATm
  ctx : Bool

/-- A scheme: two frames, conditions on positions and the descriptions of the holes. -/
structure Schema where
  lhs : Frame
  rhs : Frame
  conds : List Cond
  holes : ℕ → Hole

/-- The side conditions compare positions. -/
def Holds (V : Val) : Cond → Prop
  | .ne a b => pos V a ≠ pos V b
  | .above a b => pos V a <+: pos V b

/-- The sequent T fits the description of the hole. -/
def Hole.Fits (H : Hole) (Γ : List Formula) (V : Val) (T : Set Pos) : Prop :=
  (∀ e ∈ H.explicit, pos V e.1 ∈ T ∧ look Γ (pos V e.1) = some (e.2.at V)) ∧
    (∀ a ∈ H.absent, pos V a ∉ T) ∧ (H.ctx = false → ∀ z ∈ T, ∃ e ∈ H.explicit, z = pos V e.1)

/-- A derivation with a gap. -/
inductive Ctx
  | gap
  | or (X : Pos) (C : Ctx)
  | left (X : Pos) (C : Ctx) (r : Der)
  | right (X : Pos) (l : Der) (C : Ctx)

def Ctx.plug (d : Der) : Ctx → Der
  | .gap => d
  | .or X C => .or X (C.plug d)
  | .left X C r => .and X (C.plug d) r
  | .right X l C => .and X l (C.plug d)

/-- The sequent at the gap. -/
def Ctx.seq : Ctx → Set Pos → Set Pos
  | .gap, S => S
  | .or X C, S => C.seq (S \ {X} ∪ {X ++ [0],X ++ [1]})
  | .left X C _, S => C.seq (S \ {X} ∪ {X ++ [0]})
  | .right X _ C, S => C.seq (S \ {X} ∪ {X ++ [1]})

/-- An application of a scheme in a derivation of Γ. -/
def Schema.Step (S : Schema) (Γ : List Formula) (d d' : Der) : Prop :=
  ∃ (V : Val) (θ : ℕ → Der) (T : ℕ → Set Pos) (C : Ctx), (∀ c ∈ S.conds, Holds V c) ∧
    (∀ h ∈ S.lhs.holes, Proves Γ (T h.1) (θ h.1) ∧ (S.holes h.1).Fits Γ V (T h.1)) ∧
    S.lhs.Room V T (C.seq (roots Γ)) ∧
    d = C.plug (S.lhs.fill V θ) ∧ d' = C.plug (S.rhs.fill V θ) ∧ Derives Γ d ∧ Derives Γ d'

/-- Every application preserves φ. -/
def Schema.Sound (S : Schema) : Prop := ∀ Γ d d', S.Step Γ d d' → SamePhi d d'

/-- The left side has its holes in place, and the right side has no other holes. -/
def Schema.Basic (S : Schema) : Prop := (∀ h ∈ S.lhs.holes, h.2 = []) ∧
  ∀ h ∈ S.rhs.holes, ∃ k ∈ S.lhs.holes, k.1 = h.1

end Scheme

/-- d1, the negative verdict: no finite family of sound schemes is complete. -/
def Qd1None : Prop := ¬ ∃ 𝓜 : List Scheme.Schema, (∀ S ∈ 𝓜, S.Basic ∧ S.Sound) ∧
  ∀ (Γ : List Formula) (d d' : Der), DomainPhi Γ d d' →
    (SamePhi d d' ↔ MixFree.PathIn (Derives Γ) (fun a b => ∃ S ∈ 𝓜, S.Step Γ a b) d d')

end G3p

end PWS.LKStar.G12
