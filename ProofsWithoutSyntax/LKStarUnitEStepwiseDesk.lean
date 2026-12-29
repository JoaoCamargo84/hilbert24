import ProofsWithoutSyntax.LKStarUnitEStepwiseAim

/-! # A term with one active cut

A stable term has ordinary proofs at its leaves. During a phase one
cut with two leaves is replaced by a body, and all other cuts stay
where they are. The control data are the position of that cut, the
order of its sockets and the state inside. Erasure gives the term of
G8e, and every move is one of its motions or changes control only. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing Drop Plain)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Compound (Frame)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {E : Type} {Ξ Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {L M : Seq}

/-- A cut whose two premises are finished, with the order in which the
body lists the remaining sockets. -/
structure Core (E : Type) where
  edge : E
  Γ : ASeq
  Δ : ASeq
  Ω : ASeq
  i : Addr
  j : Addr
  A : Formula
  frame : Frame Γ Δ Ω i j A
  inc : Perm.Incomp Ω
  xs : List Addr
  ys : List Addr
  L : Seq
  M : Seq
  p : Paper Γ
  q : Paper Δ
  left : Boundary Γ (i::xs) (A::L)
  right : Boundary Δ (j::ys) (A.dual::M)
  out : Boundary Ω (xs ++ ys) (L ++ M)

def Core.term (k : Core E) : Term E k.Ω := .cut k.edge k.frame k.inc (.leaf k.p) (.leaf k.q)

/-- A term with one hole. All cuts on the way to the hole are pending. -/
inductive Hole (E : Type) (Ξ : ASeq) : ASeq → Type
  | here : Hole E Ξ Ξ
  | left {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (e : E) (f : Frame Γ Δ Ω i j A)
      (o : Perm.Incomp Ω) (C : Hole E Ξ Γ) (q : Term E Δ) : Hole E Ξ Ω
  | right {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (e : E) (f : Frame Γ Δ Ω i j A)
      (o : Perm.Incomp Ω) (p : Term E Γ) (C : Hole E Ξ Δ) : Hole E Ξ Ω

def Hole.fill {Ξ : ASeq} : {Γ : ASeq} → Hole E Ξ Γ → Term E Ξ → Term E Γ
  | _,.here,t => t
  | _,.left e f o C q,t => .cut e f o (C.fill t) q
  | _,.right e f o p C,t => .cut e f o p (C.fill t)

/-- Put a hole into the hole of another term. -/
def Hole.comp {Θ Ξ : ASeq} : {Γ : ASeq} → Hole E Ξ Γ → Hole E Θ Ξ → Hole E Θ Γ
  | _,.here,F => F
  | _,.left e f o C q,F => .left e f o (C.comp F) q
  | _,.right e f o p C,F => .right e f o p (C.comp F)

lemma Hole.fill_comp {Θ : ASeq} (C : Hole E Ξ Γ) (F : Hole E Θ Ξ) (t : Term E Θ) :
    (C.comp F).fill t = C.fill (F.fill t) := by
  induction C with
  | here => rfl
  | left e f o C q i => simp only [comp,fill,i]
  | right e f o p C i => simp only [comp,fill,i]

lemma motion_fill {wl b : Bool} {t s : Term E Ξ} (C : Hole E Ξ Γ) (h : Motion wl b t s) :
    Motion wl b (C.fill t) (C.fill s) := by
  induction C with
  | here => exact h
  | left e f o _ q i => exact .left e f o q i
  | right e f o p _ i => exact .right e f o p i

/-! ## The syntactic system -/

/-- A stable term, or a term in which one cut is being reduced. When the body is
finished its proof is settled before the phase closes. In LK*W twins are merged there. -/
inductive Desk (E : Type) (Γ : ASeq) : Type
  | rest (t : Term E Γ)
  | busy (k : Core E) (C : Hole E k.Ω Γ) (c : Ctl) (h : Fine c k.L k.M)
  | settle (k : Core E) (C : Hole E k.Ω Γ) (r : Paper k.Ω)

/-- Erasure to the actual term of G8e. -/
def Desk.term : Desk E Γ → Term E Γ
  | .rest t => t
  | .busy k C c h => C.fill (.body k.out c.code h.typed)
  | .settle _ C r => C.fill (.leaf r)

/-- What both sides can observe. The names of the edges mark the ends
of a phase. Everything else of the outer tree is visible at a stable
state only. -/
inductive Sign (E : Type)
  | tau
  | enter (e : E)
  | work (k : Label)
  | read (e : E)
  | merge
  | leave (e : E)

/-- The visible names. The box of a literal edge has no link for a rule
that a packet crosses, so only the start and the copies are visible. -/
def loud : Formula → Label → Prop
  | .lit _ _,k => k = .drop ∨ k = .plug ∨ ∃ o, k = .take o
  | _,k => k ≠ .silent

def seen (A : Formula) (k : Label) : Sign E := if loud A k then .work k else .tau

/-- Moves of the strategy on a whole term. The first index is the
direction flag of G8e. The parameter is true in LK*W. -/
inductive Turn {E : Type} {Γ : ASeq} (wl : Bool) : Bool → Sign E → Desk E Γ → Desk E Γ → Prop
  /- An equation on one ordinary proof, before or after a phase. -/
  | eqn {Ξ : ASeq} (C : Hole E Ξ Γ) {p q : Paper Ξ} : Related p q →
      Turn wl false .tau (.rest (C.fill (.leaf p))) (.rest (C.fill (.leaf q)))
  | enter (k : Core E) (C : Hole E k.Ω Γ) {a b : Code} (ha : Free a (k.A::k.L))
      (hb : Free b (k.A.dual::k.M)) : k.p = k.left.print ha → k.q = k.right.print hb →
      Turn wl false (.enter k.edge) (.rest (C.fill k.term))
        (.busy k C (.cut k.A k.L k.M a b) (.cut ha hb))
  | work (k : Core E) (C : Hole E k.Ω Γ) {l : Label} {c c' : Ctl} (h : Fine c k.L k.M)
      (h' : Fine c' k.L k.M) : Go l c c' →
      Turn wl l.flag (seen k.A l) (.busy k C c h) (.busy k C c' h')
  /- The finished body is read as an ordinary proof. -/
  | read (k : Core E) (C : Hole E k.Ω Γ) {r : Code} (h : Fine (.done r) k.L k.M)
      (g : Free r (k.L ++ k.M)) :
      Turn wl false (.read k.edge) (.busy k C (.done r) h) (.settle k C (k.out.print g))
  | tidy (k : Core E) (C : Hole E k.Ω Γ) {p q : Paper k.Ω} : Related p q →
      Turn wl false .tau (.settle k C p) (.settle k C q)
  /- One truth axiom is merged with a twin. -/
  | merge (k : Core E) (C : Hole E k.Ω Γ) {xs : List Addr} {L : Seq} {a b : Code}
      (u : Boundary k.Ω xs L) (h : Clean a L) (g : Clean b L) : wl = true → Trim L a b →
      Turn wl false .merge (.settle k C (u.print h.free)) (.settle k C (u.print g.free))
  /- In LK*W the phase closes with a proof of LK*W. -/
  | leave (k : Core E) (C : Hole E k.Ω Γ) {r : Paper k.Ω} : (wl = true → Strict r) →
      Turn wl false (.leave k.edge) (.settle k C r) (.rest (C.fill (.leaf r)))

variable {wl b : Bool} {l : Sign E} {x y : Desk E Γ}


/-- Every move is one motion of G8e with the same flag, or it changes
only control data and leaves the term as it is. -/
theorem Turn.erase (h : Turn wl b l x y) :
    Motion wl b x.term y.term ∨ (b = false ∧ x.term = y.term) := by
  cases h with
  | eqn C h => exact .inl (motion_fill C (.eqn h))
  | enter k C ha hb e f =>
    refine .inl (motion_fill C ?_)
    rw [Core.term,e,f]
    exact .enter k.edge k.frame k.inc k.left k.right k.out ha hb
  | work k C h h' g =>
    rcases g.implements h with s|⟨f,e⟩
    · exact .inl (motion_fill C (.inside k.out s))
    · refine .inr ⟨f,?_⟩
      simp only [Desk.term]
      congr 2
      exact e.symm
  | read k C h g => exact .inl (motion_fill C (.leave k.out g))
  | tidy _ C h => exact .inl (motion_fill C (.eqn h))
  | merge _ C u h g e t => exact .inl (motion_fill C (.trim u h g e t))
  | leave => exact .inr ⟨rfl,rfl⟩

end PWS.LKStar.Units.Structural.Stepwise
