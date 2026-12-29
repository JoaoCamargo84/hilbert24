import ProofsWithoutSyntax.LKStarUnitEGentzenCount
import ProofsWithoutSyntax.LKStarUnitEGentzenTrim
import ProofsWithoutSyntax.LKStarUnitEGentzenPhase

/-! Addressed LK with cuts. The full ordinary syntax is retained
literally in leaves. A body is list notation at a fixed boundary.
Every constructor is typed at its very conclusion. -/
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

variable {Γ Δ Ω : ASeq} {i j : Addr} {A B : Formula} {Z : Annals Ω}
  {f : Frame Γ Δ Ω i j A} {p p' : Paper Γ} {q q' : Paper Δ} {r r' : Paper Ω}
  {xs ys zs : List Addr} {a b c : Code} {L M : Seq} {l m : Rows}
  {E : Type} {e : E} {w : Bool}

inductive Term (E : Type) : ASeq → Type
  | leaf {Γ : ASeq} (p : Paper Γ) : Term E Γ
  | body {Γ : ASeq} {xs : List Addr} {L : Seq}
      (u : Boundary Γ xs L) (a : Code) (h : LK a L) : Term E Γ
  | cut {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}
      (e : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
      (p : Term E Γ) (q : Term E Δ) : Term E Ω

variable {t t' : Term E Γ} {s s' : Term E Δ} {z : Term E Ω}

def Term.cuts : {Γ : ASeq} → Term E Γ → ℕ
  | _,.leaf _ => 0
  | _,.body _ a _ => a.cuts
  | _,.cut _ _ _ t s => t.cuts + s.cuts + 1

theorem Term.boundary : {Γ : ASeq} → (_t : Term E Γ) → Perm.Incomp Γ
  | _,.leaf p => p.proves.2.2
  | _,.body u _ _ => u.inc
  | _,.cut _ _ o _ _ => o

def Term.read : {Γ : ASeq} → (t : Term E Γ) → t.cuts = 0 → Paper Γ
  | _,.leaf p,_ => p
  | _,.body u _ h,k => u.print (h.free_iff.mpr k)
  | _,.cut _ _ _ _ _,k => by simp [Term.cuts] at k

def Term.cp (t : Term E Γ) (h : t.cuts = 0) := (t.read h).cp

theorem embed_iff (t : FPT) :
    (∃ p : Paper Γ, (Term.leaf (E:=E) p).cuts = 0 ∧ p.tree = t) ↔
      FProves t Γ ∧ t.Ordinary := by
  constructor
  · rintro ⟨p,_,rfl⟩; exact ⟨p.proves,p.ord⟩
  · rintro ⟨h,o⟩; exact ⟨⟨t,h,o⟩,rfl,rfl⟩

theorem embed_cp (p : Paper Γ) :
    (Term.leaf (E:=E) p).cp rfl = Weak.Full.toCombinatorialProof p.proves p.ord := rfl

theorem reflect_free (h : t.cuts = 0) :
    ∃ (u : FPT) (a : FProves u Γ) (b : u.Ordinary),
      (t.read h).tree = u ∧ t.cp h = Weak.Full.toCombinatorialProof a b :=
  ⟨_,(t.read h).proves,(t.read h).ord,rfl,rfl⟩

/-- The only changes of presentation are enter and leave. A body stores
its address list throughout a phase. The parameter w is true in LK*W, which
has the extra rule trim on ordinary proofs without garbage. The second bit
marks the directed cut steps, in either calculus. -/
inductive Motion {E : Type} (w : Bool) : {Γ : ASeq} → Bool → Term E Γ → Term E Γ → Prop
  | eqn {Γ : ASeq} {p q : Paper Γ} : Related p q → Motion w false (.leaf p) (.leaf q)
  | trim {Γ : ASeq} {xs : List Addr} {L : Seq} {a b : Code} (u : Boundary Γ xs L)
      (h : Clean a L) (g : Clean b L) : w = true → Trim L a b →
      Motion w false (.leaf (u.print h.free)) (.leaf (u.print g.free))
  | enter {Γ : ASeq} {Δ : ASeq} {Ω : ASeq} {i : Addr} {j : Addr} {A : Formula} {xs : List Addr} {ys : List Addr} {L : Seq} {M : Seq} {a : Code} {b : Code}
      (e : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
      (u : Boundary Γ (i::xs) (A::L)) (v : Boundary Δ (j::ys) (A.dual::M))
      (z : Boundary Ω (xs ++ ys) (L ++ M)) (h : Free a (A::L)) (g : Free b (A.dual::M)) :
      Motion w false (.cut e f o (.leaf (u.print h)) (.leaf (v.print g)))
        (.body z (.cut A a b) (.cut A trivial h.admitCuts g.admitCuts))
  | inside {Γ : ASeq} {xs : List Addr} {L : Seq} {a : Code} {b : Code} {k : Bool} (u : Boundary Γ xs L) (h : Step k L a b) :
      Motion w k (.body u a h.typed.1) (.body u b h.typed.2)
  | leave {Γ : ASeq} {xs : List Addr} {L : Seq} {a : Code} (u : Boundary Γ xs L) (h : Free a L) :
      Motion w false (.body u a h.admitCuts) (.leaf (u.print h))
  | left {Γ : ASeq} {Δ : ASeq} {Ω : ASeq} {i : Addr} {j : Addr} {A : Formula} {k : Bool} (e : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
      {p q : Term E Γ} (r : Term E Δ) : Motion w k p q → Motion w k (.cut e f o p r) (.cut e f o q r)
  | right {Γ : ASeq} {Δ : ASeq} {Ω : ASeq} {i : Addr} {j : Addr} {A : Formula} {k : Bool} (e : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
      (p : Term E Γ) {q r : Term E Δ} : Motion w k q r → Motion w k (.cut e f o p q) (.cut e f o p r)

inductive Travel {E : Type} (w : Bool) {Γ : ASeq} : Term E Γ → Term E Γ → Prop
  | refl {t : Term E Γ} : Travel w t t
  | one {k : Bool} {t : Term E Γ} {s : Term E Γ} : Motion w k t s → Travel w t s
  | trans {t : Term E Γ} {s : Term E Γ} {r : Term E Γ} : Travel w t s → Travel w s r → Travel w t r

def Directed (w : Bool) (t s : Term E Γ) := ∃ u v, Travel w t u ∧ Motion w true u v ∧ Travel w v s

/-- Every step of the full calculus is a step of the weak one. -/
theorem Motion.mono {k : Bool} (h : Motion false k t t') : Motion w k t t' := by
  induction h with
  | eqn h => exact .eqn h
  | trim _ _ _ h => cases h
  | enter e f o u v z h g => exact .enter e f o u v z h g
  | inside u h => exact .inside u h
  | leave u h => exact .leave u h
  | left e f o r _ i => exact .left e f o r i
  | right e f o p _ i => exact .right e f o p i

lemma Directed.travel (h : Directed w t t') : Travel w t t' := by
  obtain ⟨u,v,d,k,g⟩ := h
  exact d.trans ((Travel.one k).trans g)

lemma Travel.left (e : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (s : Term E Δ) (h : Travel w t t') : Travel w (.cut e f o t s) (.cut e f o t' s) := by
  induction h with
  | refl => exact .refl
  | one k => exact .one (.left _ _ _ _ k)
  | trans _ _ a b => exact a.trans b

lemma Travel.right (e : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (t : Term E Γ) (h : Travel w s s') : Travel w (.cut e f o t s) (.cut e f o t s') := by
  induction h with
  | refl => exact .refl
  | one k => exact .one (.right _ _ _ _ k)
  | trans _ _ a b => exact a.trans b

lemma Directed.left (e : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (s : Term E Δ) (h : Directed w t t') : Directed w (.cut e f o t s) (.cut e f o t' s) := by
  obtain ⟨_,_,a,b,c⟩ := h
  exact ⟨_,_,a.left e f o s,.left _ _ _ _ b,c.left e f o s⟩

lemma Directed.right (e : E) (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (t : Term E Γ) (h : Directed w s s') : Directed w (.cut e f o t s) (.cut e f o t s') := by
  obtain ⟨_,_,a,b,c⟩ := h
  exact ⟨_,_,a.right e f o t,.right _ _ _ _ b,c.right e f o t⟩

theorem Walk.inside (u : Boundary Γ xs L) (h : Walk L a b) :
    Travel w (Term.body (E:=E) u a h.typed.1) (.body u b h.typed.2) := by
  induction h with
  | refl => exact .refl
  | one k => exact .one (.inside _ k)
  | trans _ _ i j => exact i.trans j

theorem Elim.expands (h : Elim f p q r) (e : E) (o : Perm.Incomp Ω) :
    Directed w (.cut e f o (.leaf p) (.leaf q)) (.leaf r) := by
  obtain ⟨xs,ys,L,M,a,b,c,u,v,z,ha,hb,hc,d,g,k,j⟩ := h
  obtain ⟨i,l,s,m,t⟩ := (solve_path k ha.free hb.free).2
  exact ⟨_,_,(Travel.one (.left e f o (.leaf q) (.eqn d))).trans
    ((Travel.one (.right e f o _ (.eqn g))).trans
    ((Travel.one (.enter e f o u v z ha.free hb.free)).trans (s.inside z))),
    .inside z m,(t.inside z).trans ((Travel.one (.leave z hc)).trans (.one (.eqn j)))⟩

end PWS.LKStar.Units.Structural.Gentzen
