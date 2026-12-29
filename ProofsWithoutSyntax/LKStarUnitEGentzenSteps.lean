import ProofsWithoutSyntax.LKStarUnitEGentzenPacket

/-! Directed local schemata. The simultaneous convention commutes a
stack across ONE receiver inference, processing disjoint charges in
parallel. Both sides denote expanded ordinary binary-cut syntax.
The empty stack case distributes padding and is not a cut step. -/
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

variable {w t : Mask} {A B X Y : Formula} {p q Q r s : Code}
  {L M D E : Seq} {R : Method} {n m : ℕ}

def focus (A : Formula) (L M D : Seq) (Q p q : Code) :=
  (Code.cut A (.tensor (L ++ D).length p q) Q).triple L.length M.length D.length

inductive Layer (A : Formula) (D : Seq) (Q : Code) : Mask → Code → Code → Prop
  | one : Layer A D Q [(top,false)] .one (Code.one.fill 1 D)
  | ax (a : ℕ) : Layer A D Q [(lit a false,false),(lit a true,false)]
      (.ax a) ((Code.ax a).fill 2 D)
  | plugL (a : ℕ) : lit a false = A →
      Layer A D Q [(lit a false,true),(lit a true,false)] (.ax a) Q
  | plugR (a : ℕ) : lit a true = A →
      Layer A D Q [(lit a false,false),(lit a true,true)] (.ax a) Q
  | ex (s : Shuffle) (w : Mask) (p : Code) :
      Layer A D Q (s.act w) (.ex s p) (.ex (route s w) (packet A D Q w p))
  | wk (B : Formula) (w : Mask) (p : Code) :
      Layer A D Q ((B,false)::w) (.wk B p) (.wk B (packet A D Q w p))
  | par (X Y : Formula) (w : Mask) (p : Code) :
      Layer A D Q ((disj X Y,false)::w) (.par p)
        (.par (packet A D Q ((X,false)::(Y,false)::w) p))
  | ctr (X : Formula) (w : Mask) (p : Code) :
      Layer A D Q ((X,false)::w) (.ctr p)
        (.ctr (packet A D Q ((X,false)::(X,false)::w) p))
  | split (w : Mask) (p : Code) :
      Layer A D Q ((A,true)::w) (.ctr p) (packet A D Q ((A,true)::(A,true)::w) p)
  | mix (w t : Mask) (p q : Code) :
      Layer A D Q (w ++ t) (.mix w.length p q)
        (.fuse (rest w).length (rest t).length D.length (packet A D Q w p) (packet A D Q t q))
  | tensor (X Y : Formula) (w t : Mask) (p q : Code) :
      Layer A D Q ((conj X Y,false)::(w ++ t)) (.tensor w.length p q)
        (.rebuild (rest w).length (rest t).length D.length
          (packet A D Q ((X,false)::w) p) (packet A D Q ((Y,false)::t) q))
  | focus (X Y : Formula) (w t : Mask) (p q : Code) : conj X Y = A →
      Layer A D Q ((conj X Y,true)::(w ++ t)) (.tensor w.length p q)
        (Gentzen.focus A (rest w) (rest t) D Q
          (packet A D Q ((X,false)::w) p) (packet A D Q ((Y,false)::t) q))

/-- One typed layer of a proof context. -/
inductive Shell : Seq → Seq → (Code → Code) → Prop
  | ex {L : Seq} (s : Shuffle) : Shell L (s.act L) (Code.ex s)
  | wk {L : Seq} (A : Formula) : Shell L (A::L) (Code.wk A)
  | par {A : Formula} {B : Formula} {L : Seq} : Shell (A::B::L) (disj A B::L) Code.par
  | ctr {A : Formula} {L : Seq} : Shell (A::A::L) (A::L) Code.ctr
  | mixL {L : Seq} {M : Seq} {q : Code} : LK q M → Shell L (L ++ M) (fun p => .mix L.length p q)
  | mixR {L : Seq} {M : Seq} {p : Code} : LK p L → Shell M (L ++ M) (Code.mix L.length p)
  | tensorL {A : Formula} {B : Formula} {L : Seq} {M : Seq} {q : Code} : LK q (B::M) → Shell (A::L) (conj A B::(L ++ M)) (fun p => .tensor L.length p q)
  | tensorR {A : Formula} {B : Formula} {L : Seq} {M : Seq} {p : Code} : LK p (A::L) → Shell (B::M) (conj A B::(L ++ M)) (Code.tensor L.length p)
  | cutL {A : Formula} {L : Seq} {M : Seq} {q : Code} : LK q (A.dual::M) → Shell (A::L) (L ++ M) (fun p => .cut A p q)
  | cutR {A : Formula} {L : Seq} {M : Seq} {p : Code} : LK p (A::L) → Shell (A.dual::M) (L ++ M) (Code.cut A p)

lemma Shell.typed {C : Code → Code} (c : Shell L M C) (h : LK p L) : LK (C p) M := by
  cases c with
  | ex => exact .ex _ h
  | wk => exact .wk _ h
  | par => exact .par h
  | ctr => exact .ctr h
  | mixL k => exact .mix h k
  | mixR k => exact .mix k h
  | tensorL k => exact .tensor h k
  | tensorR k => exact .tensor k h
  | cutL k => exact .cut _ trivial h k
  | cutR k => exact .cut _ trivial k h

/-- True indicates a genuine directed cut step. Equations, exchange
of the two premises, and empty-stack administration count as false. -/
inductive Step : Bool → Seq → Code → Code → Prop
  | eqn {L : Seq} {p : Code} {q : Code} : Convert L p q → Step false L p q
  | turn {p : Code} {A : Formula} {L : Seq} {q : Code} {M : Seq} : LK p (A::L) → LK q (A.dual::M) →
      Step false (L ++ M) (.cut A p q) ((Code.cut A.dual q p).roll M.length L.length)
  | dropL {p : Code} {L : Seq} {q : Code} {A : Formula} {M : Seq} : Free p L → Free q (A.dual::M) →
      Step true (L ++ M) (.cut A (.wk A p) q) (p.fill L.length M)
  | dropR {p : Code} {A : Formula} {L : Seq} {q : Code} {M : Seq} : Free p (A::L) → Free q M →
      Step true (L ++ M) (.cut A p (.wk A.dual q)) (q.pad L)
  | layer {w : Mask} {A : Formula} {p : Code} {Q : Code} {D : Seq} {r : Code} : Charged A w → Free p (source w) → Free Q (A.dual::D) →
      Layer A D Q w p r → LK r (rest w ++ D) →
      Step (busy w) (rest w ++ D) (packet A D Q w p) r
  | first {p : Code} {X : Formula} {L : Seq} {q : Code} {Y : Formula} {M : Seq} {s : Code} {D : Seq} : Free p (X::L) → Free q (Y::M) → Free s (X.dual::Y.dual::D) →
      Step true (L ++ M ++ D) (.cut (conj X Y) (.tensor L.length p q) (.par s))
        ((Code.cut Y q ((Code.cut X p s).pivot L.length)).roll M.length L.length)
  | second {p : Code} {X : Formula} {L : Seq} {q : Code} {Y : Formula} {M : Seq} {s : Code} {D : Seq} : Free p (X::L) → Free q (Y::M) → Free s (X.dual::Y.dual::D) →
      Step true (L ++ M ++ D) (.cut (conj X Y) (.tensor L.length p q) (.par s))
        (.cut X p ((Code.cut Y q (.ex .swap s)).pivot M.length))
  | under {L : Seq} {M : Seq} {p : Code} {q : Code} {C : Code → Code} {b : Bool} : Shell L M C → Step b L p q → Step b M (C p) (C q)

theorem Step.typed {b : Bool} (e : Step b L p q) : LK p L ∧ LK q L := by
  induction e with
  | eqn h => exact ⟨h.src.admitCuts,h.dst.admitCuts⟩
  | @turn p A L q M h g =>
    exact ⟨.cut _ trivial h g,(Judges.cut A.dual trivial g (by simpa using h)).swap⟩
  | dropL h g => exact ⟨.cut _ trivial (.wk _ h.admitCuts) g.admitCuts,(h.fill _).admitCuts⟩
  | dropR h g => exact ⟨.cut _ trivial h.admitCuts (.wk _ g.admitCuts),(g.pad _).admitCuts⟩
  | layer c h g _ t => exact ⟨packet_typed c h g,t⟩
  | @first p X L q Y M s D h g f =>
    have t := (Judges.cut X trivial h.admitCuts f.admitCuts).pivot
    have k := Judges.cut Y trivial g.admitCuts t
    rw [← List.append_assoc] at k
    exact ⟨.cut _ trivial (.tensor h.admitCuts g.admitCuts) (.par f.admitCuts),k.roll⟩
  | @second p X L q Y M s D h g f =>
    have a : LK (.ex .swap s) (Y.dual::X.dual::D) := f.admitCuts.ex .swap
    have t := (Judges.cut Y trivial g.admitCuts a).pivot
    refine ⟨.cut _ trivial (.tensor h.admitCuts g.admitCuts) (.par f.admitCuts),?_⟩
    rw [List.append_assoc]
    exact .cut X trivial h.admitCuts t
  | under c _ i => exact ⟨c.typed i.1,c.typed i.2⟩

end PWS.LKStar.Units.Structural.Gentzen
