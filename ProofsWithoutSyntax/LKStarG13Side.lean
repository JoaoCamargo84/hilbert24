import ProofsWithoutSyntax.LKStarG13SidePass
import ProofsWithoutSyntax.LKStarG12Side
import ProofsWithoutSyntax.LKStarG12Twins

/-!
# F1 · Side rules and cuts, the twelve answers

A weakening, a contraction or a rule for ∨ on side formulas of either premise can be performed after
the cut, with the same values. `Passes` states the three equations for one calculus. The four theorems
are full LK and LK*W, without and with ⊤ and ⊥. In LK*W both sides are derivations of LK*W.
-/

noncomputable section

namespace PWS.LKStar.G13

/-! ## Without units -/

open PWS.LKStar.Formula Gentzen Derivation

/-- The three equations of F1. `T p L` says that p is a derivation of L, `C` which formulas the
calculus contracts, and `S L p q` that two derivations of L have the same values. -/
structure Passes (T : Code → Seq → Prop) (C : Formula → Prop) (S : Seq → Code → Code → Prop) :
    Prop where
  weakening : ∀ (A B : Formula) (L M : Seq) (p q : Code), T p (A::L) → T q (A.dual::M) →
    S (B::(L ++ M)) (.cut A (.ex .swap (.wk B p)) q) (.wk B (.cut A p q)) ∧
    S (L ++ B::M) (.cut A p (.ex .swap (.wk B q))) (.ex (.roll 1 L.length) (.wk B (.cut A p q)))
  contraction : ∀ (A B : Formula) (L M : Seq) (p q : Code), C B →
    (T p (A::B::B::L) → T q (A.dual::M) →
      S (B::(L ++ M)) (.cut A (.ex .swap (.ctr (.ex (.roll 1 2) p))) q) (.ctr (.cut A p q))) ∧
    (T p (A::L) → T q (A.dual::B::B::M) →
      S (L ++ B::M) (.cut A p (.ex .swap (.ctr (.ex (.roll 1 2) q))))
        (.ex (.roll 1 L.length) (.ctr (.ex (.roll L.length 2) (.cut A p q)))))
  disjunction : ∀ (A B B' : Formula) (L M : Seq) (p q : Code),
    (T p (A::B::B'::L) → T q (A.dual::M) →
      S (disj B B'::(L ++ M)) (.cut A (.ex .swap (.par (.ex (.roll 1 2) p))) q)
        (.par (.cut A p q))) ∧
    (T p (A::L) → T q (A.dual::B::B'::M) →
      S (L ++ disj B B'::M) (.cut A p (.ex .swap (.par (.ex (.roll 1 2) q))))
        (.ex (.roll 1 L.length) (.par (.ex (.roll L.length 2) (.cut A p q)))))

/-- **F1 in full LK without units.** -/
theorem f1_full : Passes LK (fun _ => True) Same where
  weakening := G12.b1_weakening
  contraction := fun A B L M p q _ => G12.b1_contraction A B L M p q
  disjunction := G12.b1_or

/-- The derivations of LK*W with Mix and cuts. Only literals and conjunctions are contracted. -/
inductive Thin : Code → Seq → Prop
  | ax (a : ℕ) : Thin (.ax a) [lit a false,lit a true]
  | ex (s : Shuffle) {p : Code} {l : Seq} : Thin p l → Thin (.ex s p) (s.act l)
  | wk (A : Formula) {p : Code} {l : Seq} : Thin p l → Thin (.wk A p) (A::l)
  | par {p : Code} {l : Seq} {A B : Formula} : Thin p (A::B::l) → Thin (.par p) (disj A B::l)
  | ctr {p : Code} {l : Seq} {A : Formula} :
      Perm.contractible A = true → Thin p (A::A::l) → Thin (.ctr p) (A::l)
  | tensor {p q : Code} {l m : Seq} {A B : Formula} :
      Thin p (A::l) → Thin q (B::m) → Thin (.tensor l.length p q) (conj A B::(l ++ m))
  | mix {p q : Code} {l m : Seq} : Thin p l → Thin q m → Thin (.mix l.length p q) (l ++ m)
  | cut {p q : Code} {l m : Seq} (A : Formula) :
      Thin p (A::l) → Thin q (A.dual::m) → Thin (.cut A p q) (l ++ m)

theorem Thin.judges {p : Code} {L : Seq} (h : Thin p L) : LK p L := by
  induction h with
  | ax a => exact .ax a
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr _ _ i => exact .ctr i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut A _ _ i j => exact .cut A trivial i j

/-- Two derivations of LK*W with the same values. -/
def ThinSame (L : Seq) (p q : Code) : Prop := Thin p L ∧ Thin q L ∧ Same L p q

variable {A B B' : Formula} {L M : Seq} {p q : Code}

lemma Thin.front (h : Thin p (A::B::B'::L)) : Thin (.ex (.roll 1 2) p) (B::B'::A::L) := by
  have h := Thin.ex (.roll 1 2) h
  rwa [G12.Pass.act_front] at h
lemma Thin.swap (h : Thin p (B::A::L)) : Thin (.ex .swap p) (A::B::L) := .ex .swap h
lemma Thin.back (h : Thin p (L ++ B::B'::M)) : Thin (.ex (.roll L.length 2) p) (B::B'::(L ++ M)) := by
  have h := Thin.ex (.roll L.length 2) h
  rwa [show L ++ B::B'::M = L ++ ([B,B'] ++ M) from rfl,G12.Pass.act_roll 2 [B,B'] rfl L M _ rfl] at h
lemma Thin.home (h : Thin p (B::(L ++ M))) : Thin (.ex (.roll 1 L.length) p) (L ++ B::M) := by
  have h := Thin.ex (.roll 1 L.length) h
  rwa [show B::(L ++ M) = [B] ++ (L ++ M) from rfl,G12.Pass.act_roll _ L rfl [B] M 1 rfl] at h

/-- **F1 in LK*W without units.** -/
theorem f1_weak : Passes Thin (fun B => Perm.contractible B = true) ThinSame where
  weakening A B L M p q a b :=
    have e := f1_full.weakening A B L M p q a.judges b.judges
    ⟨⟨.cut A (a.wk B).swap b,(Thin.cut A a b).wk B,e.1⟩,
      ⟨.cut A a (b.wk B).swap,((Thin.cut A a b).wk B).home,e.2⟩⟩
  contraction A B L M p q c :=
    have e := f1_full.contraction A B L M p q trivial
    ⟨fun a b => ⟨.cut A (Thin.ctr c a.front).swap b,.ctr c (.cut (l:=B::B::L) A a b),e.1 a.judges b.judges⟩,
      fun a b => ⟨.cut A a (Thin.ctr c b.front).swap,(Thin.ctr c (Thin.cut A a b).back).home,
        e.2 a.judges b.judges⟩⟩
  disjunction A B B' L M p q :=
    have e := f1_full.disjunction A B B' L M p q
    ⟨fun a b => ⟨.cut A (Thin.par a.front).swap b,.par (.cut (l:=B::B'::L) A a b),e.1 a.judges b.judges⟩,
      fun a b => ⟨.cut A a (Thin.par b.front).swap,(Thin.par (Thin.cut A a b).back).home,
        e.2 a.judges b.judges⟩⟩

end PWS.LKStar.G13

/-! ## With units -/

namespace PWS.LKStar.Units.G13

open PWS.LKStar.Units.Formula Structural.Gentzen Structural.Derivation Structural.Pass
open PWS.LKStar.Gentzen (Shuffle)

/-- `G13.Passes` for derivations with ⊤ and ⊥. -/
structure Passes (T : Code → Seq → Prop) (C : Formula → Prop) (S : Seq → Code → Code → Prop) :
    Prop where
  weakening : ∀ (A B : Formula) (L M : Seq) (p q : Code), T p (A::L) → T q (A.dual::M) →
    S (B::(L ++ M)) (.cut A (.ex .swap (.wk B p)) q) (.wk B (.cut A p q)) ∧
    S (L ++ B::M) (.cut A p (.ex .swap (.wk B q))) (.ex (.roll 1 L.length) (.wk B (.cut A p q)))
  contraction : ∀ (A B : Formula) (L M : Seq) (p q : Code), C B →
    (T p (A::B::B::L) → T q (A.dual::M) →
      S (B::(L ++ M)) (.cut A (.ex .swap (.ctr (.ex (.roll 1 2) p))) q) (.ctr (.cut A p q))) ∧
    (T p (A::L) → T q (A.dual::B::B::M) →
      S (L ++ B::M) (.cut A p (.ex .swap (.ctr (.ex (.roll 1 2) q))))
        (.ex (.roll 1 L.length) (.ctr (.ex (.roll L.length 2) (.cut A p q)))))
  disjunction : ∀ (A B B' : Formula) (L M : Seq) (p q : Code),
    (T p (A::B::B'::L) → T q (A.dual::M) →
      S (disj B B'::(L ++ M)) (.cut A (.ex .swap (.par (.ex (.roll 1 2) p))) q)
        (.par (.cut A p q))) ∧
    (T p (A::L) → T q (A.dual::B::B'::M) →
      S (L ++ disj B B'::M) (.cut A p (.ex .swap (.par (.ex (.roll 1 2) q))))
        (.ex (.roll 1 L.length) (.par (.ex (.roll L.length 2) (.cut A p q)))))

/-- **F1 in full LK with units.** -/
theorem f1_full : Passes LK (fun _ => True) (Same false) where
  weakening := fun _ _ _ _ _ _ => Structural.Pass.weakening
  contraction := fun _ B _ _ _ _ _ => ⟨left_all (ctr_fits B),right_all (ctr_fits B)⟩
  disjunction := fun _ B C _ _ _ _ => ⟨left_all (par_fits B C),right_all (par_fits B C)⟩

/-- Two derivations of LK*W with the same values in LK*W, where equal truth axioms are merged. -/
def SlimSame (L : Seq) (p q : Code) : Prop := Slim True p L ∧ Slim True q L ∧ Same true L p q

variable {A B B' : Formula} {L M : Seq} {p q : Code}

/-- The values in LK*W are the collapsed values of full LK, so an equation of full LK between
derivations of LK*W holds in LK*W. -/
theorem slim_same (a : Slim True p L) (b : Slim True q L) (e : Same false L p q) : SlimSame L p q :=
  ⟨a,b,a.judges,b.judges,fun F => by
    rw [PWS.LKStar.G12.b2 p L F a,PWS.LKStar.G12.b2 q L F b]
    exact exists_congr fun G => and_congr_left fun _ => e.all G⟩

lemma slim_front (h : Slim True p (A::B::B'::L)) : Slim True (.ex (.roll 1 2) p) (B::B'::A::L) := by
  have h := Slim.ex (.roll 1 2) h
  rwa [act_front] at h
lemma slim_swap (h : Slim True p (B::A::L)) : Slim True (.ex .swap p) (A::B::L) := .ex .swap h
lemma slim_back (h : Slim True p (L ++ B::B'::M)) :
    Slim True (.ex (.roll L.length 2) p) (B::B'::(L ++ M)) := by
  have h := Slim.ex (.roll L.length 2) h
  rwa [show L ++ B::B'::M = L ++ ([B,B'] ++ M) from rfl,act_roll 2 [B,B'] rfl L M _ rfl] at h
lemma slim_home (h : Slim True p (B::(L ++ M))) :
    Slim True (.ex (.roll 1 L.length) p) (L ++ B::M) := by
  have h := Slim.ex (.roll 1 L.length) h
  rwa [show B::(L ++ M) = [B] ++ (L ++ M) from rfl,act_roll _ L rfl [B] M 1 rfl] at h

/-- **F1 in LK*W with units.** -/
theorem f1_weak : Passes (Slim True) Thick SlimSame where
  weakening A B L M p q a b :=
    have e := f1_full.weakening A B L M p q a.judges b.judges
    ⟨slim_same (.cut A trivial (slim_swap (a.wk B)) b) ((Slim.cut A trivial a b).wk B) e.1,
      slim_same (.cut A trivial a (slim_swap (b.wk B)))
        (slim_home ((Slim.cut A trivial a b).wk B)) e.2⟩
  contraction A B L M p q c :=
    have e := f1_full.contraction A B L M p q trivial
    ⟨fun a b => slim_same (.cut A trivial (slim_swap (.ctr c (slim_front a))) b)
        (.ctr c (.cut (l:=B::B::L) A trivial a b)) (e.1 a.judges b.judges),
      fun a b => slim_same (.cut A trivial a (slim_swap (.ctr c (slim_front b))))
        (slim_home (.ctr c (slim_back (.cut A trivial a b)))) (e.2 a.judges b.judges)⟩
  disjunction A B B' L M p q :=
    have e := f1_full.disjunction A B B' L M p q
    ⟨fun a b => slim_same (.cut A trivial (slim_swap (.par (slim_front a))) b)
        (.par (.cut (l:=B::B'::L) A trivial a b)) (e.1 a.judges b.judges),
      fun a b => slim_same (.cut A trivial a (slim_swap (.par (slim_front b))))
        (slim_home (.par (slim_back (.cut A trivial a b)))) (e.2 a.judges b.judges)⟩

end PWS.LKStar.Units.G13
