import ProofsWithoutSyntax.LKStarFExcEq

/-! # Directed local moves for full proofs (Theorem L_F, part 1)

`LRule` lists the local rules O1–O4 and M1–M5 of `G5_LOCAL.md` and
`G5_FULL.md` §3 on full proofs: every rule of `Full.Rule` except E and D.
O2 acts on any formula, M2(b) on contraction on any formula and M4 also on
compound identities. `LStep` applies one of them, with a well-formed redex, in
an arbitrary (possibly marked) context, and `LRed` is the reflexive-transitive
closure. Every `LStep` is a `Step.localRule` in a context (`LStep.step`).

The rest of the file ports `LKStarMPads` and `LKStarMRebuild` to full proofs
with directed reductions: weakening stacks (`Pads`), normal forms modulo a
stack (`Normal`) and the rebuilding lemmas, including contraction on any
formula (`normal_ctr`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type} {p q t u v w : FPT} {x y z : Addr} {A B : Formula} {r : URule}
  {a b : Part ι}

/-- The local rules O1–O4 and M1–M5: every full rule except E and D. -/
inductive LRule : FPT → FPT → Prop where
  | o2 {x : Addr} {A : Formula} {p : FPT} {d c : ℕ} (b : Copies d c) :
      LRule (.un .ctr x (.wk (d::x) A p)) (p.readdress (dropCopy x c))
  | ww {x : Addr} {y : Addr} {A : Formula} {B : Formula} {p : FPT} :
      LRule (.wk y B (.wk x A p)) (.wk x A (.wk y B p))
  | wun {x : Addr} {y : Addr} {A : Formula} {r : URule} {p : FPT} (b : y ∉ Inputs r x) :
      LRule (.un r x (.wk y A p)) (.wk y A (.un r x p))
  | wmixL {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      LRule (.mix (.wk x A p) q) (.wk x A (.mix p q))
  | wmixR {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      LRule (.mix p (.wk x A q)) (.wk x A (.mix p q))
  | wandL {x : Addr} {y : Addr} {A : Formula} {p : FPT} {q : FPT} (b : y ≠ 0::x) :
      LRule (.and x (.wk y A p) q) (.wk y A (.and x p q))
  | wandR {x : Addr} {y : Addr} {B : Formula} {p : FPT} {q : FPT} (b : y ≠ 1::x) :
      LRule (.and x p (.wk y B q)) (.wk y B (.and x p q))
  | o4 {x : Addr} {A : Formula} {B : Formula} {p : FPT} {q : FPT} :
      LRule (.and x (.wk (0::x) A p) (.wk (1::x) B q)) (.wk x (.conj A B) (.mix p q))
  | o3a {x : Addr} {A : Formula} {p : FPT} :
      LRule (.un .or₂ x (.wk (0::x) A p)) (.un (.or₁ A) x p)
  | o3b {x : Addr} {B : Formula} {p : FPT} :
      LRule (.un .or₂ x (.wk (1::x) B p)) (.un (.or₀ B) x p)
  | o3c {x : Addr} {A : Formula} {B : Formula} {p : FPT} :
      LRule (.un (.or₀ B) x (.wk (0::x) A p)) (.wk x (.disj A B) p)
  | o3d {x : Addr} {A : Formula} {B : Formula} {p : FPT} :
      LRule (.un (.or₁ A) x (.wk (1::x) B p)) (.wk x (.disj A B) p)
  | m2un {x : Addr} {r : URule} {p : FPT} :
      LRule (.mark x (.un r x p)) (.un r x (marks (Inputs r x) p))
  | m2side {x : Addr} {y : Addr} {r : URule} {p : FPT} (n : y ≠ x) :
      LRule (.mark y (.un r x p)) (.un r x (.mark y p))
  | m2wk {x : Addr} {y : Addr} {A : Formula} {p : FPT} (n : y ≠ x) :
      LRule (.mark y (.wk x A p)) (.wk x A (.mark y p))
  | m2and {x : Addr} {p : FPT} {q : FPT} :
      LRule (.mark x (.and x p q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | m2mixL {y : Addr} {p : FPT} {q : FPT} (a : p.concl y ≠ none) :
      LRule (.mark y (.mix p q)) (.mix (.mark y p) q)
  | m2mixR {y : Addr} {p : FPT} {q : FPT} (a : q.concl y ≠ none) :
      LRule (.mark y (.mix p q)) (.mix p (.mark y q))
  | m2andL {x : Addr} {y : Addr} {p : FPT} {q : FPT} (a : p.concl y ≠ none) (n : y ≠ 0::x) :
      LRule (.mark y (.and x p q)) (.and x (.mark y p) q)
  | m2andR {x : Addr} {y : Addr} {p : FPT} {q : FPT} (a : q.concl y ≠ none) (n : y ≠ 1::x) :
      LRule (.mark y (.and x p q)) (.and x p (.mark y q))
  | m2comm {x : Addr} {y : Addr} {p : FPT} :
      LRule (.mark y (.mark x p)) (.mark x (.mark y p))
  | m2idem {x : Addr} {p : FPT} :
      LRule (.mark x (.mark x p)) (.mark x p)
  | m3 {x : Addr} {A : Formula} {p : FPT} :
      LRule (.mark x (.wk x A p)) (.wk x A p)
  | m5L {p : FPT} :
      LRule (.mix .star p) p
  | m5R {p : FPT} :
      LRule (.mix p .star) p
  | m1R {x : Addr} {A : Formula} {p : FPT} {q : FPT} :
      LRule (.and x (.wk (0::x) A p) q) (.and x (.wk (0::x) A p) (.mark (1::x) q))
  | m1L {x : Addr} {B : Formula} {p : FPT} {q : FPT} :
      LRule (.and x p (.wk (1::x) B q)) (.and x (.mark (0::x) p) (.wk (1::x) B q))
  | m4 {x : Addr} {y : Addr} {z : Addr} {n : ℕ} (b : z = x ∨ z = y) :
      LRule (.mark z (.ax x y n)) (axPad x y n)
  | m4id {x : Addr} {y : Addr} {z : Addr} {A : Formula} (b : z = x ∨ z = y) :
      LRule (.mark z (.ident x y A)) (idPad x y A)

theorem LRule.rule {p q : FPT} : LRule p q → Rule p q
  | o2 b => .o2 b
  | ww => .ww
  | wun b => .wun b
  | wmixL => .wmixL
  | wmixR => .wmixR
  | wandL b => .wandL b
  | wandR b => .wandR b
  | o4 => .o4
  | o3a => .o3a
  | o3b => .o3b
  | o3c => .o3c
  | o3d => .o3d
  | m2un => .m2un
  | m2side n => .m2side n
  | m2wk n => .m2wk n
  | m2and => .m2and
  | m2mixL a => .m2mixL a
  | m2mixR a => .m2mixR a
  | m2andL a n => .m2andL a n
  | m2andR a n => .m2andR a n
  | m2comm => .m2comm
  | m2idem => .m2idem
  | m3 => .m3
  | m5L => .m5L
  | m5R => .m5R
  | m1R => .m1R
  | m1L => .m1L
  | m4 b => .m4 b
  | m4id b => .m4id b

/-- One local rule, with a well-formed redex, in an arbitrary context. -/
inductive LStep : FPT → FPT → Prop where
  | rule {p q : FPT} : LRule p q → FGood p → LStep p q
  | ctx {p q : FPT} (C : Context) : LStep p q → LStep (C.plug p) (C.plug q)

/-- Every local step is a contextual `Step.localRule`. -/
theorem LStep.step (s : LStep p q) : Step p q := by
  induction s with
  | rule m h => exact .localRule m.rule h
  | ctx C _ ih => exact .ctx C ih

/-- Directed local reduction. -/
def LRed : FPT → FPT → Prop := Relation.ReflTransGen LStep

namespace LRed

lemma refl (p : FPT) : LRed p p := Relation.ReflTransGen.refl
lemma single (m : LRule p q) (h : FGood p) : LRed p q := Relation.ReflTransGen.single (.rule m h)
lemma trans (e : LRed p q) (d : LRed q t) : LRed p t := Relation.ReflTransGen.trans e d

lemma ctx (C : Context) (e : LRed p q) : LRed (C.plug p) (C.plug q) := by
  induction e with
  | refl => exact refl _
  | tail _ s ih => exact ih.trans (Relation.ReflTransGen.single (.ctx C s))

lemma wk (e : LRed p q) : LRed (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : LRed p q) : LRed (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : LRed p q) : LRed (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : LRed p q) : LRed (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : LRed p q) : LRed (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : LRed p q) : LRed (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : LRed p q) : LRed (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)

lemma structural (e : LRed p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | refl => exact ⟨Iff.rfl, rfl⟩
  | tail _ s ih =>
    have k := s.step.structural
    exact ⟨ih.1.trans k.1, ih.2.trans k.2⟩

lemma good (e : LRed p q) (h : FGood p) : FGood q :=
  ⟨e.structural.1.mp h.1, by rw [← e.structural.2]; exact h.2⟩

/-- A directed local reduction is in particular a marked equivalence. -/
lemma markedEq (e : LRed p q) : MarkedEq p q := by
  induction e with
  | refl => exact MarkedEq.refl _
  | tail _ s ih => exact ih.trans (MarkedEq.one s.step)

end LRed

/-- A weakening stack, from its base to its outside. -/
inductive Pads (p : FPT) : FPT → Prop where
  | base : Pads p p
  | wk {x : Addr} {A : Formula} {t : FPT} : Pads p t → Pads p (.wk x A t)

lemma Pads.sub (a : Pads p t) (h : FGood t) (m : p.concl x ≠ none) : t.concl x = p.concl x := by
  induction a with
  | base => rfl
  | @wk z A q _ i =>
    have c := i h.wk
    have n : x ≠ z := by rintro rfl; exact m (c.symm.trans h.1.2)
    simpa [FPT.concl,addRoot,n] using c

lemma Pads.good (a : Pads p t) (h : FGood t) : FGood p := by
  induction a with
  | base => exact h
  | wk _ i => exact i h.wk

lemma Pads.expose (s : Pads p t) (h : FGood t) (n : p.concl x = none)
    (m : t.concl x ≠ none) : ∃ v, Pads p v ∧ LRed t (.wk x ((t.concl x).getD (lit 0 false)) v) := by
  induction s with
  | base => exact (m n).elim
  | @wk y A t d i =>
    by_cases e : x = y
    · subst y
      refine ⟨t,d,?_⟩
      simp only [FPT.concl,addRoot,ite_true,Option.getD_some]
      exact LRed.refl _
    have c : (FPT.wk y A t).concl x = t.concl x := by simp [FPT.concl,addRoot,e]
    obtain ⟨v,l,u⟩ := i h.wk (c ▸ m)
    refine ⟨.wk y A v,.wk l,?_⟩
    rw [c]
    have f := u.wk (x:=y) (A:=A)
    exact f.trans (LRed.single .ww (f.good h))

lemma Pads.unique (a : Pads p t) (b : Pads p q) (ht : FGood t) (hq : FGood q)
    (c : t.concl = q.concl) : LRed t q := by
  induction b generalizing t with
  | base =>
    cases a with
    | base => exact LRed.refl _
    | @wk x A v a =>
      have n : p.concl x ≠ none := by rw [← c]; simp [FPT.concl,addRoot]
      exact (n ((a.sub ht.wk n).symm.trans ht.1.2)).elim
  | @wk x A q b i =>
    have e : t.concl x = some A := by rw [c]; simp [FPT.concl,addRoot]
    have n : p.concl x = none := by
      by_contra m; exact m ((b.sub hq.wk m).symm.trans hq.1.2)
    obtain ⟨v,d,m⟩ := a.expose ht n (by simp [e])
    rw [e,Option.getD_some] at m
    have w := m.good ht
    have f : v.concl = q.concl := by
      funext z
      by_cases l : z = x
      · subst z; exact w.1.2.trans hq.1.2.symm
      simpa [FPT.concl,addRoot,l] using congrFun (m.structural.2.symm.trans c) z
    exact m.trans (i d w.wk hq.wk f).wk

/-- The proof returned by excision, with its surviving-wire labels forgotten. -/
def node (a : Part ι) : FPT :=
  match a with
  | .zero => .star
  | .tree u _ => u

@[simp] lemma node_concl (a : Part ι) : (node a).concl = a.concl := by
  cases a <;> simp [node,FPT.concl,Part.concl]

def Normal (t u : FPT) := ∃ v, LRed t v ∧ Pads u v

lemma Normal.refl (t : FPT) : Normal t t := ⟨_,LRed.refl _,.base⟩
lemma Normal.of_eq (e : LRed t p) : Normal t p := ⟨_,e,.base⟩
lemma Normal.pre (e : LRed t p) (n : Normal p q) : Normal t q := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨v,e.trans b,a⟩
lemma Normal.wk (n : Normal t p) : Normal (.wk x A t) p := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨_,b.wk,.wk a⟩

lemma Normal.finish (n : Normal t p) (h : FGood t) (d : Pads p q) (w : FGood q)
    (c : q.concl = t.concl) : LRed t q := by
  obtain ⟨v,b,a⟩ := n
  exact b.trans (a.unique d (b.good h) w (b.structural.2.symm.trans c.symm))

lemma Normal.dead (n : Normal t p) (h : FGood t) (z : p.concl x = none)
    (m : t.concl x ≠ none) :
    ∃ A v, LRed t (.wk x A v) ∧ Pads p v := by
  obtain ⟨v,b,a⟩ := n
  obtain ⟨w,d,e⟩ := a.expose (b.good h) z (by rw [← b.structural.2]; exact m)
  exact ⟨_,w,b.trans e,d⟩

/-- Move every outer weakening through a rule, stopping at its specified base. -/
lemma Pads.through (C : Context) (d : Pads p v) (h : FGood (C.plug v))
    (step : ∀ (u : FPT) (y : Addr) (B : Formula), Pads p u → FGood (C.plug (.wk y B u)) →
      LRule (C.plug (.wk y B u)) (.wk y B (C.plug u)))
    (done : FGood (C.plug p) → Normal (C.plug p) t) : Normal (C.plug v) t := by
  induction d with
  | base => exact done h
  | wk d ih =>
    have e := LRed.single (step _ _ _ d h) h
    exact Normal.pre e (ih (e.good h).wk).wk

lemma Pads.no_wk (d : Pads p v) (h : FGood (.wk y B v)) (l : p.concl x ≠ none) : y ≠ x := by
  rintro rfl
  exact l ((d.sub h.wk l).symm.trans h.1.2)

lemma normal_mix (h : FGood (.mix p q)) (s : Normal p (node a)) (d : Normal q (node b)) :
    Normal (.mix p q) (node (a.join b)) := by
  obtain ⟨v,e,l⟩ := s
  obtain ⟨w,f,r⟩ := d
  have c := (e.mixL (t:=q)).trans (f.mixR (t:=v))
  apply Normal.pre c
  apply l.through (.mixL .hole w) (c.good h) (fun _ _ _ _ _ => .wmixL)
  intro k
  apply r.through (.mixR (node a) .hole) k (fun _ _ _ _ _ => .wmixR)
  intro z
  cases a with
  | zero => exact .of_eq (LRed.single .m5L z)
  | tree u j =>
    cases b with
    | zero => exact .of_eq (LRed.single .m5R z)
    | tree => exact Normal.refl _

lemma normal_pair (h : FGood (.and x p q)) (s : Normal p (node a)) (d : Normal q (node b))
    (ha : a.concl (0::x) ≠ none) (hb : b.concl (1::x) ≠ none) :
    Normal (.and x p q) (node (a.pair x b)) := by
  obtain ⟨v,e,l⟩ := s
  obtain ⟨w,f,r⟩ := d
  have c := (e.andL (t:=q) (x:=x)).trans (f.andR (t:=v))
  apply Normal.pre c
  apply l.through (.andL x .hole w) (c.good h)
    (fun _ _ _ k u => .wandL (k.no_wk u.and.1 (by simpa using ha)))
  intro k
  apply r.through (.andR x (node a) .hole) k
    (fun _ _ _ k u => .wandR (k.no_wk u.and.2 (by simpa using hb)))
  intro _
  cases a with
  | zero => exact (ha rfl).elim
  | tree =>
    cases b with
    | zero => exact (hb rfl).elim
    | tree => exact Normal.refl _

lemma normal_both (h : FGood (.and x p q)) (s : Normal p (node a)) (d : Normal q (node b))
    (ha : a.concl (0::x) = none) (hb : b.concl (1::x) = none) :
    Normal (.and x p q) (node (a.join b)) := by
  obtain ⟨A,v,e,l⟩ := s.dead h.and.1 (by simpa using ha) h.and_facts.1
  obtain ⟨B,w,f,r⟩ := d.dead h.and.2 (by simpa using hb) h.and_facts.2.1
  have c := (e.andL (t:=q) (x:=x)).trans (f.andR (t:=.wk _ _ v))
  have u := c.trans (LRed.single .o4 (c.good h))
  exact .pre u (normal_mix (u.good h).wk ⟨_,LRed.refl _,l⟩ ⟨_,LRed.refl _,r⟩).wk

lemma normal_un (h : FGood (.un r x p)) (s : Normal p (node a))
    (ha : ∀ z ∈ Inputs r x, a.concl z ≠ none) :
    Normal (.un r x p) (node (a.unary r x)) := by
  obtain ⟨v,e,l⟩ := s
  have c := e.un (r:=r) (x:=x)
  apply Normal.pre c
  apply l.through (.un r x .hole) (c.good h)
    (fun u y B k w => .wun (fun b => k.no_wk w.un (by simpa using ha y b) rfl))
  intro w
  cases a with
  | zero =>
    have d := w.1.2.1
    cases r <;> exact (d rfl).elim
  | tree => exact Normal.refl _

lemma normal_or0 (h : FGood (.un (.or₀ B) x p)) (s : Normal p (node a)) :
    Normal (.un (.or₀ B) x p) (node (a.rebuild (.or₀ B) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨A,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₀ B) (x:=x)
    exact .pre (c.trans (LRed.single .o3c (c.good h))) (Normal.wk ⟨_,LRed.refl _,l⟩)
  next n => exact normal_un h s (by simpa [Inputs,URule.digits])

lemma normal_or1 (h : FGood (.un (.or₁ A) x p)) (s : Normal p (node a)) :
    Normal (.un (.or₁ A) x p) (node (a.rebuild (.or₁ A) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨B,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₁ A) (x:=x)
    exact .pre (c.trans (LRed.single .o3d (c.good h))) (Normal.wk ⟨_,LRed.refl _,l⟩)
  next n => exact normal_un h s (by simpa [Inputs,URule.digits])

lemma normal_or2 (h : FGood (.un .or₂ x p)) (s : Normal p (node a)) :
    Normal (.un .or₂ x p) (node (a.rebuild .or₂ x p.concl)) := by
  by_cases n : a.concl (0::x) = none
  · obtain ⟨A,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₂) (x:=x)
    have m := c.trans (LRed.single .o3a (c.good h))
    apply Normal.pre m
    have u := normal_or1 (m.good h) (a:=a) ⟨_,LRed.refl _,l⟩
    simpa [Part.rebuild,n,e.structural.2,FPT.concl,addRoot] using u
  by_cases k : a.concl (1::x) = none
  · obtain ⟨B,v,e,l⟩ := s.dead h.un (by simpa using k)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₂) (x:=x)
    have m := c.trans (LRed.single .o3b (c.good h))
    apply Normal.pre m
    have u := normal_or0 (m.good h) (a:=a) ⟨_,LRed.refl _,l⟩
    simpa [Part.rebuild,n,k,e.structural.2,FPT.concl,addRoot] using u
  simpa [Part.rebuild,n,k] using normal_un h s (by simp [Inputs,URule.digits,n,k])

lemma node_rise {c : ℕ} (h : FGood (node a)) (s : Sole (node a).concl x c) :
    node (a.rise x c) = (node a).readdress (dropCopy x c) := by
  rw [readdress_drop h s]
  cases a with
  | zero => exact (s.main rfl).elim
  | tree u j =>
    rfl

lemma Pads.rename (σ : Addr → Addr) (a : Pads p v) :
    Pads (p.readdress σ) (v.readdress σ) := by
  induction a with
  | base => exact .base
  | wk _ ih => exact .wk ih

lemma pads_drop {c : ℕ} (h : FGood v) (s : Sole v.concl x c) (d : Pads (node a) v) :
    Pads (node (if a.concl (c::x) = none then a else a.rise x c)) (v.readdress (dropCopy x c)) := by
  have ha := d.good h
  have root (z) (m : (node a).concl z ≠ none) : v.concl z ≠ none := (d.sub h m).symm ▸ m
  split
  next e =>
    have n : ∀ z, (node a).concl z ≠ none → ¬x <:+ z := by
      intro z m u
      rw [s.only z (root z m) u,node_concl,e] at m
      contradiction
    have e : (node a).readdress (dropCopy x c) = node a := by
      have k : ∀ y, (node a).Principals y → ∀ d, dropCopy x c (d::y) = d :: dropCopy x c y := by
        intro y u
        exact drop_children h s y (by
          have sub {p t : FPT} (d : Pads p t) (g : p.Principals y) : t.Principals y := by
            induction d with
            | base => exact g
            | wk _ ih => exact ih
          exact sub d u)
      have r := readdress_congr (τ:=id) ha.1 k (by intros; rfl) (fun z m => drop_out (n z m))
      exact r.trans (readdress_id' _)
    exact e ▸ d.rename (dropCopy x c)
  next e =>
    rw [node_rise ha ⟨by simpa using e,fun z m => s.only z (root z m)⟩]
    exact d.rename _

lemma normal_copy {c d : ℕ} (b : Copies d c) (h : FGood (.un .ctr x p))
    (s : Normal p (node a)) (e : a.concl (d::x) = none) :
    Normal (.un .ctr x p) (node (if a.concl (c::x) = none then a else a.rise x c)) := by
  obtain ⟨A,v,f,l⟩ := s.dead h.un (by simpa using e)
    (URule.finput_ne_none h.1.2.1 (by rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [URule.digits]))
  have m := f.un (r:=.ctr) (x:=x)
  have w := m.good h
  exact ⟨_,m.trans (LRed.single (.o2 b) w),pads_drop w.un.wk (only_copy b w).1 l⟩

lemma normal_ctr (h : FGood (.un .ctr x p)) (s : Normal p (node a)) :
    Normal (.un .ctr x p) (node (a.rebuild .ctr x p.concl)) := by
  by_cases n : a.concl (2::x) = none
  · simpa only [Part.rebuild,ite_eq_left n] using normal_copy (.inl ⟨rfl,rfl⟩) h s n
  by_cases k : a.concl (3::x) = none
  · simpa [Part.rebuild,n,k] using normal_copy (.inr ⟨rfl,rfl⟩) h s k
  simpa [Part.rebuild,n,k] using normal_un h s (by simp [Inputs,URule.digits,n,k])

lemma normal_rebuild (h : FGood (.un r x p)) (s : Normal p (node a)) :
    Normal (.un r x p) (node (a.rebuild r x p.concl)) := by
  cases r with
  | or₀ => exact normal_or0 h s
  | or₁ => exact normal_or1 h s
  | or₂ => exact normal_or2 h s
  | ctr => exact normal_ctr h s

end PWS.LKStar.Weak.Full
