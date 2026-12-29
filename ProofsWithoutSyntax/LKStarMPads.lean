import ProofsWithoutSyntax.LKStarMMove

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

lemma Steps.wk {b : Bool} (m : Steps b p q) : Steps b (.wk x A p) (.wk x A q) :=
  m.ctx (.wk x A .hole)
lemma Steps.un {b : Bool} (m : Steps b p q) : Steps b (.un r x p) (.un r x q) :=
  m.ctx (.un r x .hole)
lemma Steps.mark {b : Bool} (m : Steps b p q) : Steps b (.mark x p) (.mark x q) :=
  m.ctx (.mark x .hole)
lemma Steps.andL {b : Bool} (m : Steps b p q) : Steps b (.and x p t) (.and x q t) :=
  m.ctx (.andL x .hole t)
lemma Steps.andR {b : Bool} (m : Steps b p q) : Steps b (.and x t p) (.and x t q) :=
  m.ctx (.andR x t .hole)
lemma Steps.mixL {b : Bool} (m : Steps b p q) : Steps b (.mix p t) (.mix q t) :=
  m.ctx (.mixL .hole t)
lemma Steps.mixR {b : Bool} (m : Steps b p q) : Steps b (.mix t p) (.mix t q) :=
  m.ctx (.mixR t .hole)

variable {v w u : MPT} {a b : Part ι}

/-- A weakening stack, from its base to its outside. -/
inductive Pads (p : MPT) : MPT → Prop where
  | base : Pads p p
  | wk {x : Addr} {A : Formula} {t : MPT} : Pads p t → Pads p (.wk x A t)

lemma Pads.sub (a : Pads p t) (h : MGood t) (m : p.concl x ≠ none) : t.concl x = p.concl x := by
  induction a with
  | base => rfl
  | @wk z A q _ i =>
    have c := i h.wk
    have n : x ≠ z := by rintro rfl; exact m (c.symm.trans h.1.2)
    simpa [MPT.concl,addRoot,n] using c

lemma Pads.good (a : Pads p t) (h : MGood t) : MGood p := by
  induction a with
  | base => exact h
  | wk _ i => exact i h.wk

lemma Pads.expose (s : Pads p t) (h : MGood t) (n : p.concl x = none)
    (m : t.concl x ≠ none) : ∃ v, Pads p v ∧ LocalEq t (.wk x ((t.concl x).getD (lit 0 false)) v) := by
  induction s with
  | base => exact (m n).elim
  | @wk y A t d i =>
    by_cases e : x = y
    · subst y
      refine ⟨t,d,?_⟩
      simp only [MPT.concl,addRoot,ite_true,Option.getD_some]
      exact Steps.refl _
    have c : (MPT.wk y A t).concl x = t.concl x := by simp [MPT.concl,addRoot,e]
    obtain ⟨v,l,u⟩ := i h.wk (c ▸ m)
    refine ⟨.wk y A v,.wk l,?_⟩
    rw [c]
    have f := u.wk (x:=y) (A:=A)
    exact f.trans (Travel.single .ww (f.good h))

lemma Pads.unique (a : Pads p t) (b : Pads p q) (ht : MGood t) (hq : MGood q)
    (c : t.concl = q.concl) : LocalEq t q := by
  induction b generalizing t with
  | base =>
    cases a with
    | base => exact Steps.refl _
    | @wk x A v a =>
      have n : p.concl x ≠ none := by rw [← c]; simp [MPT.concl,addRoot]
      exact (n ((a.sub ht.wk n).symm.trans ht.1.2)).elim
  | @wk x A q b i =>
    have e : t.concl x = some A := by rw [c]; simp [MPT.concl,addRoot]
    have n : p.concl x = none := by
      by_contra m; exact m ((b.sub hq.wk m).symm.trans hq.1.2)
    obtain ⟨v,d,m⟩ := a.expose ht n (by simp [e])
    rw [e,Option.getD_some] at m
    have w := m.good ht
    have f : v.concl = q.concl := by
      funext z
      by_cases l : z = x
      · subst z; exact w.1.2.trans hq.1.2.symm
      simpa [MPT.concl,addRoot,l] using congrFun (m.structural.2.symm.trans c) z
    exact m.trans (i d w.wk hq.wk f).wk

/-- The proof returned by excision, with its surviving-wire labels forgotten. -/
def node (a : Part ι) : MPT :=
  match a with
  | .zero => .star
  | .tree u _ => embed (strong u)

@[simp] lemma node_concl (a : Part ι) : (node a).concl = a.concl := by
  cases a <;> simp [node,MPT.concl,Part.concl]

def Normal (t u : MPT) := ∃ v, LocalEq t v ∧ Pads u v

lemma Normal.refl (t : MPT) : Normal t t := ⟨_,Steps.refl _,.base⟩
lemma Normal.of_eq (e : LocalEq t p) : Normal t p := ⟨_,e,.base⟩
lemma Normal.pre (e : LocalEq t p) (n : Normal p q) : Normal t q := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨v,e.trans b,a⟩
lemma Normal.wk (n : Normal t p) : Normal (.wk x A t) p := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨_,b.wk,.wk a⟩

lemma Normal.finish (n : Normal t p) (h : MGood t) (d : Pads p q) (w : MGood q)
    (c : q.concl = t.concl) : LocalEq t q := by
  obtain ⟨v,b,a⟩ := n
  exact b.trans (a.unique d (b.good h) w (b.structural.2.symm.trans c.symm))

lemma Normal.dead (n : Normal t p) (h : MGood t) (z : p.concl x = none)
    (m : t.concl x ≠ none) :
    ∃ A v, LocalEq t (.wk x A v) ∧ Pads p v := by
  obtain ⟨v,b,a⟩ := n
  obtain ⟨w,d,e⟩ := a.expose (b.good h) z (by rw [← b.structural.2]; exact m)
  exact ⟨_,w,b.trans e,d⟩
