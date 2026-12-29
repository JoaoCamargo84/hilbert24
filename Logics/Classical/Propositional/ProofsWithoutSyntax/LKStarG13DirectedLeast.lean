import ProofsWithoutSyntax.LKStarG9Directed
import ProofsWithoutSyntax.LKStarWMixFree

/-! # G13, H2: `NoM3.tree` is a counterexample of least size

`no_directed_collection` gives an ordinary proof with five rules that does not reduce
forwards to its collected form without M3. `small_reach` shows that every ordinary proof
with at most four rules does, for full LK and so for LK*W. A proof with four rules has a
dead conjunct only below one axiom and one weakened axiom. The mark on that axiom is then
used up by M4, so M3 has nothing to do.

The first part repeats the stack lemmas of `LKStarFLRed` with the rules `LRule'`, which
do not contain M3.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type} {p q t u v w : FPT} {x y z : Addr} {A B : Formula} {r : URule}
  {a b : Part ι} {S : Set Addr} {l : List Addr} {n : ℕ}

namespace LRed'

lemma refl (p : FPT) : LRed' p p := Relation.ReflTransGen.refl
lemma single (m : LRule' p q) (h : FGood p) : LRed' p q := Relation.ReflTransGen.single (.rule m h)
lemma trans (e : LRed' p q) (d : LRed' q t) : LRed' p t := Relation.ReflTransGen.trans e d

lemma ctx (C : Context) (e : LRed' p q) : LRed' (C.plug p) (C.plug q) := by
  induction e with
  | refl => exact refl _
  | tail _ s ih => exact ih.trans (Relation.ReflTransGen.single (.ctx C s))

lemma wk (e : LRed' p q) : LRed' (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
lemma un (e : LRed' p q) : LRed' (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma mark (e : LRed' p q) : LRed' (.mark x p) (.mark x q) := e.ctx (.mark x .hole)
lemma andL (e : LRed' p q) : LRed' (.and x p t) (.and x q t) := e.ctx (.andL x .hole t)
lemma andR (e : LRed' p q) : LRed' (.and x t p) (.and x t q) := e.ctx (.andR x t .hole)
lemma mixL (e : LRed' p q) : LRed' (.mix p t) (.mix q t) := e.ctx (.mixL .hole t)
lemma mixR (e : LRed' p q) : LRed' (.mix t p) (.mix t q) := e.ctx (.mixR t .hole)

end LRed'

lemma Pads.expose₁ (s : Pads p t) (h : FGood t) (n : p.concl x = none)
    (m : t.concl x ≠ none) : ∃ v, Pads p v ∧ LRed' t (.wk x ((t.concl x).getD (lit 0 false)) v) := by
  induction s with
  | base => exact (m n).elim
  | @wk y A t d i =>
    by_cases e : x = y
    · subst y
      refine ⟨t,d,?_⟩
      simp only [FPT.concl,addRoot,ite_true,Option.getD_some]
      exact LRed'.refl _
    have c : (FPT.wk y A t).concl x = t.concl x := by simp [FPT.concl,addRoot,e]
    obtain ⟨v,l,u⟩ := i h.wk (c ▸ m)
    refine ⟨.wk y A v,.wk l,?_⟩
    rw [c]
    have f := u.wk (x:=y) (A:=A)
    exact f.trans (LRed'.single .ww (f.good h))

lemma Pads.unique₁ (a : Pads p t) (b : Pads p q) (ht : FGood t) (hq : FGood q)
    (c : t.concl = q.concl) : LRed' t q := by
  induction b generalizing t with
  | base =>
    cases a with
    | base => exact LRed'.refl _
    | @wk x A v a =>
      have n : p.concl x ≠ none := by rw [← c]; simp [FPT.concl,addRoot]
      exact (n ((a.sub ht.wk n).symm.trans ht.1.2)).elim
  | @wk x A q b i =>
    have e : t.concl x = some A := by rw [c]; simp [FPT.concl,addRoot]
    have n : p.concl x = none := by
      by_contra m; exact m ((b.sub hq.wk m).symm.trans hq.1.2)
    obtain ⟨v,d,m⟩ := a.expose₁ ht n (by simp [e])
    rw [e,Option.getD_some] at m
    have w := m.good ht
    have f : v.concl = q.concl := by
      funext z
      by_cases l : z = x
      · subst z; exact w.1.2.trans hq.1.2.symm
      simpa [FPT.concl,addRoot,l] using congrFun (m.structural.2.symm.trans c) z
    exact m.trans (i d w.wk hq.wk f).wk

def Settles (t u : FPT) := ∃ v, LRed' t v ∧ Pads u v

lemma Settles.refl (t : FPT) : Settles t t := ⟨_,LRed'.refl _,.base⟩
lemma Settles.of_eq (e : LRed' t p) : Settles t p := ⟨_,e,.base⟩
lemma Settles.pre (e : LRed' t p) (n : Settles p q) : Settles t q := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨v,e.trans b,a⟩
lemma Settles.wk (n : Settles t p) : Settles (.wk x A t) p := by
  obtain ⟨v,b,a⟩ := n
  exact ⟨_,b.wk,.wk a⟩

lemma Settles.finish (n : Settles t p) (h : FGood t) (d : Pads p q) (w : FGood q)
    (c : q.concl = t.concl) : LRed' t q := by
  obtain ⟨v,b,a⟩ := n
  exact b.trans (a.unique₁ d (b.good h) w (b.structural.2.symm.trans c.symm))

lemma Settles.dead (n : Settles t p) (h : FGood t) (z : p.concl x = none)
    (m : t.concl x ≠ none) :
    ∃ A v, LRed' t (.wk x A v) ∧ Pads p v := by
  obtain ⟨v,b,a⟩ := n
  obtain ⟨w,d,e⟩ := a.expose₁ (b.good h) z (by rw [← b.structural.2]; exact m)
  exact ⟨_,w,b.trans e,d⟩

/-- Move every outer weakening through a rule, stopping at its specified base. -/
lemma Pads.through₁ (C : Context) (d : Pads p v) (h : FGood (C.plug v))
    (step : ∀ (u : FPT) (y : Addr) (B : Formula), Pads p u → FGood (C.plug (.wk y B u)) →
      LRule' (C.plug (.wk y B u)) (.wk y B (C.plug u)))
    (done : FGood (C.plug p) → Settles (C.plug p) t) : Settles (C.plug v) t := by
  induction d with
  | base => exact done h
  | wk d ih =>
    have e := LRed'.single (step _ _ _ d h) h
    exact Settles.pre e (ih (e.good h).wk).wk

lemma settles_mix (h : FGood (.mix p q)) (s : Settles p (node a)) (d : Settles q (node b)) :
    Settles (.mix p q) (node (a.join b)) := by
  obtain ⟨v,e,l⟩ := s
  obtain ⟨w,f,r⟩ := d
  have c := (e.mixL (t:=q)).trans (f.mixR (t:=v))
  apply Settles.pre c
  apply l.through₁ (.mixL .hole w) (c.good h) (fun _ _ _ _ _ => .wmixL)
  intro k
  apply r.through₁ (.mixR (node a) .hole) k (fun _ _ _ _ _ => .wmixR)
  intro z
  cases a with
  | zero => exact .of_eq (LRed'.single .m5L z)
  | tree u j =>
    cases b with
    | zero => exact .of_eq (LRed'.single .m5R z)
    | tree => exact Settles.refl _

lemma settles_pair (h : FGood (.and x p q)) (s : Settles p (node a)) (d : Settles q (node b))
    (ha : a.concl (0::x) ≠ none) (hb : b.concl (1::x) ≠ none) :
    Settles (.and x p q) (node (a.pair x b)) := by
  obtain ⟨v,e,l⟩ := s
  obtain ⟨w,f,r⟩ := d
  have c := (e.andL (t:=q) (x:=x)).trans (f.andR (t:=v))
  apply Settles.pre c
  apply l.through₁ (.andL x .hole w) (c.good h)
    (fun _ _ _ k u => .wandL (k.no_wk u.and.1 (by simpa using ha)))
  intro k
  apply r.through₁ (.andR x (node a) .hole) k
    (fun _ _ _ k u => .wandR (k.no_wk u.and.2 (by simpa using hb)))
  intro _
  cases a with
  | zero => exact (ha rfl).elim
  | tree =>
    cases b with
    | zero => exact (hb rfl).elim
    | tree => exact Settles.refl _

lemma settles_both (h : FGood (.and x p q)) (s : Settles p (node a)) (d : Settles q (node b))
    (ha : a.concl (0::x) = none) (hb : b.concl (1::x) = none) :
    Settles (.and x p q) (node (a.join b)) := by
  obtain ⟨A,v,e,l⟩ := s.dead h.and.1 (by simpa using ha) h.and_facts.1
  obtain ⟨B,w,f,r⟩ := d.dead h.and.2 (by simpa using hb) h.and_facts.2.1
  have c := (e.andL (t:=q) (x:=x)).trans (f.andR (t:=.wk _ _ v))
  have u := c.trans (LRed'.single .o4 (c.good h))
  exact .pre u (settles_mix (u.good h).wk ⟨_,LRed'.refl _,l⟩ ⟨_,LRed'.refl _,r⟩).wk

lemma settles_un (h : FGood (.un r x p)) (s : Settles p (node a))
    (ha : ∀ z ∈ Inputs r x, a.concl z ≠ none) :
    Settles (.un r x p) (node (a.unary r x)) := by
  obtain ⟨v,e,l⟩ := s
  have c := e.un (r:=r) (x:=x)
  apply Settles.pre c
  apply l.through₁ (.un r x .hole) (c.good h)
    (fun u y B k w => .wun (fun b => k.no_wk w.un (by simpa using ha y b) rfl))
  intro w
  cases a with
  | zero =>
    have d := w.1.2.1
    cases r <;> exact (d rfl).elim
  | tree => exact Settles.refl _

lemma settles_or0 (h : FGood (.un (.or₀ B) x p)) (s : Settles p (node a)) :
    Settles (.un (.or₀ B) x p) (node (a.rebuild (.or₀ B) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨A,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₀ B) (x:=x)
    exact .pre (c.trans (LRed'.single .o3c (c.good h))) (Settles.wk ⟨_,LRed'.refl _,l⟩)
  next n => exact settles_un h s (by simpa [Inputs,URule.digits])

lemma settles_or1 (h : FGood (.un (.or₁ A) x p)) (s : Settles p (node a)) :
    Settles (.un (.or₁ A) x p) (node (a.rebuild (.or₁ A) x p.concl)) := by
  simp only [Part.rebuild]
  split
  next n =>
    obtain ⟨B,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₁ A) (x:=x)
    exact .pre (c.trans (LRed'.single .o3d (c.good h))) (Settles.wk ⟨_,LRed'.refl _,l⟩)
  next n => exact settles_un h s (by simpa [Inputs,URule.digits])

lemma settles_or2 (h : FGood (.un .or₂ x p)) (s : Settles p (node a)) :
    Settles (.un .or₂ x p) (node (a.rebuild .or₂ x p.concl)) := by
  by_cases n : a.concl (0::x) = none
  · obtain ⟨A,v,e,l⟩ := s.dead h.un (by simpa using n)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₂) (x:=x)
    have m := c.trans (LRed'.single .o3a (c.good h))
    apply Settles.pre m
    have u := settles_or1 (m.good h) (a:=a) ⟨_,LRed'.refl _,l⟩
    simpa [Part.rebuild,n,e.structural.2,FPT.concl,addRoot] using u
  by_cases k : a.concl (1::x) = none
  · obtain ⟨B,v,e,l⟩ := s.dead h.un (by simpa using k)
      (URule.finput_ne_none h.1.2.1 (by simp [URule.digits]))
    have c := e.un (r:=.or₂) (x:=x)
    have m := c.trans (LRed'.single .o3b (c.good h))
    apply Settles.pre m
    have u := settles_or0 (m.good h) (a:=a) ⟨_,LRed'.refl _,l⟩
    simpa [Part.rebuild,n,k,e.structural.2,FPT.concl,addRoot] using u
  simpa [Part.rebuild,n,k] using settles_un h s (by simp [Inputs,URule.digits,n,k])

lemma settles_copy {c d : ℕ} (b : Copies d c) (h : FGood (.un .ctr x p))
    (s : Settles p (node a)) (e : a.concl (d::x) = none) :
    Settles (.un .ctr x p) (node (if a.concl (c::x) = none then a else a.rise x c)) := by
  obtain ⟨A,v,f,l⟩ := s.dead h.un (by simpa using e)
    (URule.finput_ne_none h.1.2.1 (by rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [URule.digits]))
  have m := f.un (r:=.ctr) (x:=x)
  have w := m.good h
  exact ⟨_,m.trans (LRed'.single (.o2 b) w),pads_drop w.un.wk (only_copy b w).1 l⟩

lemma settles_ctr (h : FGood (.un .ctr x p)) (s : Settles p (node a)) :
    Settles (.un .ctr x p) (node (a.rebuild .ctr x p.concl)) := by
  by_cases n : a.concl (2::x) = none
  · simpa only [Part.rebuild,ite_eq_left n] using settles_copy (.inl ⟨rfl,rfl⟩) h s n
  by_cases k : a.concl (3::x) = none
  · simpa [Part.rebuild,n,k] using settles_copy (.inr ⟨rfl,rfl⟩) h s k
  simpa [Part.rebuild,n,k] using settles_un h s (by simp [Inputs,URule.digits,n,k])

lemma settles_rebuild (h : FGood (.un r x p)) (s : Settles p (node a)) :
    Settles (.un r x p) (node (a.rebuild r x p.concl)) := by
  cases r with
  | or₀ => exact settles_or0 h s
  | or₁ => exact settles_or1 h s
  | or₂ => exact settles_or2 h s
  | ctr => exact settles_ctr h s

/-- The first premise has lost its operand. Expose that weakening and mark the
second premise while its complete proof is still present. -/
lemma settles_left (h : FGood (.and x p q)) (l : Settles p (node a)) (z : a.concl (0::x) = none)
    (r : FGood (.mark (1::x) q) → Settles (.mark (1::x) q) (node b))
    (w : b.concl (1::x) = none) : Settles (.and x p q) (node (a.join b)) := by
  obtain ⟨A,v,e,s⟩ := l.dead h.and.1 (by simpa using z) h.and_facts.1
  have c := e.andL (x:=x) (t:=q)
  have d := c.trans (LRed'.single .m1R (c.good h))
  have t := d.good h
  exact .pre d (settles_both t ⟨_,LRed'.refl _,.wk s⟩ (r t.and.2) z w)

lemma settles_right (h : FGood (.and x p q)) (r : Settles q (node b)) (w : b.concl (1::x) = none)
    (l : FGood (.mark (0::x) p) → Settles (.mark (0::x) p) (node a))
    (z : a.concl (0::x) = none) : Settles (.and x p q) (node (a.join b)) := by
  obtain ⟨B,v,e,s⟩ := r.dead h.and.2 (by simpa using w) h.and_facts.2.1
  have c := e.andR (x:=x) (t:=p)
  have d := c.trans (LRed'.single .m1L (c.good h))
  have t := d.good h
  exact .pre d (settles_both t (l t.and.1) ⟨_,LRed'.refl _,.wk s⟩ z w)

/-! ## Proofs with at most four rules -/

namespace Directed

/-- Every inference counts once, axioms and weakenings included. -/
def nodes : FPT → ℕ
  | .ax .. | .ident .. | .star => 1
  | .un _ _ p | .wk _ _ p | .mark _ p => nodes p + 1
  | .and _ p q | .mix p q => nodes p + nodes q + 1

lemma nodes_pos (t : FPT) : 1 ≤ nodes t := by cases t <;> simp [nodes]

lemma nodes_ofW (u : WPT) : nodes (ofW u) = MixFree.nodes u := by
  induction u with
  | ax => rfl
  | un _ _ _ ih | wk _ _ _ ih => exact congrArg (· + 1) ih
  | and _ _ _ ip iq | mix _ _ ip iq => exact congrArg (· + 1) (congrArg₂ (· + ·) ip iq)

/-- One rule without marks and without `∗` is an axiom. -/
lemma single_axiom (o : t.Ordinary) (n : nodes t ≤ 1) :
    (∃ a b m, t = .ax a b m) ∨ ∃ a b A, t = .ident a b A := by
  cases t with
  | ax a b m => exact .inl ⟨_, _, _, rfl⟩
  | ident a b A => exact .inr ⟨_, _, _, rfl⟩
  | star => exact o.elim
  | mark => exact o.elim
  | un _ _ p => have := nodes_pos p; simp only [nodes] at n; omega
  | wk _ _ p => have := nodes_pos p; simp only [nodes] at n; omega
  | and _ p q => have := nodes_pos p; simp only [nodes] at n; omega
  | mix p q => have := nodes_pos p; simp only [nodes] at n; omega

/-- An axiom keeps its roots when nothing is forced out. -/
lemma axiom_kept (o : t.Ordinary) (n : nodes t ≤ 1) (f : t.Wire → ι)
    (h : ∀ z ∈ S, t.concl z = none) (hw : t.WF) : prune t f S = .tree t f := by
  rcases single_axiom o n with ⟨a, b, m, rfl⟩ | ⟨a, b, A, rfl⟩
  · refine ite_eq_right ?_
    rintro (c | c)
    · exact absurd (h _ c) (by simp [FPT.concl, axOp])
    · exact absurd (h _ c) (by simp [FPT.concl, axOp, show b ≠ a from Ne.symm hw])
  · refine ite_eq_right ?_
    rintro (c | c)
    · exact absurd (h _ c) (by simp [FPT.concl, axOp])
    · exact absurd (h _ c) (by simp [FPT.concl, axOp, show b ≠ a from Ne.symm hw.2])

/-- M4 erases a marked axiom, and one mark leaves none behind. -/
lemma axiom_erased (o : t.Ordinary) (n : nodes t ≤ 1) (f : t.Wire → ι) (m : z ∈ S)
    (h : FGood (.mark z t)) : Settles (.mark z t) (node (prune t f S)) := by
  have hz := h.1.2
  rcases single_axiom o n with ⟨a, b, k, rfl⟩ | ⟨a, b, A, rfl⟩
  · have w : z = a ∨ z = b := by
      simp only [FPT.concl, axOp] at hz
      split_ifs at hz <;> grind
    have e : prune (.ax a b k) f S = .zero :=
      ite_eq_left (by rcases w with rfl | rfl <;> simp [m])
    rw [e]
    exact ⟨_, LRed'.single (.m4 w) h, .wk (.wk .base)⟩
  · have w : z = a ∨ z = b := by
      simp only [FPT.concl, axOp] at hz
      split_ifs at hz <;> grind
    have e : prune (.ident a b A) f S = .zero :=
      ite_eq_left (by rcases w with rfl | rfl <;> simp [m])
    rw [e]
    exact ⟨_, LRed'.single (.m4id w) h, .wk (.wk .base)⟩

lemma force_empty : force (∅ : Set Addr) z (x ∈ (∅ : Set Addr)) = ∅ := by
  ext w; simp [force]

lemma pull_empty : pull (∅ : Set Addr) r x = ∅ := by
  ext w; simp [pull]

/-- **The collected form is reached** as long as the proof has at most four rules. -/
theorem small_settles (t : FPT) (o : t.Ordinary) (h : FGood t) (f : t.Wire → ι)
    (k : nodes t ≤ 4) : Settles t (node (prune t f ∅)) := by
  induction t with
  | ax => rw [axiom_kept o (by simp [nodes]) f (by simp) h.1]; exact Settles.refl _
  | ident => rw [axiom_kept o (by simp [nodes]) f (by simp) h.1]; exact Settles.refl _
  | star => exact o.elim
  | mark => exact o.elim
  | wk x A p ih => exact (ih o h.wk f (by simp only [nodes] at k; omega)).wk
  | un r x p ih =>
    have m := ih o h.un f (by simp only [nodes] at k; omega)
    simp only [prune, pull_empty]
    exact settles_rebuild h m
  | mix p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    have := nodes_pos p
    have := nodes_pos q
    simp only [nodes] at k
    exact settles_mix h (ip o.1 h.mix.1 (f ∘ Sum.inl) (by omega))
      (iq o.2 h.mix.2 (f ∘ Sum.inr) (by omega))
  | and x p q ip iq =>
    change p.Wire ⊕ q.Wire → ι at f
    have np := nodes_pos p
    have nq := nodes_pos q
    simp only [nodes] at k
    have lp := ip o.1 h.and.1 (f ∘ Sum.inl) (by omega)
    have rq := iq o.2 h.and.2 (f ∘ Sum.inr) (by omega)
    simp only [prune, force_empty]
    split
    next m =>
      -- the first conjunct is weakened, so the second premise is an axiom
      have one : nodes q ≤ 1 := by
        by_contra l
        rw [axiom_kept o.1 (by omega) _ (by simp) h.and.1.1] at m
        exact h.and_facts.1 m
      refine settles_left h lp m (fun g => axiom_erased o.2 one _ (by simp [force]) g) ?_
      rcases single_axiom o.2 one with ⟨a, b, c, rfl⟩ | ⟨a, b, A, rfl⟩ <;>
      · have := h.and_facts.2.1
        simp only [FPT.concl, axOp] at this
        have w : 1::x = a ∨ 1::x = b := by split_ifs at this <;> grind
        simp only [prune]
        rw [ite_eq_left (by rcases w with rfl | rfl <;> simp [force])]
        rfl
    next m =>
      split
      next n =>
        have one : nodes p ≤ 1 := by
          by_contra l
          rw [axiom_kept o.2 (by omega) _ (by simp) h.and.2.1] at n
          exact h.and_facts.2.1 n
        refine settles_right h rq n (fun g => axiom_erased o.1 one _ (by simp [force]) g) ?_
        rcases single_axiom o.1 one with ⟨a, b, c, rfl⟩ | ⟨a, b, A, rfl⟩ <;>
        · have := h.and_facts.1
          simp only [FPT.concl, axOp] at this
          have w : 0::x = a ∨ 0::x = b := by split_ifs at this <;> grind
          simp only [prune]
          rw [ite_eq_left (by rcases w with rfl | rfl <;> simp [force])]
          rfl
      next n => exact settles_pair h lp rq m n

/-- **Directed collection without M3 for at most four rules.** -/
theorem small_reach (h : FGood u) (o : u.Ordinary) (k : nodes u ≤ 4) :
    Relation.ReflTransGen LStep' u (gc u) := by
  have e : node (prune u _root_.id ∅) = excCore u := by
    rw [node_eq]
    have := ε_core o
    unfold ε excise at this
    rw [this]; rfl
  have m := small_settles u o h _root_.id k
  rw [e] at m
  have g := gc_proves h o
  exact m.finish h (restore_pads _ _ .base) g.good g.2.1

lemma tree_nodes : nodes NoM3.tree = 5 := rfl

/-- `NoM3.weak` as a proof of LK*W: well-formed, with five rules. -/
lemma weak_good : WGood NoM3.weak := by
  have sep {p q : WPT} (d : Disjoint (Weak.candidates p) (Weak.candidates q)) :
      Disj p.concl q.concl := by
    intro z
    by_cases e : p.concl z = none
    · exact .inl e
    exact .inr (by
      by_contra n
      exact Finset.disjoint_left.mp d (Weak.covered e) (Weak.covered n))
  have k : NoM3.weak.WF := by
    simp only [NoM3.weak, WPT.WF]
    repeat' first | apply And.intro | apply sep | decide
  exact ⟨k, by
    have := NoM3.good.2
    rwa [← NoM3.ofW_w, ofW_concl k] at this⟩

/-- **H2, for full LK.** `NoM3.tree` does not reach its collected form without M3, and every
ordinary proof with this property has at least as many rules. -/
theorem least : (FGood NoM3.tree ∧ NoM3.tree.Ordinary ∧
      ¬ Relation.ReflTransGen LStep' NoM3.tree (gc NoM3.tree)) ∧
    ∀ u : FPT, FGood u → u.Ordinary → ¬ Relation.ReflTransGen LStep' u (gc u) →
      nodes NoM3.tree ≤ nodes u := by
  refine ⟨⟨NoM3.good, NoM3.ordinary, NoM3.not_reach_gc⟩, fun u h o n => ?_⟩
  by_contra k
  exact n (small_reach h o (by rw [tree_nodes] at k; omega))

/-- **H2, for LK*W.** Among all ordinary LK*W proofs `NoM3.weak` is a counterexample with
the least number of rules, which is five. -/
theorem least_weak : (WGood NoM3.weak ∧ MixFree.nodes NoM3.weak = 5 ∧
      ¬ Relation.ReflTransGen LStep' (ofW NoM3.weak) (gc (ofW NoM3.weak))) ∧
    ∀ u : WPT, WGood u → ¬ Relation.ReflTransGen LStep' (ofW u) (gc (ofW u)) →
      MixFree.nodes NoM3.weak ≤ MixFree.nodes u := by
  refine ⟨⟨weak_good, rfl, NoM3.not_reach_gc⟩, fun u h n => ?_⟩
  have := least.2 (ofW u) (ofW_good h) (ofW_ordinary u) n
  rwa [nodes_ofW, ← NoM3.ofW_w, nodes_ofW] at this

end Directed

end PWS.LKStar.Weak.Full
