import ProofsWithoutSyntax.LKStarMFRoot

/-! # Literal targets

There is one axiom. Each contraction has a weakened input after
normalising its premise. O2 transports the surviving axiom together
with the remaining weakening stack.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}


def Literals (Γ : ASeq) := ∀ x D, Γ x = some D → ∃ a b, D = .lit a b

lemma Literals.wk (s : Literals (MPT.wk x A p).concl) (h : MGood (.wk x A p)) :
    Literals p.concl := by
  intro z D m
  have n : z ≠ x := by rintro rfl; rw [h.1.2] at m; contradiction
  exact s z D (by simp [MPT.concl,addRoot,n,m])

lemma Literals.un (s : Literals (MPT.un r x p).concl) (h : MGood (.un r x p)) :
    r = .ctr ∧ Literals p.concl := by
  obtain ⟨D,m⟩ := Option.ne_none_iff_exists'.mp h.un_seq
  obtain ⟨a,b,rfl⟩ := s x D m
  simp only [MPT.concl,unOp_self] at m
  have f : r = .ctr := by
    cases r <;> simp [URule.seq] at m ⊢
    split at m <;> cases m
  subst r
  obtain ⟨A,l,k,t⟩ := ctr_seq_ne_none h.1.2.1
  have e := Option.some.inj ((ctr_seq_eq l k t).symm.trans m)
  refine ⟨rfl, fun y B c => ?_⟩
  by_cases n : y ∈ Inputs .ctr x
  · obtain rfl|rfl := mem_ctr_inputs.mp n
    · exact ⟨_,_,(Option.some.inj (c.symm.trans l)).trans e⟩
    exact ⟨_,_,(Option.some.inj (c.symm.trans k)).trans e⟩
  have d : y ≠ x := by rintro rfl; rw [h.1.2.2] at c; contradiction
  exact s y B ((unOp_of_ne _ _ d n).trans c)

lemma Literals.and_false (s : Literals (MPT.and x p q).concl) (h : MGood (.and x p q)) :
    False := by
  obtain ⟨A,m⟩ := Option.ne_none_iff_exists'.mp h.and_self
  obtain ⟨_,_,rfl⟩ := s x A m
  simp only [MPT.concl,andOp_self,andSeq,andV] at m
  split at m <;> cases m

/-- The weakening stack can be reordered using only adjacent exchanges. -/
lemma Pads.pop (a : Pads p t) (h : MGood t) (n : p.concl x = none) (m : t.concl x = some A) :
    ∃ v, Pads p v ∧ Walk t (.wk x A v) := by
  induction a with
  | base => rw [n] at m; contradiction
  | @wk y D t d i =>
    by_cases l : x = y
    · subst y
      simp [MPT.concl,addRoot] at m
      subst D
      exact ⟨_,d,Walk.refl _⟩
    obtain ⟨v,a,e⟩ := i h.wk (by simpa [MPT.concl,addRoot,l] using m)
    have w := e.wk (x:=y) (A:=D)
    exact ⟨_,.wk a,w.trans (Walk.rule .ww (w.good h))⟩

lemma Pads.align (a : Pads p t) (b : Pads p q) (ht : MGood t) (hq : MGood q)
    (c : t.concl = q.concl) : Walk t q := by
  induction b generalizing t with
  | base =>
    cases a with
    | base => exact Walk.refl _
    | @wk x A v a =>
      have n : p.concl x ≠ none := by rw [← c]; exact ht.wk_self
      exact (n ((a.sub ht.wk n).symm.trans ht.1.2)).elim
  | @wk x A q b i =>
    have n : p.concl x = none := by
      by_contra m
      exact m ((b.sub hq.wk m).symm.trans hq.1.2)
    obtain ⟨v,d,m⟩ := a.pop ht n (A:=A) (by rw [c]; simp [MPT.concl,addRoot])
    have w := m.good ht
    have f : v.concl = q.concl := by
      funext z
      by_cases l : z = x
      · subst z; exact w.1.2.trans hq.1.2.symm
      simpa [MPT.concl,addRoot,l] using congrFun (m.concl.symm.trans c) z
    exact m.trans (i d w.wk hq.wk f).wk

def OneAx (p : MPT) := ∃ u x y n, Walk p u ∧ Pads (.ax x y n) u

lemma OneAx.ctr (a : OneAx p) (h : MGood (.un .ctr x p)) : OneAx (.un .ctr x p) := by
  obtain ⟨v,y,z,n,w,d⟩ := a
  obtain ⟨D,l,k,_⟩ := ctr_seq_ne_none h.1.2.1
  have b := w.good h.un
  rw [w.concl] at l k
  have remove (j i : ℕ) (c : Copies j i) (m : v.concl (j::x) = some D)
      (gone : (MPT.ax y z n).concl (j::x) = none) : OneAx (.un .ctr x p) := by
    obtain ⟨u,g,r⟩ := d.pop b gone m
    have e := (w.trans r).un (x:=x) (r:=.ctr)
    have t := Walk.rule (.o2 c) (e.good h) (by simp [mMixes])
    exact ⟨_,_,_,_,e.trans t,g.rename (dropCopy x i)⟩
  by_cases i : (MPT.ax y z n).concl (2::x) = none
  · exact remove 2 3 (.inl ⟨rfl,rfl⟩) l i
  by_cases j : (MPT.ax y z n).concl (3::x) = none
  · exact remove 3 2 (.inr ⟨rfl,rfl⟩) k j
  have e := ((d.sub b i).symm.trans l).trans (k.symm.trans (d.sub b j))
  simp only [MPT.concl,axOp] at i j e
  split_ifs at e <;> grind

theorem literal_normal {a : WPT} (h : MGood (embed a)) (l : Literals (embed a).concl)
    (m : mMixes (embed a) = 0) : OneAx (embed a) := by
  induction a with
  | ax => exact ⟨_,_,_,_,Walk.refl _,.base⟩
  | and => exact (Literals.and_false l h).elim
  | mix => simp [embed,mMixes] at m
  | wk x D p i =>
    obtain ⟨_,_,_,_,e,d⟩ := i h.wk (Literals.wk l h) m
    exact ⟨_,_,_,_,e.wk,.wk d⟩
  | un r x p i =>
    obtain ⟨rfl,b⟩ := Literals.un l h
    exact (i h.un b m).ctr h

lemma Pads.ax_core {n : ℕ} (a : Pads (.ax x y n) t) :
    ∃ p, embed p = t ∧ core p = .ax x y n := by
  induction a with
  | base =>
    refine ⟨.ax x y n,rfl,Option.some.inj ?_⟩
    rw [← ε_core]
    simp [ε,excise,prune,Weak.Part.proof]
  | @wk z D _ _ i =>
    obtain ⟨p,rfl,g⟩ := i
    refine ⟨.wk z D p,rfl,?_⟩
    rw [← g]
    apply Option.some.inj
    rw [← ε_core,← ε_core]
    rfl

private def axView : PT → Option PT
  | .ax x y n => some (.ax x y n)
  | _ => none

private lemma ax_view {a b : PT} (e : PermEq a b) : axView a = axView b := by
  induction e with
  | rel _ _ s =>
    cases s with
    | root r => cases r <;> rfl
    | _ => rfl
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem walk_literals {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0)
    (l : Literals (embed a).concl) : Walk (embed a) (embed b) := by
  obtain ⟨u,x,y,n,i,g⟩ := literal_normal hp l ma
  obtain ⟨v,z,w,m,j,k⟩ := literal_normal hq (d ▸ l) mb
  obtain ⟨p,rfl,cp⟩ := g.ax_core
  obtain ⟨q,rfl,cq⟩ := k.ax_core
  have a' := i.good hp
  have b' := j.good hq
  have c := i.concl.symm.trans (d.trans j.concl)
  have ep := (embed_good _).mp a'
  have eq := (embed_good _).mp b'
  have f := ((i.sound.sound hp).symm.trans (e.trans (j.sound.sound hq))).ordinary ep eq
  have r := f.core_perm ep eq (by simpa using c.symm)
  rw [cp,cq] at r
  have t : some (PT.ax x y n) = some (PT.ax z w m) := ax_view r
  obtain ⟨rfl,rfl,rfl⟩ := PT.ax.inj (Option.some.inj t)
  exact i.trans ((g.align k a' b' c).trans j.symm)

end PWS.LKStar.Weak.Marked
