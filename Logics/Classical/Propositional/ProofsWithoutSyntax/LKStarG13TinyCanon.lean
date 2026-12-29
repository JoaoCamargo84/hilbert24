import ProofsWithoutSyntax.LKStarG13TinySim

/-! # G13 A1: 21 schemes present equality of Mix-free proofs

The case of a conjunction at a root uses `near_of_walk` below a contraction, for the path with M3 and
without M6 of `LKStarG11NoM6`. The other cases are those of `LKStarG11SmallCanon`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Tiny

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}
  {l k j : List Addr} {σ : Addr → Addr} {n m : ℕ}

lemma undo_push (h : MGood p) (m : p.concl x = some (.conj A B)) (b : bound p < n) :
    Walk (double x A B (p.readdress (pushCopy x n))) p := by
  have w := pushed_good h m b
  have e := Route.o2 (c:=3) (.inl ⟨rfl,rfl⟩) w
  have d := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) w).1
  have a := drop_children w.un.wk d
  have k : p.concl x ≠ none := by simp [m]
  have child := respects_push h k b
  have pri (y) (o : p.Principals y) :
      (p.readdress (pushCopy x n)).Principals (pushCopy x n y) := by
    clear h w e d a m k b child
    induction p <;> simp only [MPT.readdress,MPT.Principals,Equiv.apply_eq_iff_eq] at * <;> tauto
  have i : p.readdress id = p := by
    clear h w e d a m k b child pri
    induction p <;> simp [MPT.readdress, *]
  have eq : (p.readdress (pushCopy x n)).readdress (dropCopy x 3) = p := by
    rw [readdress_twice]
    refine Eq.trans ?_ i
    apply readdress_congr h.1 _ (fun _ _ _ => rfl)
    · intro y v
      change dropCopy x 3 (pushCopy x n y) = y
      by_cases f : x <:+ y
      · rw [← h.2 x y k v f,push_main]
        exact drop_append x 3 []
      rw [push_out n f,drop_out f]
    intro y o j
    simp only [Function.comp_apply, child y o j,a _ (pri y o)]
  rw [eq] at e
  exact e

theorem walk_conj {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0)
    (m : (embed a).concl x = some (.conj A B)) : Walk (embed a) (embed b) := by
  let n := max (bound (embed a)) (bound (embed b)) + 1
  have l : bound (embed a) < n := Nat.lt_succ_of_le (le_max_left _ _)
  have r : bound (embed b) < n := Nat.lt_succ_of_le (le_max_right _ _)
  have m' := d ▸ m
  have k := respects_push hp (x:=x) (by simp [m]) l
  have g := respects_push hq (x:=x) (by simp [m']) r
  have u := pushed_good hp m l
  have v := pushed_good hq m' r
  have eq : ((embed a).readdress (pushCopy x n)).concl =
      ((embed b).readdress (pushCopy x n)).concl := by
    funext y
    rw [concl_readdress _ _ k,concl_readdress _ _ g,d]
  have near : Near A B ((embed a).readdress (pushCopy x n))
      ((embed b).readdress (pushCopy x n)) := by
    have h := u.un.wk
    have w := v.un.wk
    have iso := e.transport hp hq k g
    rw [← embed_readdress] at h w
    rw [← embed_readdress,← embed_readdress] at eq iso ⊢
    have path := Slim.walk_of_iso h w eq iso (by rw [embed_readdress]; rwa [mMixes_addr])
      (by rw [embed_readdress]; rwa [mMixes_addr])
    have r := near_of_walk (E := A) (F := B) path
      ⟨embed_starFree _,by rw [embed_readdress]; rwa [mMixes_addr]⟩ h
    rwa [Slim.hat_embed,Slim.hat_embed] at r
  exact (undo_push hp m l).symm.trans ((near.2.2 _ u.un).un.trans (undo_push hq m' r))

/-- The weakening stack can be reordered using only adjacent exchanges. -/
lemma pads_pop (a : Pads p t) (h : MGood t) (n : p.concl x = none) (m : t.concl x = some A) :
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

lemma pads_align (a : Pads p t) (b : Pads p q) (ht : MGood t) (hq : MGood q)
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
    obtain ⟨v,d,m⟩ := pads_pop a ht n (A:=A) (by rw [c]; simp [MPT.concl,addRoot])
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
    obtain ⟨u,g,r⟩ := pads_pop d b gone m
    have e := (w.trans r).un (x:=x) (r:=.ctr)
    have t := Route.o2 c (e.good h)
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
  have f := ((i.sound hp).symm.trans (e.trans (j.sound hq))).ordinary ep eq
  have r := f.core_perm ep eq (by simpa using c.symm)
  rw [cp,cq] at r
  have t : some (PT.ax x y n) = some (PT.ax z w m) := ax_view r
  obtain ⟨rfl,rfl,rfl⟩ := PT.ax.inj (Option.some.inj t)
  exact i.trans ((pads_align g k a' b' c).trans j.symm)

lemma Route.fillBoth : Route (.wk x (.disj A B) p)
    (.un .or₂ x (.wk (1::x) B (.wk (0::x) A p))) := by
  intro h
  have n := apart_none (h.apart.down 0)
  have w : MGood (.un (.or₀ B) x (.wk (0::x) A p)) := by
    refine h.build ⟨⟨h.wk.1,n⟩,by simp [URule.seq,MPT.concl,addRoot],
      by simp [MPT.concl,addRoot,h.1.2]⟩ ?_
    funext y
    by_cases e : y = 0::x
    · simp [MPT.concl,e,addRoot,unOp,URule.digits,n]
    simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e]
  exact (Route.o3c w).symm.trans (Route.fillR w)

/-- Expose a chosen occurrence, returning an ordinary premise. -/
theorem open_or {a : WPT} (h : MGood (embed a)) (m : mMixes (embed a) = 0)
    (e : (embed a).concl x = some (.disj A B)) :
    ∃ b, Walk (embed a) (embed (.un .or₂ x b)) ∧ cost b < cost a := by
  induction a with
  | ax =>
    simp only [embed,MPT.concl,axOp] at e
    split_ifs at e <;> cases e
  | mix => simp [embed,mMixes] at m
  | wk y D a i =>
    by_cases d : x = y
    · subst y
      simp [embed,MPT.concl,addRoot] at e
      subst D
      exact ⟨.wk (1::x) B (.wk (0::x) A a), Route.fillBoth h,
        by simp [cost,orWeight]; omega⟩
    have f : (embed a).concl x = some (.disj A B) := by
      simpa [embed,MPT.concl,addRoot,d] using e
    have l := h.apart x (by simp [f])
    obtain ⟨b,j,k⟩ := i h.wk m f
    have r := j.wk (x:=y) (A:=D)
    exact ⟨.wk y D b,r.trans (Route.intoUn l (r.good h)),by simp [cost,k]⟩
  | un r y a i =>
    by_cases d : x = y
    · subst y
      cases r with
      | or₀ D => exact ⟨.wk (1::x) D a,Route.fillR h,by simp [cost,unaryWeight]⟩
      | or₁ D => exact ⟨.wk (0::x) D a,Route.fillL h,by simp [cost,unaryWeight]⟩
      | or₂ => exact ⟨a,Walk.refl _,by simp [cost,unaryWeight]⟩
      | ctr =>
        obtain ⟨D,l,k,u⟩ := ctr_seq_ne_none h.1.2.1
        have c := ctr_seq_eq l k u
        change (MPT.un .ctr x (embed a)).concl x = _ at e
        rw [MPT.concl,unOp_self,c] at e
        cases Option.some.inj e
        contradiction
    have l := roots_indep h.2 h.un_seq (show (embed (WPT.un r y a)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : (embed a).concl x = some (.disj A B) := by
      simpa only [embed,MPT.concl,unOp_of_ne _ _ d (l.symm.not_mem_inputs r)] using e
    obtain ⟨b,j,k⟩ := i h.un m f
    have v := j.un (r:=r) (x:=y)
    exact ⟨.un r y b,v.trans (Walk.perm (.uu l (v.good h))),by simp [cost,k]⟩
  | and y a b i j =>
    by_cases d : x = y
    · subst y
      simp only [embed,MPT.concl,andOp_self,andSeq,andV] at e
      split at e <;> cases e
    have l := roots_indep h.2 h.and_self (show (embed (WPT.and y a b)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : ((embed a).concl x).or ((embed b).concl x) = some (.disj A B) :=
      (and_concl_of_ne d (l.symm.ne_cons 0) (l.symm.ne_cons 1)).symm.trans e
    change mMixes (embed a) + mMixes (embed b) = 0 at m
    obtain ⟨ma,mb⟩ := Nat.add_eq_zero_iff.mp m
    rcases h.1.2.2.2.2.2.2 x with u|u
    · obtain ⟨v,r,k⟩ := j h.and.2 mb ((or_eq_right u).symm.trans f)
      have w := r.andR (x:=y) (t:=embed a)
      exact ⟨.and y a v,w.trans (Walk.perm (.andR l (w.good h))),by simp [cost,k]⟩
    obtain ⟨v,r,k⟩ := i h.and.1 ma ((or_eq_left u).symm.trans f)
    have w := r.andL (x:=y) (t:=embed b)
    exact ⟨.and y v b,w.trans (Walk.perm (.andL l (w.good h))),by simp [cost,k]⟩

theorem walk_of_iso {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0) : Walk (embed a) (embed b) := by
  by_cases l : Literals (embed a).concl
  · exact walk_literals hp hq d e ma mb l
  unfold Literals at l
  push Not at l
  obtain ⟨x,D,m,n⟩ := l
  cases D with
  | lit a b => exact (n a b rfl).elim
  | conj A B => exact walk_conj hp hq d e ma mb m
  | disj A B =>
    obtain ⟨a',u,k⟩ := open_or hp ma m
    obtain ⟨b',v,_⟩ := open_or hq mb (d ▸ m)
    have h := u.good hp
    have w := v.good hq
    have eq := u.concl.symm.trans (d.trans v.concl)
    have iso := (u.sound hp).symm.trans (e.trans (v.sound hq))
    obtain ⟨c,f⟩ := reflect_or h w eq iso
    have j := walk_of_iso (a:=a') (b:=b') h.un w.un c f
      (u.mixes_eq.symm.trans ma) (v.mixes_eq.symm.trans mb)
    exact u.trans (j.un.trans v.symm)
termination_by cost a

end PWS.LKStar.Weak.Marked.Tiny
