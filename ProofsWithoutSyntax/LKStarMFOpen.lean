import ProofsWithoutSyntax.LKStarMFRoot

/-! # Exposing a disjunction by Mix-free moves -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}


lemma Route.fillR :
    Route (.un (.or₀ B) x p) (.un .or₂ x (.wk (1::x) B p)) := by
  intro h
  have b := h.child_none h.un_seq 1
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits]))
  apply Walk.symm
  apply Walk.rule .o3b
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 1::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma Route.fillL :
    Route (.un (.or₁ A) x p) (.un .or₂ x (.wk (0::x) A p)) := by
  intro h
  have b := h.child_none h.un_seq 0
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits]))
  apply Walk.symm
  apply Walk.rule .o3a
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 0::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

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
  exact (Walk.rule .o3c w).symm.trans (Route.fillR w)

/-- A measure for opening successive disjunctions. Count also those
that can be exposed by expanding defaults and weakened formulas. -/
def orWeight : Formula → ℕ
  | .disj A B => orWeight A + orWeight B + 1
  | _ => 0

def unaryWeight : URule → ℕ
  | .or₀ B => orWeight B + 1
  | .or₁ A => orWeight A + 1
  | .or₂ => 1
  | .ctr => 0

def cost : WPT → ℕ
  | .ax .. => 0
  | .and _ a b | .mix a b => cost a + cost b
  | .un r _ a => cost a + unaryWeight r
  | .wk _ D a => cost a + orWeight D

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

end PWS.LKStar.Weak.Marked
