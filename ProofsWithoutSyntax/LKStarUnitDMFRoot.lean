import ProofsWithoutSyntax.LKStarUnitDMFCode

/-! # A conjunction at a target root

Transport a whole cone into the surviving copy of a contraction. Use the
other copy as the root of a reserve for eliminating Mix.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

variable {ι : Type} {σ : Addr ≃ Addr}

def Respects (σ : Addr ≃ Addr) (p : MPT) : Prop :=
  ∀ y, p.Principals y → ∀ d, σ (d::y) = d :: σ y

lemma double_wk :
    Route (.un .ctr x (.wk (2::x) (.conj A B) (.wk (3::x) (.conj A B) p)))
      (.wk x (.conj A B) p) := by
  intro h
  have a := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) h).1
  have e := Walk.rule (.o2 (c:=3) (.inl ⟨rfl,rfl⟩)) h (by simp [mMixes])
  have d : Apart x p.concl := by
    intro y m
    have n : y ≠ 3::x := by rintro rfl; exact m h.un.wk.1.2
    have b : (MPT.wk (3::x) (.conj A B) p).concl y ≠ none := by simp [MPT.concl,addRoot,n,m]
    exact ⟨fun f => n (a.only _ b f),fun f => n (h.un.wk.2 _ _ b a.main
      (f.trans (List.suffix_cons _ _)))⟩
  simp only [MPT.readdress,show dropCopy x 3 (3::x) = x from drop_append x 3 [],
    fixed_outside h.un.wk.wk d (σ:=dropCopy x 3) (fun _ a => drop_out a.1)] at e
  exact e

def pushCopy (x : Addr) (n : ℕ) := (liftCopy x 3 n).symm

variable {n : ℕ}

lemma push_main (x : Addr) (n : ℕ) : pushCopy x n x = 3::x :=
  (Equiv.symm_apply_eq _).mpr (liftCopy_eq x 3 n [] (by simp)).symm

lemma push_out (n : ℕ) (a : ¬ x <:+ y) : pushCopy x n y = y :=
  stemEquiv_symm_of_not _ a

lemma push_append (l : Addr) (b : l.length ≤ n) :
    pushCopy x n (l++x) = l++3::x :=
  (Equiv.symm_apply_eq _).mpr (liftCopy_eq x 3 n l b).symm

lemma respects_push (h : MGood p) (m : p.concl x ≠ none) (b : bound p < n) :
    Respects (pushCopy x n) p := by
  intro y a d
  by_cases f : x <:+ y
  · obtain ⟨l,rfl⟩ := f
    have g := principal_bound a
    rw [List.length_append] at g
    rw [show d::(l++x) = (d::l)++x from rfl,push_append (d::l) (by simp; omega),
      push_append l (by omega)]
    rfl
  have u : ¬ x <:+ d::y := by
    intro e
    rcases List.suffix_cons_iff.mp e with rfl | e
    · exact cons_ne_self d y (h.eq_of_occurs m (MPT.occurs_of_principals a)
        (List.suffix_cons d y)).symm
    exact f e
  rw [push_out n u,push_out n f]

lemma pushed_concl (h : MGood p) (m : p.concl x = some D) (b : bound p < n) (y : Addr) :
    (p.readdress (pushCopy x n)).concl y =
      if y = 3::x then some D else if y = x then none else p.concl y := by
  have k : p.concl x ≠ none := by simp [m]
  rw [concl_readdress _ _ (respects_push h k b)]
  by_cases e : y = 3::x
  · rw [ite_eq_left e,e,← push_main x n,Equiv.symm_apply_apply,m]
  rw [ite_eq_right e]
  by_cases f : x <:+ y
  · have d : (pushCopy x n).symm y ≠ x := fun a =>
      e (((pushCopy x n).symm_apply_eq.mp a).trans (push_main x n))
    have sx : x <:+ (pushCopy x n).symm y := stemMap_cone _ f
    rw [h.2.eq_none_below k sx d]
    split
    · rfl
    next g => exact (h.2.eq_none_below k f g).symm
  rw [ite_eq_right (show y ≠ x from fun e => f (e ▸ List.suffix_refl _)),
      show (pushCopy x n).symm y = y from stemMap_of_not _ f]

def double (x : Addr) (A B : Formula) (p : MPT) : MPT :=
  .un .ctr x (.wk (2::x) (.conj A B) p)

lemma pushed_good (h : MGood p) (m : p.concl x = some (.conj A B)) (b : bound p < n) :
    MGood (double x A B (p.readdress (pushCopy x n))) := by
  have k : p.concl x ≠ none := by simp [m]
  have a := pushed_concl h m b
  refine h.build ⟨⟨(wf_readdress _ _ (respects_push h k b)).mpr h.1,by simp [a,h.child_none k 2]⟩,
    by simp [URule.seq,MPT.concl,addRoot,a,contractible],by simp [MPT.concl,addRoot,a]⟩ ?_
  funext y
  by_cases e : y = x
  · simp [double,MPT.concl,addRoot,e,URule.seq,contractible,a,m]
  by_cases f : y = 2::x
  · simp [double,MPT.concl,unOp,URule.digits,f,h.child_none k 2]
  by_cases g : y = 3::x
  · simp [double,MPT.concl,unOp,URule.digits,g,h.child_none k 3]
  simp [double,MPT.concl,unOp,URule.digits,addRoot,e,f,g,a]

lemma readdress_twice (p : MPT) (f g : Addr → Addr) :
    (p.readdress f).readdress g = p.readdress (g ∘ f) := by
  induction p <;> simp [MPT.readdress, *]

lemma undo_push (h : MGood p) (m : p.concl x = some (.conj A B)) (b : bound p < n) :
    Walk (double x A B (p.readdress (pushCopy x n))) p := by
  have w := pushed_good h m b
  have e := Walk.rule (.o2 (c:=3) (.inl ⟨rfl,rfl⟩)) w (by simp [mMixes])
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

end PWS.LKStar.Units.Structural.Weak.Marked
end

/-! # Exposing a disjunction by Mix-free moves -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree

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

end PWS.LKStar.Units.Structural.Weak.Marked
end
