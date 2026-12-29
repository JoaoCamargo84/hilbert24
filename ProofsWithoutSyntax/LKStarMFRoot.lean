import ProofsWithoutSyntax.LKStarMFPath

/-! # A conjunction at a target root

Transport a whole cone into the surviving copy of a contraction. Use the
other copy as the root of the reserve from the finite-path simulation.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

variable {ι : Type} {σ : Addr ≃ Addr}

def Respects (σ : Addr ≃ Addr) (p : MPT) : Prop :=
  ∀ y, p.Principals y → ∀ d, σ (d::y) = d :: σ y

lemma pool_transport (σ : Addr ≃ Addr) (Γ : ASeq) (N : Drawing ι) (D : Set (Token ι)) :
    pool (fun z => Γ (σ.symm z)) (fun z => N (σ.symm z)) D = pool Γ N D := by
  have a (L : Set ι) :
      Allowed (fun z => Γ (σ.symm z)) (fun z => N (σ.symm z)) ∅ L ↔ Allowed Γ N ∅ L := by
    constructor
    · intro h z A g d
      exact ⟨(h (z:=σ z) (A:=A) (g:=g) (by simpa [Slot])).1,by simp⟩
    intro h z A g d
    exact ⟨(h (z:=σ.symm z) d).1,by simp⟩
  simp only [pool,Eligible,a]

theorem sem_readdress (h : MGood p) (d : Respects σ p) (f : p.Wire → ι) :
    sem (p.readdress σ) (f ∘ MPT.readdressWire σ p) = fun z => sem p f (σ.symm z) := by
  have l := funext (lax_readdress σ p h.1 d (f ∘ MPT.readdressWire σ p))
  have m := forced_readdress σ p h.1 d (f ∘ MPT.readdressWire σ p)
  have e : (f ∘ MPT.readdressWire σ p) ∘ (MPT.readdressWire σ p).symm = f := by
    funext i; simp
  rw [e] at l m
  unfold sem harvest
  rw [l,m,funext (concl_readdress σ p d),pool_transport]
  rfl

theorem Iso.transport (e : Iso p q) (h : MGood p) (w : MGood q)
    (d : Respects σ p) (b : Respects σ q) : Iso (p.readdress σ) (q.readdress σ) := by
  obtain ⟨ι,f,g,i,j,k⟩ := e
  exact ⟨ι,f ∘ MPT.readdressWire σ p,g ∘ MPT.readdressWire σ q,
    i.comp (MPT.readdressWire σ p).injective,j.comp (MPT.readdressWire σ q).injective,
    by rw [sem_readdress h d,sem_readdress w b,k]⟩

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

lemma Steps.ofIso {a b : WPT} (h : MGood (embed a)) (w : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b)) :
    MarkedEq (embed a) (embed b) := by
  have hp := embed_good a |>.mp h
  have hq := embed_good b |>.mp w
  rw [embed_concl,embed_concl] at d
  exact (theoremC (Γ:=a.concl) ⟨hp.1,rfl,hp.2⟩ ⟨hq.1,d.symm,hp.2⟩).mp
    (e.ordinary hp hq)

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
  have path : MarkedEq ((embed a).readdress (pushCopy x n)) ((embed b).readdress (pushCopy x n)) := by
    have h := u.un.wk
    have w := v.un.wk
    have iso := e.transport hp hq k g
    rw [← embed_readdress] at h w
    rw [← embed_readdress,← embed_readdress] at eq iso ⊢
    exact Steps.ofIso h w eq iso
  have mid := path.withRoot (by rwa [mMixes_addr]) (by rwa [mMixes_addr]) u.un
  exact (undo_push hp m l).symm.trans (mid.un.trans (undo_push hq m' r))

end PWS.LKStar.Weak.Marked
