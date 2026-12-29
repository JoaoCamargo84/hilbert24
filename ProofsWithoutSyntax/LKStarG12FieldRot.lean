import ProofsWithoutSyntax.LKStarG12Field

/-! # c3: sets of roots under all rotations -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Field

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn.Need (i₀ i₁ respects_symm un_roots ctr_roots comm_spec assoc_spec aaL_facts aaR_facts
  andS_aa00 andS_aa01 andS_aa10 andS_aa11)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self unS_comm
  mem_unS_child mem_andS_child andS_unL andS_unR)
open PWS.LKStar.G12.Need.Act (union_un union_andL andS_swap)

variable {κ τ : Type} {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}

open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn.Need (drop_equiv)

namespace Fd
variable {M : Fd κ τ} {u v w s : Fs κ τ} {k : κ}

lemma rot_aa00 (L : M.Laws) {P Q R : MPT} (i : Indep x y) (k : P.concl (0::x) ≠ none)
    (h : MGood (.and x (.and y P Q) R)) : M.eval (.and x (.and y P Q) R) s ↔ M.eval (.and y (.and x P R) Q) s := by
  obtain ⟨a,b,e⟩ := aaL_facts i h
  have gy := h.and.1
  have q0 : Q.concl (0::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_left k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.2.1
  have X {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) :
      M.conOk ((M.and y u v).b (0::x)) (w.b (1::x)) ↔ M.conOk (u.b (0::x)) (w.b (1::x)) :=
    L.ok_same (same_and i 0 (absent L wQ q0 hv)) (same_refl _)
  have Y {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w) :
      M.conOk ((M.and x u w).b (0::y)) (v.b (1::y)) ↔ M.conOk (u.b (0::y)) (v.b (1::y)) :=
    L.ok_same (same_and i.symm 0 (absent L wR e.2.2.2.1 hw)) (same_refl _)
  have D {u v w : Fs κ τ} : (M.apart u.T v.T ∧ M.apart (M.add u.T v.T) w.T) ↔ (M.apart u.T w.T ∧ M.apart (M.add u.T w.T) v.T) := by
    have sy {a b : τ} : M.apart a b ↔ M.apart b a := ⟨L.apart_symm,L.apart_symm⟩
    simp only [L.apart_add,apart_right L]
    have s₁ := sy (a := u.T) (b := v.T)
    have s₂ := sy (a := u.T) (b := w.T)
    have s₃ := sy (a := v.T) (b := w.T)
    tauto
  have key {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w) :
      M.and x (M.and y u v) w = M.and y (M.and x u w) v := by
    refine Fs.ext (funext fun j => ?_) ?_
    · by_cases t : M.tr j
      · simp [and,t]
      have c₁ := L.con_same j t (same_and (u := u) (v := v) i 0 (absent L wQ q0 hv)) (same_refl (w.b (1::x)))
      have c₂ := L.con_same j t (same_and (u := u) (v := w) i.symm 0 (absent L wR e.2.2.2.1 hw)) (same_refl (v.b (1::y)))
      have z₀ := andS_aa00 (u := u.S j) (v := v.S j) (w := w.S j) i
        (o := M.con j (u.b (0::y)) (v.b (1::y)))
        (o' := M.con j (u.b (0::x)) (w.b (1::x)))
        (absent L wQ b.1 hv j) (absent L wQ b.2.2.1 hv j) (absent L wQ q0 hv j)
        (absent L wR e.2.1 hw j) (absent L wR e.2.2.2.1 hw j) (absent L wR e.2.2.2.2 hw j)
      simp only [and,t,if_false] at c₁ c₂ ⊢
      rw [propext c₁,propext c₂]; exact z₀
    · have : Std.Associative M.add := ⟨L.add_assoc⟩
      have : Std.Commutative M.add := ⟨L.add_comm⟩
      simp only [and]; ac_rfl
  constructor
  · rintro ⟨_,w,⟨u,v,hu,hv,dy,jy,rfl⟩,hw,dx,jx,rfl⟩
    have D := D.mp ⟨dy,dx⟩
    exact ⟨_,v,⟨u,w,hu,hw,D.1,(X hu hv).mp jx,rfl⟩,hv,D.2,(Y hu hv hw).mpr jy,key hu hv hw⟩
  · rintro ⟨_,v,⟨u,w,hu,hw,dx,jx,rfl⟩,hv,dy,jy,rfl⟩
    have D := D.mpr ⟨dx,dy⟩
    exact ⟨_,w,⟨u,v,hu,hv,D.1,(Y hu hv hw).mp jy,rfl⟩,hw,D.2,(X hu hv).mpr jx,(key hu hv hw).symm⟩

lemma rot_aa01 (L : M.Laws) {P Q R : MPT} (i : Indep x y) (k : Q.concl (0::x) ≠ none)
    (h : MGood (.and x (.and y P Q) R)) : M.eval (.and x (.and y P Q) R) s ↔ M.eval (.and y P (.and x Q R)) s := by
  obtain ⟨a,b,e⟩ := aaL_facts i h
  have gy := h.and.1
  have q0 : P.concl (0::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_right k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.2.1
  have X {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) :
      M.conOk ((M.and y u v).b (0::x)) (w.b (1::x)) ↔ M.conOk (v.b (0::x)) (w.b (1::x)) :=
    L.ok_same (same_and' i 0 (absent L wP q0 hu)) (same_refl _)
  have Y {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w) :
      M.conOk (u.b (0::y)) ((M.and x v w).b (1::y)) ↔ M.conOk (u.b (0::y)) (v.b (1::y)) :=
    L.ok_same (same_refl _) (same_and i.symm 1 (absent L wR e.2.2.2.2 hw))
  have D {u v w : Fs κ τ} : (M.apart u.T v.T ∧ M.apart (M.add u.T v.T) w.T) ↔ (M.apart v.T w.T ∧ M.apart u.T (M.add v.T w.T)) := by
    have sy {a b : τ} : M.apart a b ↔ M.apart b a := ⟨L.apart_symm,L.apart_symm⟩
    simp only [L.apart_add,apart_right L]
    have s₁ := sy (a := u.T) (b := v.T)
    have s₂ := sy (a := u.T) (b := w.T)
    have s₃ := sy (a := v.T) (b := w.T)
    tauto
  have key {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w) :
      M.and x (M.and y u v) w = M.and y u (M.and x v w) := by
    refine Fs.ext (funext fun j => ?_) ?_
    · by_cases t : M.tr j
      · simp [and,t]
      have c₁ := L.con_same j t (same_and' (u := u) (v := v) i 0 (absent L wP q0 hu)) (same_refl (w.b (1::x)))
      have c₂ := L.con_same j t (same_refl (u.b (0::y))) (same_and (u := v) (v := w) i.symm 1 (absent L wR e.2.2.2.2 hw))
      have z₀ := andS_aa01 (u := u.S j) (v := v.S j) (w := w.S j) i
        (o := M.con j (u.b (0::y)) (v.b (1::y)))
        (o' := M.con j (v.b (0::x)) (w.b (1::x)))
        (absent L wP a.1 hu j) (absent L wP a.2.2.1 hu j) (absent L wP q0 hu j)
        (absent L wR e.2.1 hw j) (absent L wR e.2.2.2.1 hw j) (absent L wR e.2.2.2.2 hw j)
      simp only [and,t,if_false] at c₁ c₂ ⊢
      rw [propext c₁,propext c₂]; exact z₀
    · have : Std.Associative M.add := ⟨L.add_assoc⟩
      have : Std.Commutative M.add := ⟨L.add_comm⟩
      simp only [and]; ac_rfl
  constructor
  · rintro ⟨_,w,⟨u,v,hu,hv,dy,jy,rfl⟩,hw,dx,jx,rfl⟩
    have D := D.mp ⟨dy,dx⟩
    exact ⟨u,_,hu,⟨v,w,hv,hw,D.1,(X hu hv).mp jx,rfl⟩,D.2,(Y hu hv hw).mpr jy,key hu hv hw⟩
  · rintro ⟨u,_,hu,⟨v,w,hv,hw,dx,jx,rfl⟩,dy,jy,rfl⟩
    have D := D.mpr ⟨dx,dy⟩
    exact ⟨_,w,⟨u,v,hu,hv,D.1,(Y hu hv hw).mp jy,rfl⟩,hw,D.2,(X hu hv).mpr jx,(key hu hv hw).symm⟩

lemma rot_aa10 (L : M.Laws) {P Q R : MPT} (i : Indep x y) (k : P.concl (1::x) ≠ none)
    (h : MGood (.and x R (.and y P Q))) : M.eval (.and x R (.and y P Q)) s ↔ M.eval (.and y (.and x R P) Q) s := by
  obtain ⟨a,b,e⟩ := aaR_facts i h
  have gy := h.and.2
  have q0 : Q.concl (1::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_left k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.1.1
  have X {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) :
      M.conOk (w.b (0::x)) ((M.and y u v).b (1::x)) ↔ M.conOk (w.b (0::x)) (u.b (1::x)) :=
    L.ok_same (same_refl _) (same_and i 1 (absent L wQ q0 hv))
  have Y {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w) :
      M.conOk ((M.and x w u).b (0::y)) (v.b (1::y)) ↔ M.conOk (u.b (0::y)) (v.b (1::y)) :=
    L.ok_same (same_and' i.symm 0 (absent L wR e.2.2.2.1 hw)) (same_refl _)
  have D {u v w : Fs κ τ} : (M.apart u.T v.T ∧ M.apart w.T (M.add u.T v.T)) ↔ (M.apart w.T u.T ∧ M.apart (M.add w.T u.T) v.T) := by
    have sy {a b : τ} : M.apart a b ↔ M.apart b a := ⟨L.apart_symm,L.apart_symm⟩
    simp only [L.apart_add,apart_right L]
    have s₁ := sy (a := u.T) (b := v.T)
    have s₂ := sy (a := u.T) (b := w.T)
    have s₃ := sy (a := v.T) (b := w.T)
    tauto
  have key {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w) :
      M.and x w (M.and y u v) = M.and y (M.and x w u) v := by
    refine Fs.ext (funext fun j => ?_) ?_
    · by_cases t : M.tr j
      · simp [and,t]
      have c₁ := L.con_same j t (same_refl (w.b (0::x))) (same_and (u := u) (v := v) i 1 (absent L wQ q0 hv))
      have c₂ := L.con_same j t (same_and' (u := w) (v := u) i.symm 0 (absent L wR e.2.2.2.1 hw)) (same_refl (v.b (1::y)))
      have z₀ := andS_aa10 (u := u.S j) (v := v.S j) (w := w.S j) i
        (o := M.con j (u.b (0::y)) (v.b (1::y)))
        (o' := M.con j (w.b (0::x)) (u.b (1::x)))
        (absent L wQ b.1 hv j) (absent L wQ b.2.2.1 hv j) (absent L wQ q0 hv j)
        (absent L wR e.2.1 hw j) (absent L wR e.2.2.2.1 hw j) (absent L wR e.2.2.2.2 hw j)
      simp only [and,t,if_false] at c₁ c₂ ⊢
      rw [propext c₁,propext c₂]; exact z₀
    · have : Std.Associative M.add := ⟨L.add_assoc⟩
      have : Std.Commutative M.add := ⟨L.add_comm⟩
      simp only [and]; ac_rfl
  constructor
  · rintro ⟨w,_,hw,⟨u,v,hu,hv,dy,jy,rfl⟩,dx,jx,rfl⟩
    have D := D.mp ⟨dy,dx⟩
    exact ⟨_,v,⟨w,u,hw,hu,D.1,(X hu hv).mp jx,rfl⟩,hv,D.2,(Y hu hv hw).mpr jy,key hu hv hw⟩
  · rintro ⟨_,v,⟨w,u,hw,hu,dx,jx,rfl⟩,hv,dy,jy,rfl⟩
    have D := D.mpr ⟨dx,dy⟩
    exact ⟨w,_,hw,⟨u,v,hu,hv,D.1,(Y hu hv hw).mp jy,rfl⟩,D.2,(X hu hv).mpr jx,(key hu hv hw).symm⟩

lemma rot_aa11 (L : M.Laws) {P Q R : MPT} (i : Indep x y) (k : Q.concl (1::x) ≠ none)
    (h : MGood (.and x R (.and y P Q))) : M.eval (.and x R (.and y P Q)) s ↔ M.eval (.and y P (.and x R Q)) s := by
  obtain ⟨a,b,e⟩ := aaR_facts i h
  have gy := h.and.2
  have q0 : P.concl (1::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_right k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.1.1
  have X {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) :
      M.conOk (w.b (0::x)) ((M.and y u v).b (1::x)) ↔ M.conOk (w.b (0::x)) (v.b (1::x)) :=
    L.ok_same (same_refl _) (same_and' i 1 (absent L wP q0 hu))
  have Y {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w) :
      M.conOk (u.b (0::y)) ((M.and x w v).b (1::y)) ↔ M.conOk (u.b (0::y)) (v.b (1::y)) :=
    L.ok_same (same_refl _) (same_and' i.symm 1 (absent L wR e.2.2.2.2 hw))
  have D {u v w : Fs κ τ} : (M.apart u.T v.T ∧ M.apart w.T (M.add u.T v.T)) ↔ (M.apart w.T v.T ∧ M.apart u.T (M.add w.T v.T)) := by
    have sy {a b : τ} : M.apart a b ↔ M.apart b a := ⟨L.apart_symm,L.apart_symm⟩
    simp only [L.apart_add,apart_right L]
    have s₁ := sy (a := u.T) (b := v.T)
    have s₂ := sy (a := u.T) (b := w.T)
    have s₃ := sy (a := v.T) (b := w.T)
    tauto
  have key {u v w : Fs κ τ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w) :
      M.and x w (M.and y u v) = M.and y u (M.and x w v) := by
    refine Fs.ext (funext fun j => ?_) ?_
    · by_cases t : M.tr j
      · simp [and,t]
      have c₁ := L.con_same j t (same_refl (w.b (0::x))) (same_and' (u := u) (v := v) i 1 (absent L wP q0 hu))
      have c₂ := L.con_same j t (same_refl (u.b (0::y))) (same_and' (u := w) (v := v) i.symm 1 (absent L wR e.2.2.2.2 hw))
      have z₀ := andS_aa11 (u := u.S j) (v := v.S j) (w := w.S j) i
        (o := M.con j (u.b (0::y)) (v.b (1::y)))
        (o' := M.con j (w.b (0::x)) (v.b (1::x)))
        (absent L wP a.1 hu j) (absent L wP a.2.2.1 hu j) (absent L wP q0 hu j)
        (absent L wR e.2.1 hw j) (absent L wR e.2.2.2.1 hw j) (absent L wR e.2.2.2.2 hw j)
      simp only [and,t,if_false] at c₁ c₂ ⊢
      rw [propext c₁,propext c₂]; exact z₀
    · have : Std.Associative M.add := ⟨L.add_assoc⟩
      have : Std.Commutative M.add := ⟨L.add_comm⟩
      simp only [and]; ac_rfl
  constructor
  · rintro ⟨w,_,hw,⟨u,v,hu,hv,dy,jy,rfl⟩,dx,jx,rfl⟩
    have D := D.mp ⟨dy,dx⟩
    exact ⟨u,_,hu,⟨w,v,hw,hv,D.1,(X hu hv).mp jx,rfl⟩,D.2,(Y hu hv hw).mpr jy,key hu hv hw⟩
  · rintro ⟨u,_,hu,⟨w,v,hw,hv,dx,jx,rfl⟩,dy,jy,rfl⟩
    have D := D.mpr ⟨dx,dy⟩
    exact ⟨w,_,hw,⟨u,v,hu,hv,D.1,(Y hu hv hw).mp jy,rfl⟩,D.2,(X hu hv).mpr jx,(key hu hv hw).symm⟩

/-- **The rotations preserve the states.** -/
theorem rot (L : M.Laws) (e : Rotation p q) (h : MGood p) : M.eval p = M.eval q := by
  have C (C : Context) {p q : MPT} {s : Fs κ τ} (h : MGood (.mix p q)) :
      M.eval (C.plug (.mix p q)) s ↔ M.eval (C.plug (.mix q p)) s := by
    have c : (MPT.mix p q).concl = (MPT.mix q p).concl := mixOp_comm _ _ h.1.2.2
    rw [ctx C c (funext fun s => propext (mix_comm L))]
  funext s
  apply propext
  cases e with
  | uu i _ =>
    constructor
    · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩; exact ⟨_,⟨u,e,rfl⟩,rot_uu L i⟩
    · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩; exact ⟨_,⟨u,e,rfl⟩,(rot_uu L i).symm⟩
  | mixL _ => exact rot_mixL L h
  | @mixR r y P Q _ =>
    have g' := (Rotation.mixComm h).good
    exact (mix_comm L).trans ((rot_mixL L g').trans (C (.un r y .hole) (Rotation.mixL g').good.un))
  | ma00 _ => exact rot_ma00 L h
  | ma01 _ => exact rot_ma01 L h
  | @ma10 y P Q R _ =>
    have h' := (Rotation.mixComm h).good
    exact (mix_comm L).trans ((rot_ma00 L h').trans
      (C (.andL y .hole Q) (Rotation.ma00 h').good.and.1))
  | @ma11 y P Q R _ =>
    have h' := (Rotation.mixComm h).good
    exact (mix_comm L).trans ((rot_ma01 L h').trans
      (C (.andR y P .hole) (Rotation.ma01 h').good.and.2))
  | mixComm _ => exact mix_comm L
  | mixAssoc _ =>
    constructor
    · rintro ⟨_,w,⟨u,v,e,f,a,rfl⟩,k,b,rfl⟩
      have b := (L.apart_add _ _ _).mp b
      exact ⟨u,_,e,⟨v,w,f,k,b.2,rfl⟩,(apart_right L).mpr ⟨a,b.1⟩,mix_assoc L⟩
    · rintro ⟨u,_,e,⟨v,w,f,k,a,rfl⟩,b,rfl⟩
      have b := (apart_right L).mp b
      exact ⟨_,w,⟨u,v,e,f,b.1,rfl⟩,k,(L.apart_add _ _ _).mpr ⟨b.2,a⟩,(mix_assoc L).symm⟩
  | andL i _ => exact rot_andL L i h
  | andR i _ => exact rot_andR L i h
  | aa00 i k _ => exact rot_aa00 L i k h
  | aa01 i k _ => exact rot_aa01 L i k h
  | aa10 i k _ => exact rot_aa10 L i k h
  | aa11 i k _ => exact rot_aa11 L i k h
  | ctrComm _ =>
    have d := (comm_spec h).1
    constructor
    · rintro ⟨u,e,rfl⟩; exact ⟨_,(readdress L d).mpr e,(un_comm L h e).symm⟩
    · rintro ⟨u,e,rfl⟩
      rw [← move_symm (u := u) (commMap _)] at e ⊢
      have e := (readdress L d).mp e
      exact ⟨_,e,un_comm L h e⟩
  | ctrAssoc _ =>
    have d := (assoc_spec h).1
    constructor
    · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩; exact ⟨_,⟨_,(readdress L d).mpr e,rfl⟩,(un_assoc L h e).symm⟩
    · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
      rw [← move_symm (u := u) (assocMap _)] at e ⊢
      have e := (readdress L d).mp e
      exact ⟨_,⟨_,e,rfl⟩,un_assoc L h e⟩

/-- A contraction with a weakened copy moves the state of the other copy. -/
lemma drop (L : M.Laws) {c d : ℕ} (b : Copies d c) (h : MGood (.un .ctr x (.wk (d::x) A p))) :
    ∃ σ : Addr ≃ Addr, (∀ u, M.eval (p.readdress (dropCopy x c)) (u.move σ) ↔ M.eval p u) ∧
      ∀ u s : Fs κ τ, M.eval p u → (∀ k z, z ≠ d::x → (z ∈ s.S k ↔ z ∈ u.S k)) →
        (∀ k, M.op .ctr k (2::x ∈ s.S k) (3::x ∈ s.S k) ↔ c::x ∈ u.S k) →
        M.ext .ctr (s.b (2::x)) (s.b (3::x)) s.T = u.T → M.un .ctr x s = u.move σ := by
  have so := (only_copy b h).1
  have hx : p.concl x = none := by
    have := h.1.2.2
    simpa [MPT.concl,addRoot,(cons_ne_self d x).symm] using this
  obtain ⟨σ,a,e,m,o⟩ := drop_equiv h.un.wk so
  refine ⟨σ,fun u => by rw [e]; exact readdress L a,fun u s hu k₁ k₂ k₃ => ?_⟩
  refine Fs.ext (funext fun k => ?_) k₃
  ext z
  change _ ↔ σ.symm z ∈ u.S k
  by_cases f : z = x
  · subst f
    rw [mem_un_self,show σ.symm z = c::z from by rw [Equiv.symm_apply_eq,m]]
    exact k₂ k
  rw [mem_un f]
  change (_ ∧ z ≠ 2::x ∧ z ≠ 3::x) ↔ _
  have cd : (d = 2 ∧ c = 3) ∨ (d = 3 ∧ c = 2) := b
  constructor
  · rintro ⟨w,n₂,n₃⟩
    have nd : z ≠ d::x := by rcases cd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have nc : z ≠ c::x := by rcases cd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    have w := (k₁ k z nd).mp w
    rwa [show σ.symm z = z from by rw [Equiv.symm_apply_eq,o z (roots L h.un.wk.1 hu w) nc]]
  · intro w
    have n : σ.symm z ≠ c::x := fun e => f (by rw [← m,← e,Equiv.apply_symm_apply])
    have g := o _ (roots L h.un.wk.1 hu w) n
    rw [Equiv.apply_symm_apply] at g
    rw [← g] at w n
    have nd : z ≠ d::x := by
      rintro rfl; exact roots L h.un.wk.1 hu w h.un.1.2
    refine ⟨(k₁ k z nd).mpr w,?_,?_⟩ <;> rcases cd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption

end Fd
end PWS.LKStar.G12.Field
