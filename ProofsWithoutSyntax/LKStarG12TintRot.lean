import ProofsWithoutSyntax.LKStarG12Tint

/-! # c3: coloured tokens under the rotations, with Mix -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Tint.Col

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch Closed In In.wk In.un In.andL In.andR i₀ i₁ base St Keep Keep.sub un_roots ctr_roots comm_spec assoc_spec
  aaL_facts aaR_facts drop_equiv indep_cons base_suffix base_two base_three keep_of suffix_moved
  andS_aa00 andS_aa01 andS_aa10 andS_aa11)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self unS_comm
  mem_unS_child mem_andS_child andS_unL andS_unR input_cases)
open PWS.LKStar.Syn.Need.Col (st_ext NoOr closed_noOr move_eq)
open PWS.LKStar.G12.Erase (Real)

variable {ι κ : Type} {M : Col ι κ} {u v w s : St ι κ} {o o' : Set κ} {n : ℕ}
  {G : Formula → Prop} {out : Nm → Prop}
  {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule} {Γ : ASeq}

lemma moved {τ : Addr ≃ Addr} (L : M.Laws G out) (h : MGood p) (h' : MGood (p.readdress τ))
    (d : Weak.Marked.Respects τ p) (k : ∀ a, p.concl a ≠ none → base (τ a) = base a) :
    M.eval (p.readdress τ) (s.move τ) ↔ M.eval p s :=
  readdress L h.1 d (keep_of h d (suffix_moved d h') k)

/-- The premise state of a contraction whose inputs move. -/
lemma at_eq_none (h : p.WF) (e : M.eval p u) (m : p.concl z = none) : u.at' z = ∅ := absent h m e

lemma mem_none {c : κ} (h : u.at' z = ∅) : z ∉ u.S c := fun m => (h ▸ m : c ∈ (∅ : Set κ))

lemma rot_uu (i : Indep x y) :
    M.eval (.un r x (.un r' y p)) s ↔ M.eval (.un r' y (.un r x p)) s := by
  suffices ∀ {r r' : URule} {x y : Addr}, Indep x y → M.eval (.un r x (.un r' y p)) s →
      M.eval (.un r' y (.un r x p)) s from ⟨this i,this i.symm⟩
  intro r r' x y i
  rintro ⟨_,⟨u,e,a,rfl⟩,b,rfl⟩
  rw [St.at_un_child i,St.at_un_child i] at b
  refine ⟨_,⟨u,e,b,rfl⟩,?_,St.un_comm i⟩
  rw [St.at_un_child i.symm,St.at_un_child i.symm]; exact a

/-- The context of a conjunction does not reach the roots of a unary rule in the other premise. -/
lemma sideL (i : Indep x y) (h : MGood (.and x (.un r y p) q)) (e : M.eval q v) :
    v.at' y = ∅ ∧ ∀ d, v.at' (d::y) = ∅ := by
  have m := h.and.1.un_seq
  refine ⟨absent h.and.2.1 ((h.1.2.2.2.2.2.2 y).resolve_left m) e,fun d => ?_⟩
  have l : (MPT.and x (.un r y p) q).concl y ≠ none := by
    rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1)]
    exact or_ne_none_left m
  have l' := h.child_none l d
  rw [Weak.Marked.and_concl_of_ne (i.symm.cons_ne d) (i.symm.cons_ne_cons d 0)
    (i.symm.cons_ne_cons d 1)] at l'
  exact absent h.and.2.1 (Option.or_eq_none_iff.mp l').2 e

lemma sideR (i : Indep x y) (h : MGood (.and x q (.un r y p))) (e : M.eval q v) :
    v.at' y = ∅ ∧ ∀ d, v.at' (d::y) = ∅ := by
  have m := h.and.2.un_seq
  have k := (h.1.2.2.2.2.2.2 y).resolve_right m
  refine ⟨absent h.and.1.1 k e,fun d => ?_⟩
  have l : (MPT.and x q (.un r y p)).concl y ≠ none := by
    rw [Weak.Marked.and_concl_of_ne i.ne.symm (i.symm.ne_cons 0) (i.symm.ne_cons 1),k]
    simpa using m
  have l' := h.child_none l d
  rw [Weak.Marked.and_concl_of_ne (i.symm.cons_ne d) (i.symm.cons_ne_cons d 0)
    (i.symm.cons_ne_cons d 1)] at l'
  exact absent h.and.1.1 (Option.or_eq_none_iff.mp l').1 e

lemma rot_andL (L : M.Laws G out) (i : Indep x y) (h : MGood (.and x (.un r y p) q))
    (g : In G p.concl) :
    M.eval (.and x (.un r y p) q) s ↔ M.eval (.un r y (.and x p q)) s := by
  have J {u v o} (e : M.eval p u) (f : M.eval q v)
      (a : M.on r (u.at' (i₀ r::y)) (u.at' (i₁ r::y))) :
      M.Join x (u.un r y) v o ↔ M.Join x u v o := by
    simp only [Join,St.at_un_child i,L.half_un h.and.1 g e a (indep_cons i.symm 0)]
  constructor
  · rintro ⟨_,v,o,⟨u,e,a,rfl⟩,f,b,c,rfl⟩
    obtain ⟨k,k'⟩ := sideL i h f
    refine ⟨_,⟨u,v,o,e,f,b,(J e f a).mp c,rfl⟩,?_,St.and_unL i k k'⟩
    simp only [St.at_and_child i.symm,k',Set.union_empty]; exact a
  · rintro ⟨_,⟨u,v,o,e,f,b,c,rfl⟩,a,rfl⟩
    obtain ⟨k,k'⟩ := sideL i h f
    simp only [St.at_and_child i.symm,k',Set.union_empty] at a
    exact ⟨_,v,o,⟨u,e,a,rfl⟩,f,b,(J e f a).mpr c,(St.and_unL i k k').symm⟩

lemma rot_andR (L : M.Laws G out) (i : Indep x y) (h : MGood (.and x q (.un r y p)))
    (g : In G p.concl) :
    M.eval (.and x q (.un r y p)) s ↔ M.eval (.un r y (.and x q p)) s := by
  have J {u v o} (e : M.eval p u) (f : M.eval q v)
      (a : M.on r (u.at' (i₀ r::y)) (u.at' (i₁ r::y))) :
      M.Join x v (u.un r y) o ↔ M.Join x v u o := by
    simp only [Join,St.at_un_child i,L.half_un h.and.2 g e a (indep_cons i.symm 1)]
  constructor
  · rintro ⟨v,_,o,f,⟨u,e,a,rfl⟩,b,c,rfl⟩
    obtain ⟨k,k'⟩ := sideR i h f
    refine ⟨_,⟨v,u,o,f,e,b,(J e f a).mp c,rfl⟩,?_,St.and_unR i k k'⟩
    simp only [St.at_and_child i.symm,k',Set.empty_union]; exact a
  · rintro ⟨_,⟨v,u,o,f,e,b,c,rfl⟩,a,rfl⟩
    obtain ⟨k,k'⟩ := sideR i h f
    simp only [St.at_and_child i.symm,k',Set.empty_union] at a
    exact ⟨v,_,o,f,⟨u,e,a,rfl⟩,b,(J e f a).mpr c,(St.and_unR i k k').symm⟩

lemma rot_aa00 (L : M.Laws G out) (c : Closed G) {P Q R : MPT} (i : Indep x y)
    (k : P.concl (0::x) ≠ none) (h : MGood (.and x (.and y P Q) R))
    (g : In G (MPT.and x (.and y P Q) R).concl) :
    M.eval (.and x (.and y P Q) R) s ↔ M.eval (.and y (.and x P R) Q) s := by
  have rt := Rotation.aa00 i k h
  have h' := rt.good
  have g' : In G (MPT.and y (.and x P R) Q).concl := rt.sound.2.2.concl.symm ▸ g
  obtain ⟨a,b,e⟩ := aaL_facts i h
  have gy := h.and.1
  have gx := h'.and.1
  have iy := g.andL c h
  have ix := g'.andL c h'
  have q0 : Q.concl (0::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_left k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.2.1
  have ky : P.concl (0::y) ≠ none := gy.1.2.2.1
  have X {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hv : M.eval Q v)
      (dy : Disjoint u.U v.U) (jy : M.Join y u v o) : M.Join x (u.and y v o) w o' ↔ M.Join x u w o' := by
    have z := absent wQ q0 hv
    simp only [Join,St.at_and_child i,z,Set.union_empty,Set.empty_union,
      L.half_andL gy iy hu hv dy jy (indep_cons i.symm _) k]
  have Y {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hw : M.eval R w)
      (dx : Disjoint u.U w.U) (jx : M.Join x u w o') : M.Join y (u.and x w o') v o ↔ M.Join y u v o := by
    have z := absent wR e.2.2.2.1 hw
    simp only [Join,St.at_and_child i.symm,z,Set.union_empty,Set.empty_union,
      L.half_andL gx ix hu hw dx jx (indep_cons i _) ky]
  have D {u v w : St ι κ} {o o' : Set κ} : (Disjoint u.U v.U ∧ Disjoint (u.and y v o).U w.U) ↔
      (Disjoint u.U w.U ∧ Disjoint (u.and x w o').U v.U) := by
    simp only [St.and,Set.disjoint_union_left,Set.disjoint_union_right,
      disjoint_comm (a := w.U),disjoint_comm (a := v.U) (b := u.U)]
    tauto
  have key {u v w : St ι κ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w)
      (o o' : Set κ) : (u.and y v o).and x w o' = (u.and x w o').and y v o := by
    ext j z
    · refine Set.ext_iff.mp (andS_aa00 i (mem_none (absent wQ b.1 hv)) (mem_none (absent wQ b.2.2.1 hv))
        (mem_none (absent wQ q0 hv)) (mem_none (absent wR e.2.1 hw)) (mem_none (absent wR e.2.2.2.1 hw))
        (mem_none (absent wR e.2.2.2.2 hw))) z
    · simp only [St.and,Set.mem_union]; tauto
  constructor
  · rintro ⟨_,w,o',⟨u,v,o,hu,hv,dy,jy,rfl⟩,hw,dx,jx,rfl⟩
    obtain ⟨dx',dy'⟩ := D.mp ⟨dy,dx⟩
    have jx' := (X hu hv dy jy).mp jx
    have jy' := (Y hu hw dx' jx').mpr jy
    exact ⟨_,v,o,⟨u,w,o',hu,hw,dx',jx',rfl⟩,hv,dy',jy',key hu hv hw o o'⟩
  · rintro ⟨_,v,o,⟨u,w,o',hu,hw,dx',jx',rfl⟩,hv,dy',jy',rfl⟩
    obtain ⟨dy,dx⟩ := D.mpr ⟨dx',dy'⟩
    have jy := (Y hu hw dx' jx').mp jy'
    have jx := (X hu hv dy jy).mpr jx'
    exact ⟨_,w,o',⟨u,v,o,hu,hv,dy,jy,rfl⟩,hw,dx,jx,(key hu hv hw o o').symm⟩

lemma rot_aa01 (L : M.Laws G out) (c : Closed G) {P Q R : MPT} (i : Indep x y)
    (k : Q.concl (0::x) ≠ none) (h : MGood (.and x (.and y P Q) R))
    (g : In G (MPT.and x (.and y P Q) R).concl) :
    M.eval (.and x (.and y P Q) R) s ↔ M.eval (.and y P (.and x Q R)) s := by
  have rt := Rotation.aa01 i k h
  have h' := rt.good
  have g' : In G (MPT.and y P (.and x Q R)).concl := rt.sound.2.2.concl.symm ▸ g
  obtain ⟨a,b,e⟩ := aaL_facts i h
  have gy := h.and.1
  have gx := h'.and.2
  have iy := g.andL c h
  have ix := g'.andR c h'
  have q0 : P.concl (0::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_right k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.2.1
  have ky : Q.concl (1::y) ≠ none := gy.1.2.2.2.1
  have X {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hv : M.eval Q v)
      (dy : Disjoint u.U v.U) (jy : M.Join y u v o) : M.Join x (u.and y v o) w o' ↔ M.Join x v w o' := by
    have z := absent wP q0 hu
    simp only [Join,St.at_and_child i,z,Set.union_empty,Set.empty_union,
      L.half_andR gy iy hu hv dy jy (indep_cons i.symm _) k]
  have Y {u v w : St ι κ} {o o' : Set κ} (hv : M.eval Q v) (hw : M.eval R w)
      (dx : Disjoint v.U w.U) (jx : M.Join x v w o') : M.Join y u (v.and x w o') o ↔ M.Join y u v o := by
    have z := absent wR e.2.2.2.2 hw
    simp only [Join,St.at_and_child i.symm,z,Set.union_empty,Set.empty_union,
      L.half_andL gx ix hv hw dx jx (indep_cons i _) ky]
  have D {u v w : St ι κ} {o o' : Set κ} : (Disjoint u.U v.U ∧ Disjoint (u.and y v o).U w.U) ↔
      (Disjoint v.U w.U ∧ Disjoint u.U (v.and x w o').U) := by
    simp only [St.and,Set.disjoint_union_left,Set.disjoint_union_right,
      disjoint_comm (a := w.U),disjoint_comm (a := v.U) (b := u.U)]
    tauto
  have key {u v w : St ι κ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w)
      (o o' : Set κ) : (u.and y v o).and x w o' = u.and y (v.and x w o') o := by
    ext j z
    · refine Set.ext_iff.mp (andS_aa01 i (mem_none (absent wP a.1 hu)) (mem_none (absent wP a.2.2.1 hu))
        (mem_none (absent wP q0 hu)) (mem_none (absent wR e.2.1 hw)) (mem_none (absent wR e.2.2.2.1 hw))
        (mem_none (absent wR e.2.2.2.2 hw))) z
    · simp only [St.and,Set.mem_union]; tauto
  constructor
  · rintro ⟨_,w,o',⟨u,v,o,hu,hv,dy,jy,rfl⟩,hw,dx,jx,rfl⟩
    obtain ⟨dx',dy'⟩ := D.mp ⟨dy,dx⟩
    have jx' := (X hu hv dy jy).mp jx
    have jy' := (Y hv hw dx' jx').mpr jy
    exact ⟨u,_,o,hu,⟨v,w,o',hv,hw,dx',jx',rfl⟩,dy',jy',key hu hv hw o o'⟩
  · rintro ⟨u,_,o,hu,⟨v,w,o',hv,hw,dx',jx',rfl⟩,dy',jy',rfl⟩
    obtain ⟨dy,dx⟩ := D.mpr ⟨dx',dy'⟩
    have jy := (Y hv hw dx' jx').mp jy'
    have jx := (X hu hv dy jy).mpr jx'
    exact ⟨_,w,o',⟨u,v,o,hu,hv,dy,jy,rfl⟩,hw,dx,jx,(key hu hv hw o o').symm⟩

lemma rot_aa10 (L : M.Laws G out) (c : Closed G) {P Q R : MPT} (i : Indep x y)
    (k : P.concl (1::x) ≠ none) (h : MGood (.and x R (.and y P Q)))
    (g : In G (MPT.and x R (.and y P Q)).concl) :
    M.eval (.and x R (.and y P Q)) s ↔ M.eval (.and y (.and x R P) Q) s := by
  have rt := Rotation.aa10 i k h
  have h' := rt.good
  have g' : In G (MPT.and y (.and x R P) Q).concl := rt.sound.2.2.concl.symm ▸ g
  obtain ⟨a,b,e⟩ := aaR_facts i h
  have gy := h.and.2
  have gx := h'.and.1
  have iy := g.andR c h
  have ix := g'.andL c h'
  have q0 : Q.concl (1::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_left k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.1.1
  have ky : P.concl (0::y) ≠ none := gy.1.2.2.1
  have X {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hv : M.eval Q v)
      (dy : Disjoint u.U v.U) (jy : M.Join y u v o) : M.Join x w (u.and y v o) o' ↔ M.Join x w u o' := by
    have z := absent wQ q0 hv
    simp only [Join,St.at_and_child i,z,Set.union_empty,Set.empty_union,
      L.half_andL gy iy hu hv dy jy (indep_cons i.symm _) k]
  have Y {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hw : M.eval R w)
      (dx : Disjoint w.U u.U) (jx : M.Join x w u o') : M.Join y (w.and x u o') v o ↔ M.Join y u v o := by
    have z := absent wR e.2.2.2.1 hw
    simp only [Join,St.at_and_child i.symm,z,Set.union_empty,Set.empty_union,
      L.half_andR gx ix hw hu dx jx (indep_cons i _) ky]
  have D {u v w : St ι κ} {o o' : Set κ} : (Disjoint u.U v.U ∧ Disjoint w.U (u.and y v o).U) ↔
      (Disjoint w.U u.U ∧ Disjoint (w.and x u o').U v.U) := by
    simp only [St.and,Set.disjoint_union_left,Set.disjoint_union_right,
      disjoint_comm (a := w.U),disjoint_comm (a := v.U) (b := u.U)]
    tauto
  have key {u v w : St ι κ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w)
      (o o' : Set κ) : w.and x (u.and y v o) o' = (w.and x u o').and y v o := by
    ext j z
    · refine Set.ext_iff.mp (andS_aa10 i (mem_none (absent wQ b.1 hv)) (mem_none (absent wQ b.2.2.1 hv))
        (mem_none (absent wQ q0 hv)) (mem_none (absent wR e.2.1 hw)) (mem_none (absent wR e.2.2.2.1 hw))
        (mem_none (absent wR e.2.2.2.2 hw))) z
    · simp only [St.and,Set.mem_union]; tauto
  constructor
  · rintro ⟨w,_,o',hw,⟨u,v,o,hu,hv,dy,jy,rfl⟩,dx,jx,rfl⟩
    obtain ⟨dx',dy'⟩ := D.mp ⟨dy,dx⟩
    have jx' := (X hu hv dy jy).mp jx
    have jy' := (Y hu hw dx' jx').mpr jy
    exact ⟨_,v,o,⟨w,u,o',hw,hu,dx',jx',rfl⟩,hv,dy',jy',key hu hv hw o o'⟩
  · rintro ⟨_,v,o,⟨w,u,o',hw,hu,dx',jx',rfl⟩,hv,dy',jy',rfl⟩
    obtain ⟨dy,dx⟩ := D.mpr ⟨dx',dy'⟩
    have jy := (Y hu hw dx' jx').mp jy'
    have jx := (X hu hv dy jy).mpr jx'
    exact ⟨w,_,o',hw,⟨u,v,o,hu,hv,dy,jy,rfl⟩,dx,jx,(key hu hv hw o o').symm⟩

lemma rot_aa11 (L : M.Laws G out) (c : Closed G) {P Q R : MPT} (i : Indep x y)
    (k : Q.concl (1::x) ≠ none) (h : MGood (.and x R (.and y P Q)))
    (g : In G (MPT.and x R (.and y P Q)).concl) :
    M.eval (.and x R (.and y P Q)) s ↔ M.eval (.and y P (.and x R Q)) s := by
  have rt := Rotation.aa11 i k h
  have h' := rt.good
  have g' : In G (MPT.and y P (.and x R Q)).concl := rt.sound.2.2.concl.symm ▸ g
  obtain ⟨a,b,e⟩ := aaR_facts i h
  have gy := h.and.2
  have gx := h'.and.2
  have iy := g.andR c h
  have ix := g'.andR c h'
  have q0 : P.concl (1::x) = none := (gy.1.2.2.2.2.2.2 _).resolve_right k
  have wP := gy.and.1.1
  have wQ := gy.and.2.1
  have wR := h.and.1.1
  have ky : Q.concl (1::y) ≠ none := gy.1.2.2.2.1
  have X {u v w : St ι κ} {o o' : Set κ} (hu : M.eval P u) (hv : M.eval Q v)
      (dy : Disjoint u.U v.U) (jy : M.Join y u v o) : M.Join x w (u.and y v o) o' ↔ M.Join x w v o' := by
    have z := absent wP q0 hu
    simp only [Join,St.at_and_child i,z,Set.union_empty,Set.empty_union,
      L.half_andR gy iy hu hv dy jy (indep_cons i.symm _) k]
  have Y {u v w : St ι κ} {o o' : Set κ} (hv : M.eval Q v) (hw : M.eval R w)
      (dx : Disjoint w.U v.U) (jx : M.Join x w v o') : M.Join y u (w.and x v o') o ↔ M.Join y u v o := by
    have z := absent wR e.2.2.2.2 hw
    simp only [Join,St.at_and_child i.symm,z,Set.union_empty,Set.empty_union,
      L.half_andR gx ix hw hv dx jx (indep_cons i _) ky]
  have D {u v w : St ι κ} {o o' : Set κ} : (Disjoint u.U v.U ∧ Disjoint w.U (u.and y v o).U) ↔
      (Disjoint w.U v.U ∧ Disjoint u.U (w.and x v o').U) := by
    simp only [St.and,Set.disjoint_union_left,Set.disjoint_union_right,
      disjoint_comm (a := w.U),disjoint_comm (a := v.U) (b := u.U)]
    tauto
  have key {u v w : St ι κ} (hu : M.eval P u) (hv : M.eval Q v) (hw : M.eval R w)
      (o o' : Set κ) : w.and x (u.and y v o) o' = u.and y (w.and x v o') o := by
    ext j z
    · refine Set.ext_iff.mp (andS_aa11 i (mem_none (absent wP a.1 hu)) (mem_none (absent wP a.2.2.1 hu))
        (mem_none (absent wP q0 hu)) (mem_none (absent wR e.2.1 hw)) (mem_none (absent wR e.2.2.2.1 hw))
        (mem_none (absent wR e.2.2.2.2 hw))) z
    · simp only [St.and,Set.mem_union]; tauto
  constructor
  · rintro ⟨w,_,o',hw,⟨u,v,o,hu,hv,dy,jy,rfl⟩,dx,jx,rfl⟩
    obtain ⟨dx',dy'⟩ := D.mp ⟨dy,dx⟩
    have jx' := (X hu hv dy jy).mp jx
    have jy' := (Y hv hw dx' jx').mpr jy
    exact ⟨u,_,o,hu,⟨w,v,o',hw,hv,dx',jx',rfl⟩,dy',jy',key hu hv hw o o'⟩
  · rintro ⟨u,_,o,hu,⟨w,v,o',hw,hv,dx',jx',rfl⟩,dy',jy',rfl⟩
    obtain ⟨dy,dx⟩ := D.mpr ⟨dx',dy'⟩
    have jy := (Y hv hw dx' jx').mp jy'
    have jx := (X hu hv dy jy).mpr jx'
    exact ⟨w,_,o',hw,⟨u,v,o,hu,hv,dy,jy,rfl⟩,dx,jx,(key hu hv hw o o').symm⟩

lemma rot_comm (L : M.Laws G out) (h : MGood (.un .ctr x p)) :
    M.eval (.un .ctr x p) s ↔ M.eval (.un .ctr x (p.readdress (commMap x))) s := by
  obtain ⟨d,a,b,c⟩ := comm_spec h
  have h' : MGood (.un .ctr x (p.readdress (commMap x))) := (Rotation.ctrComm h).good
  have ev {u : St ι κ} : M.eval (p.readdress (commMap x)) (u.move (commMap x)) ↔ M.eval p u := by
    refine moved L h.un h'.un d fun z m => ?_
    rcases ctr_roots h m with rfl | rfl | i
    · rw [a,base_two,base_three]
    · rw [b,base_two,base_three]
    · rw [c z i]
  have two : (commMap x).symm (2::x) = 3::x := commMap_symm_two x
  have three : (commMap x).symm (3::x) = 2::x := commMap_symm_three x
  have key {u : St ι κ} (hu : M.eval p u) : (u.move (commMap x)).un .ctr x = u.un .ctr x := by
    refine st_ext (fun z => ?_) rfl
    by_cases f : z = x
    · subst f
      rw [St.at_un_self,St.at_un_self]
      change (u.at' ((commMap z).symm (2::z)) ∪ u.at' ((commMap z).symm (3::z))) = _
      rw [two,three,Set.union_comm]; rfl
    by_cases f₂ : z = 2::x
    · subst f₂; ext c; simp [St.at',St.un,mem_unS f,i₀]
    by_cases f₃ : z = 3::x
    · subst f₃; ext c; simp [St.at',St.un,mem_unS f,i₁]
    rw [St.at_un (r := .ctr) f f₂ f₃,St.at_un (r := .ctr) f f₂ f₃,St.at_move']
    by_cases i : Indep x z
    · rw [show (commMap x).symm z = z from by rw [Equiv.symm_apply_eq,c z i]]
    have e₁ : p.concl z = none := by
      by_contra m; rcases ctr_roots h m with e | e | e
      exacts [f₂ e,f₃ e,i e]
    have e₂ : p.concl ((commMap x).symm z) = none := by
      by_contra m; rcases ctr_roots h m with e | e | e
      · exact f₃ (by rw [← a,← e,Equiv.apply_symm_apply])
      · exact f₂ (by rw [← b,← e,Equiv.apply_symm_apply])
      · have := c _ e; rw [Equiv.apply_symm_apply] at this; exact i (this ▸ e)
    rw [absent h.un.1 e₁ hu,absent h.un.1 e₂ hu]
  constructor
  · rintro ⟨u,e,k,rfl⟩
    refine ⟨_,ev.mpr e,?_,(key e).symm⟩
    change M.on .ctr (u.at' ((commMap x).symm (2::x))) (u.at' ((commMap x).symm (3::x)))
    rw [two,three]; exact L.on_comm k
  · rintro ⟨w,e,k,rfl⟩
    rw [← move_symm (u := w) (τ := commMap x)] at e k ⊢
    generalize w.move (commMap x).symm = u at e k ⊢
    have e' := ev.mp e
    refine ⟨u,e',?_,key e'⟩
    change M.on .ctr (u.at' ((commMap x).symm (2::x))) (u.at' ((commMap x).symm (3::x))) at k
    rw [two,three] at k; exact L.on_comm k

lemma rot_assoc (L : M.Laws G out) (h : MGood (.un .ctr x (.un .ctr (2::x) p))) :
    M.eval (.un .ctr x (.un .ctr (2::x) p)) s ↔
      M.eval (.un .ctr x (.un .ctr (3::x) (p.readdress (assocMap x)))) s := by
  obtain ⟨d,a,b,c,e⟩ := assoc_spec h
  have h' : MGood (.un .ctr x (.un .ctr (3::x) (p.readdress (assocMap x)))) :=
    (Rotation.ctrAssoc h).good
  have s₁ : (assocMap x).symm (2::x) = 2::2::x := assocMap_symm_2 x
  have s₂ : (assocMap x).symm (2::3::x) = 3::2::x := assocMap_symm_23 x
  have s₃ : (assocMap x).symm (3::3::x) = 3::x := assocMap_symm_33 x
  have root {z : Addr} (w : p.concl z ≠ none) :
      z = 2::2::x ∨ z = 3::2::x ∨ z = 3::x ∨ Indep x z := by
    rcases ctr_roots h.un w with i | i | i
    · exact .inl i
    · exact .inr (.inl i)
    have m : (MPT.un .ctr (2::x) p).concl z ≠ none := by
      simp only [MPT.concl]
      rw [unOp_of_ne _ _ i.ne.symm (i.symm.not_mem_inputs _)]
      exact w
    rcases ctr_roots h m with j | j | j
    · exact (i.ne j.symm).elim
    · exact .inr (.inr (.inl j))
    · exact .inr (.inr (.inr j))
  have ev {u : St ι κ} : M.eval (p.readdress (assocMap x)) (u.move (assocMap x)) ↔ M.eval p u := by
    refine moved L h.un.un h'.un.un d fun z m => ?_
    rcases root m with rfl | rfl | rfl | i
    · rw [a,base_two,base_two,base_two]
    · rw [b,base_two,base_three,base_three,base_two]
    · rw [c,base_three]
    · rw [e z i]
  have n₀ (d : ℕ) : d::x ≠ x := cons_ne_self d x
  have n₂ (d e k : ℕ) : d::e::x ≠ k::x := by intro f; have := congrArg List.length f; simp at this
  have n₃ (d e k : ℕ) : k::x ≠ d::e::x := (n₂ d e k).symm
  have l₂ {u : St ι κ} : (u.un .ctr (2::x)).at' (2::x) = u.at' (2::2::x) ∪ u.at' (3::2::x) :=
    St.at_un_self
  have l₃ {u : St ι κ} : (u.un .ctr (2::x)).at' (3::x) = u.at' (3::x) :=
    St.at_un (by simp) (n₃ _ _ _) (n₃ _ _ _)
  have k₃ {u : St ι κ} : (u.un .ctr (3::x)).at' (3::x) = u.at' (2::3::x) ∪ u.at' (3::3::x) :=
    St.at_un_self
  have k₂ {u : St ι κ} : (u.un .ctr (3::x)).at' (2::x) = u.at' (2::x) :=
    St.at_un (by simp) (n₃ _ _ _) (n₃ _ _ _)
  have key {u : St ι κ} (hu : M.eval p u) :
      ((u.move (assocMap x)).un .ctr (3::x)).un .ctr x = (u.un .ctr (2::x)).un .ctr x := by
    refine st_ext (fun z => ?_) rfl
    by_cases f : z = x
    · subst f
      rw [St.at_un_self,St.at_un_self]
      change ((u.move (assocMap z)).un .ctr (3::z)).at' (2::z) ∪
        ((u.move (assocMap z)).un .ctr (3::z)).at' (3::z) =
        (u.un .ctr (2::z)).at' (2::z) ∪ (u.un .ctr (2::z)).at' (3::z)
      rw [l₂,l₃,k₂,k₃,St.at_move',St.at_move',St.at_move',s₁,s₂,s₃,Set.union_assoc]
    by_cases f₂ : z = 2::x
    · subst f₂; ext c; simp [St.at',St.un,mem_unS f,i₀]
    by_cases f₃ : z = 3::x
    · subst f₃; ext c; simp [St.at',St.un,mem_unS f,i₁]
    rw [St.at_un (r := .ctr) f f₂ f₃,St.at_un (r := .ctr) f f₂ f₃]
    by_cases g₁ : z = 2::2::x
    · subst g₁
      rw [St.at_un f₃ (by simp [i₀]) (by simp [i₁]),St.at_move']
      have q₁ : (u.un .ctr (2::x)).at' (2::2::x) = ∅ := by
        ext c; simp [St.at',St.un,mem_unS f₂,i₀]
      rw [q₁]
      by_contra m
      have w := roots h.un.un.1 hu m
      have j := Equiv.apply_symm_apply (assocMap x) (2::2::x)
      rcases root w with e' | e' | e' | e'
      · rw [e',a] at j; exact n₃ _ _ _ j
      · rw [e',b] at j; simp at j
      · rw [e',c] at j; simp at j
      · have := e _ e'; rw [j] at this; rw [← this] at e'; exact e'.1 ⟨[2,2],rfl⟩
    by_cases g₂ : z = 3::2::x
    · subst g₂
      rw [St.at_un f₃ (by simp [i₀]) (by simp [i₁]),St.at_move']
      have q₁ : (u.un .ctr (2::x)).at' (3::2::x) = ∅ := by
        ext c; simp [St.at',St.un,mem_unS f₂,i₁]
      rw [q₁]
      by_contra m
      have w := roots h.un.un.1 hu m
      have j := Equiv.apply_symm_apply (assocMap x) (3::2::x)
      rcases root w with e' | e' | e' | e'
      · rw [e',a] at j; exact n₃ _ _ _ j
      · rw [e',b] at j; simp at j
      · rw [e',c] at j; simp at j
      · have := e _ e'; rw [j] at this; rw [← this] at e'; exact e'.1 ⟨[3,2],rfl⟩
    rw [St.at_un (r := .ctr) f₂ g₁ g₂]
    by_cases g₃ : z = 2::3::x
    · subst g₃
      have q₁ : ((u.move (assocMap x)).un .ctr (3::x)).at' (2::3::x) = ∅ := by
        ext c; simp [St.at',St.un,mem_unS f₃,i₀]
      rw [q₁]
      by_contra m
      rcases root (roots h.un.un.1 hu (Ne.symm m)) with e' | e' | e' | e'
      · simp at e'
      · simp at e'
      · simp at e'
      · exact e'.1 ⟨[2,3],rfl⟩
    by_cases g₄ : z = 3::3::x
    · subst g₄
      have q₁ : ((u.move (assocMap x)).un .ctr (3::x)).at' (3::3::x) = ∅ := by
        ext c; simp [St.at',St.un,mem_unS f₃,i₁]
      rw [q₁]
      by_contra m
      rcases root (roots h.un.un.1 hu (Ne.symm m)) with e' | e' | e' | e'
      · simp at e'
      · simp at e'
      · simp at e'
      · exact e'.1 ⟨[3,3],rfl⟩
    rw [St.at_un (r := .ctr) f₃ g₃ g₄,St.at_move']
    by_cases i : Indep x z
    · rw [show (assocMap x).symm z = z from by rw [Equiv.symm_apply_eq,e z i]]
    have e₁ : p.concl z = none := by
      by_contra m; rcases root m with k | k | k | k
      exacts [g₁ k,g₂ k,f₃ k,i k]
    have e₂ : p.concl ((assocMap x).symm z) = none := by
      by_contra m
      have j := Equiv.apply_symm_apply (assocMap x) z
      rcases root m with k | k | k | k
      · rw [k,a] at j; exact f₂ j.symm
      · rw [k,b] at j; exact g₃ j.symm
      · rw [k,c] at j; exact g₄ j.symm
      · have := e _ k; rw [j] at this; exact i (this ▸ k)
    rw [absent h.un.un.1 e₁ hu,absent h.un.un.1 e₂ hu]
  constructor
  · rintro ⟨_,⟨u,g,j,rfl⟩,j',rfl⟩
    change M.on .ctr ((u.un .ctr (2::x)).at' (2::x)) ((u.un .ctr (2::x)).at' (3::x)) at j'
    rw [l₂,l₃] at j'
    obtain ⟨f,f'⟩ := L.on_assoc j j'
    refine ⟨_,⟨_,ev.mpr g,?_,rfl⟩,?_,(key g).symm⟩
    · change M.on .ctr (u.at' ((assocMap x).symm (2::3::x))) (u.at' ((assocMap x).symm (3::3::x)))
      rw [s₂,s₃]; exact f
    · change M.on .ctr (((u.move (assocMap x)).un .ctr (3::x)).at' (2::x))
        (((u.move (assocMap x)).un .ctr (3::x)).at' (3::x))
      rw [k₂,k₃,St.at_move',St.at_move',St.at_move',s₁,s₂,s₃]; exact f'
  · rintro ⟨_,⟨w,g,j,rfl⟩,j',rfl⟩
    rw [← move_symm (u := w) (τ := assocMap x)] at g j j' ⊢
    generalize w.move (assocMap x).symm = u at g j j' ⊢
    have g' := ev.mp g
    change M.on .ctr (u.at' ((assocMap x).symm (2::3::x))) (u.at' ((assocMap x).symm (3::3::x))) at j
    change M.on .ctr (((u.move (assocMap x)).un .ctr (3::x)).at' (2::x))
        (((u.move (assocMap x)).un .ctr (3::x)).at' (3::x)) at j'
    rw [k₂,k₃,St.at_move',St.at_move',St.at_move',s₁,s₂,s₃] at j'
    rw [s₂,s₃] at j
    obtain ⟨f,f'⟩ := L.on_assoc (L.on_comm j) (by rw [Set.union_comm]; exact L.on_comm j')
    refine ⟨_,⟨u,g',L.on_comm f,rfl⟩,?_,key g'⟩
    change M.on .ctr ((u.un .ctr (2::x)).at' (2::x)) ((u.un .ctr (2::x)).at' (3::x))
    rw [l₂,l₃,Set.union_comm]; exact L.on_comm f'

/-! ## Mix -/

lemma add_child (h : MGood (.mix p q)) (m : p.concl y ≠ none) (e : M.eval q v) :
    v.at' y = ∅ ∧ ∀ d, v.at' (d::y) = ∅ := by
  refine ⟨absent h.mix.2.1 ((h.1.2.2 y).resolve_left m) e,fun d => absent h.mix.2.1 ?_ e⟩
  have := h.child_none (mix_ne_none_left (t₁ := p) (t₂ := q) m) d
  simp only [MPT.concl,mixOp] at this
  exact (Option.or_eq_none_iff.mp this).2

lemma un_add (a : v.at' y = ∅) (b : ∀ d, v.at' (d::y) = ∅) :
    (u.un r y).add v = (u.add v).un r y := by
  refine st_ext (fun z => ?_) rfl
  by_cases f : z = y
  · subst f; rw [at_add,St.at_un_self,St.at_un_self,at_add,at_add,a,b,b]; simp
  by_cases f₀ : z = i₀ r::y
  · subst f₀; rw [at_add,b]; ext c; simp [St.at',St.un,mem_unS f]
  by_cases f₁ : z = i₁ r::y
  · subst f₁; rw [at_add,b]; ext c; simp [St.at',St.un,mem_unS f]
  rw [at_add,St.at_un f f₀ f₁,St.at_un f f₀ f₁,at_add]

lemma rot_mixL (h : MGood (.mix (.un r y p) q)) :
    M.eval (.mix (.un r y p) q) s ↔ M.eval (.un r y (.mix p q)) s := by
  constructor
  · rintro ⟨_,v,⟨u,e,a,rfl⟩,f,d,rfl⟩
    obtain ⟨k,k'⟩ := add_child h h.mix.1.un_seq f
    exact ⟨_,⟨u,v,e,f,d,rfl⟩,by simpa only [at_add,k',Set.union_empty] using a,un_add k k'⟩
  · rintro ⟨_,⟨u,v,e,f,d,rfl⟩,a,rfl⟩
    obtain ⟨k,k'⟩ := add_child h h.mix.1.un_seq f
    exact ⟨_,v,⟨u,e,by simpa only [at_add,k',Set.union_empty] using a,rfl⟩,f,d,(un_add k k').symm⟩

lemma mix_comm : M.eval (.mix p q) s ↔ M.eval (.mix q p) s := by
  constructor <;> · rintro ⟨u,v,e,f,d,rfl⟩; exact ⟨v,u,f,e,d.symm,St.add_comm _ _⟩

lemma half_mixR (L : M.Laws G out) (h : MGood (.mix p q)) (g : In G (MPT.mix p q).concl)
    (e : M.eval p u) (f : M.eval q v) (d : Disjoint u.U v.U) (m : q.concl z ≠ none) :
    M.half (u.add v) z ↔ M.half v z := by
  have c : (MPT.mix q p).concl = (MPT.mix p q).concl := (mixOp_comm _ _ h.1.2.2).symm
  rw [St.add_comm]
  exact L.half_mix (Rotation.mixComm h).good (c ▸ g) f e d.symm m

lemma perm_mixR (L : M.Laws G out) (h : MGood (.mix p q)) (g : In G (MPT.mix p q).concl)
    (e : M.eval p u) (f : M.eval q v) (d : Disjoint u.U v.U) (m : q.concl z ≠ none)
    (k : ¬ (out .m2mixL ∧ out .m2mixR)) :
    M.perm (MPT.mix p q).concl (u.add v) z ↔ M.perm q.concl v z := by
  have c : (MPT.mix q p).concl = (MPT.mix p q).concl := (mixOp_comm _ _ h.1.2.2).symm
  rw [St.add_comm,← c]
  exact L.perm_mix (Rotation.mixComm h).good (c ▸ g) f e d.symm m k

lemma and_addL (a : w.at' x = ∅) (b : ∀ d, w.at' (d::x) = ∅) :
    (u.and x v o).add w = (u.add w).and x v o := by
  refine st_ext (fun z => ?_) (by simp only [St.and,St.add]; exact Set.union_right_comm _ _ _)
  by_cases f : z = x
  · subst f; rw [at_add,St.at_and_self,St.at_and_self,a,Set.union_empty]
  by_cases f₀ : z = 0::x
  · subst f₀; rw [at_add,b]; ext c; simp [St.at',St.and,mem_andS f]
  by_cases f₁ : z = 1::x
  · subst f₁; rw [at_add,b]; ext c; simp [St.at',St.and,mem_andS f]
  rw [at_add,St.at_and f f₀ f₁,St.at_and f f₀ f₁,at_add,Set.union_right_comm]

lemma and_addR (a : w.at' x = ∅) (b : ∀ d, w.at' (d::x) = ∅) :
    (u.and x v o).add w = u.and x (v.add w) o := by
  refine st_ext (fun z => ?_) (by simp only [St.and,St.add]; exact Set.union_assoc _ _ _)
  by_cases f : z = x
  · subst f; rw [at_add,St.at_and_self,St.at_and_self,a,Set.union_empty]
  by_cases f₀ : z = 0::x
  · subst f₀; rw [at_add,b]; ext c; simp [St.at',St.and,mem_andS f]
  by_cases f₁ : z = 1::x
  · subst f₁; rw [at_add,b]; ext c; simp [St.at',St.and,mem_andS f]
  rw [at_add,St.at_and f f₀ f₁,St.at_and f f₀ f₁,at_add,Set.union_assoc]

lemma rot_ma00 (L : M.Laws G out) (c : Closed G) (h : MGood (.mix (.and x p q) t))
    (g : In G (MPT.mix (.and x p q) t).concl) :
    M.eval (.mix (.and x p q) t) s ↔ M.eval (.and x (.mix p t) q) s := by
  have rt := Rotation.ma00 h
  have h' := rt.good
  have g' : In G (MPT.mix p t).concl := (rt.sound.2.2.concl.symm ▸ g : In G (MPT.and x (.mix p t) q).concl).andL c h'
  have J {u v w : St ι κ} {o} (e : M.eval p u) (f : M.eval t w) (d : Disjoint u.U w.U) :
      M.Join x (u.add w) v o ↔ M.Join x u v o := by
    have k := (add_child h h.mix.1.and_self f).2 0
    simp only [Join,at_add,k,Set.union_empty,L.half_mix h'.and.1 g' e f d h.mix.1.1.2.2.1]
  constructor
  · rintro ⟨_,w,⟨u,v,o,e,f,d,j,rfl⟩,f',d',rfl⟩
    obtain ⟨k,k'⟩ := add_child h h.mix.1.and_self f'
    have d' := Set.disjoint_union_left.mp d'
    exact ⟨_,v,o,⟨u,w,e,f',d'.1,rfl⟩,f,Set.disjoint_union_left.mpr ⟨d,d'.2.symm⟩,
      (J e f' d'.1).mpr j,and_addL k k'⟩
  · rintro ⟨_,v,o,⟨u,w,e,f',a,rfl⟩,f,b,j,rfl⟩
    obtain ⟨k,k'⟩ := add_child h h.mix.1.and_self f'
    have b := Set.disjoint_union_left.mp b
    exact ⟨_,w,⟨u,v,o,e,f,b.1,(J e f' a).mp j,rfl⟩,f',Set.disjoint_union_left.mpr ⟨a,b.2.symm⟩,
      (and_addL k k').symm⟩

lemma rot_ma01 (L : M.Laws G out) (c : Closed G) (h : MGood (.mix (.and x p q) t))
    (g : In G (MPT.mix (.and x p q) t).concl) :
    M.eval (.mix (.and x p q) t) s ↔ M.eval (.and x p (.mix q t)) s := by
  have rt := Rotation.ma01 h
  have h' := rt.good
  have g' : In G (MPT.mix q t).concl := (rt.sound.2.2.concl.symm ▸ g : In G (MPT.and x p (.mix q t)).concl).andR c h'
  have J {u v w : St ι κ} {o} (e : M.eval q v) (f : M.eval t w) (d : Disjoint v.U w.U) :
      M.Join x u (v.add w) o ↔ M.Join x u v o := by
    have k := (add_child h h.mix.1.and_self f).2 1
    simp only [Join,at_add,k,Set.union_empty,L.half_mix h'.and.2 g' e f d h.mix.1.1.2.2.2.1]
  constructor
  · rintro ⟨_,w,⟨u,v,o,e,f,d,j,rfl⟩,f',d',rfl⟩
    obtain ⟨k,k'⟩ := add_child h h.mix.1.and_self f'
    have d' := Set.disjoint_union_left.mp d'
    exact ⟨u,_,o,e,⟨v,w,f,f',d'.2,rfl⟩,Set.disjoint_union_right.mpr ⟨d,d'.1⟩,
      (J f f' d'.2).mpr j,and_addR k k'⟩
  · rintro ⟨u,_,o,e,⟨v,w,f,f',a,rfl⟩,b,j,rfl⟩
    obtain ⟨k,k'⟩ := add_child h h.mix.1.and_self f'
    have b := Set.disjoint_union_right.mp b
    exact ⟨_,w,⟨u,v,o,e,f,b.1,(J f f' a).mp j,rfl⟩,f',Set.disjoint_union_left.mpr ⟨b.2,a⟩,
      (and_addR k k').symm⟩

lemma mix_comm_in (C : Context) (h : MGood (.mix p q)) :
    M.eval (C.plug (.mix p q)) s ↔ M.eval (C.plug (.mix q p)) s := by
  have c : (MPT.mix p q).concl = (MPT.mix q p).concl := mixOp_comm _ _ h.1.2.2
  rw [ctx C c (funext fun s => propext mix_comm)]

end PWS.LKStar.G12.Tint.Col
