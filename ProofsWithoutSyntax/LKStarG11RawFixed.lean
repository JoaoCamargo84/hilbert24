import ProofsWithoutSyntax.LKStarG11RawEv

/-! # G11-b: the fixed moves keep the values

`ev_rotation`, `ev_garbage` and `ev_gen`: all moves of `GenMove` keep `ev`. O5 needs a condition on
the two formulas of its axiom, stated in `Quiet`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {p q t u h ρ : FPT} {x y z a b c : Addr} {A B C D : Formula} {Γ : ASeq} {r s : URule}

namespace Val

variable {v : Vl}

/-! ## Rotations -/

lemma op_congr {P Q P' Q' : Prop} (e : P ↔ P') (f : Q ↔ Q') : v.op P Q ↔ v.op P' Q' := by
  rw [propext e,propext f]

lemma rv_congr {N M : Addr → Prop} (e : ∀ d ∈ r.digits, N (d::x) ↔ M (d::x)) :
    v.rv x N r ↔ v.rv x M r := by
  cases r with
  | or₀ => exact or_congr_left (e 0 (by simp [URule.digits]))
  | or₁ => exact or_congr_right (e 1 (by simp [URule.digits]))
  | or₂ | ctr => exact or_congr (e _ (by simp [URule.digits])) (e _ (by simp [URule.digits]))

/-- Outside the principal address and the inputs a unary rule changes nothing. -/
lemma ev_un_of (n : z ≠ x) (m : z ∉ Inputs r x) : ev v (.un r x t) z ↔ ev v t z := by
  simp [ev,n,m]

lemma ev_un_self : ev v (.un r x t) x ↔ v.rv x (ev v t) r := by simp [ev]

lemma ev_un_input (m : z ∈ Inputs r x) : ¬ ev v (.un r x t) z := by
  rintro (⟨rfl,-⟩ | ⟨-,k,-⟩)
  · obtain ⟨d,-,e⟩ := mem_inputs.mp m; exact cons_ne_self d z e.symm
  · exact k m

lemma ev_and_self : ev v (.and x p q) x ↔ v.op (ev v p (0::x)) (ev v q (1::x)) := by simp [ev]

lemma ev_and_of (n : z ≠ x) (n₀ : z ≠ 0::x) (n₁ : z ≠ 1::x) :
    ev v (.and x p q) z ↔ ev v p z ∨ ev v q z := by simp [ev,n,n₀,n₁]

lemma cons_ne' (h : Indep x y) {d : ℕ} : d::x ≠ y := fun e => h.1 (e ▸ List.suffix_cons _ _)

lemma cons_out (h : Indep x y) {d : ℕ} : d::x ∉ Inputs s y := fun m => by
  obtain ⟨e,-,k⟩ := mem_inputs.mp m
  exact h.ne (List.cons.inj k).2

lemma ne_inputs (h : Indep x y) : x ∉ Inputs s y := fun m => by
  obtain ⟨e,-,k⟩ := mem_inputs.mp m
  exact h.2 (k ▸ List.suffix_cons _ _)

theorem ev_uu (h : Indep x y) :
    ev v (.un r x (.un s y t)) = ev v (.un s y (.un r x t)) := by
  have R : v.rv x (ev v (.un s y t)) r ↔ v.rv x (ev v t) r :=
    rv_congr fun d _ => ev_un_of (cons_ne' h) (cons_out h)
  have S : v.rv y (ev v (.un r x t)) s ↔ v.rv y (ev v t) s :=
    rv_congr fun d _ => ev_un_of (cons_ne' h.symm) (cons_out h.symm)
  funext z
  apply propext
  by_cases e : z = x
  · subst e
    rw [ev_un_self,ev_un_of h.ne (ne_inputs h),ev_un_self,R]
  by_cases f : z = y
  · subst f
    rw [ev_un_self,ev_un_of h.ne.symm (ne_inputs h.symm),ev_un_self,S]
  by_cases m : z ∈ Inputs r x
  · refine iff_of_false (ev_un_input m) ?_
    obtain ⟨d,-,rfl⟩ := mem_inputs.mp m
    rw [ev_un_of (cons_ne' h) (cons_out h)]
    exact ev_un_input m
  by_cases k : z ∈ Inputs s y
  · rw [ev_un_of e m]
    exact iff_of_false (ev_un_input k) (ev_un_input k)
  rw [ev_un_of e m,ev_un_of f k,ev_un_of f k,ev_un_of e m]

lemma ev_dead (w : t.WF) (e : t.concl z = none) : ev v t z ↔ False :=
  iff_false_intro (ev_none w e)

/-- A unary rule in one premise of Mix. -/
theorem ev_mixL (g : FGood (.mix (.un s y p) q)) :
    ev v (.mix (.un s y p) q) = ev v (.un s y (.mix p q)) := by
  have w := g.1
  have dy : q.concl y = none := (w.2.2 y).resolve_left (by simpa [FPT.concl] using w.1.2.1)
  have di (z) (m : z ∈ Inputs s y) : q.concl z = none := by
    by_contra k
    obtain ⟨d,hd,rfl⟩ := mem_inputs.mp m
    exact cons_ne_self d y (g.2 _ _ (mix_ne_none_left (by simpa [FPT.concl] using w.1.2.1))
      (mix_ne_none_right k) (List.suffix_cons d y)).symm
  have R : v.rv y (ev v (.mix p q)) s ↔ v.rv y (ev v p) s :=
    rv_congr fun d hd => by simp [ev,ev_dead w.2.1 (di _ (mem_inputs.mpr ⟨d,hd,rfl⟩))]
  funext z
  apply propext
  change (ev v (.un s y p) z ∨ ev v q z) ↔ _
  by_cases e : z = y
  · subst e; rw [ev_un_self,ev_un_self,R,ev_dead w.2.1 dy,or_false]
  by_cases m : z ∈ Inputs s y
  · rw [ev_dead w.2.1 (di z m),or_false]
    exact iff_of_false (ev_un_input m) (ev_un_input m)
  · rw [ev_un_of e m,ev_un_of e m]; rfl

theorem ev_mixComm : ev v (.mix p q) = ev v (.mix q p) := by
  funext z; exact propext or_comm

theorem ev_mixR (g : FGood (.mix p (.un s y q))) :
    ev v (.mix p (.un s y q)) = ev v (.un s y (.mix p q)) := by
  have g' : FGood (.mix (.un s y q) p) := (Rotation.mixComm g).good
  rw [ev_mixComm,ev_mixL g']
  exact ev_plug (.un s y .hole) ev_mixComm

/-- A unary rule in one premise of a conjunction. -/
theorem ev_andL (h : Indep x y) (g : FGood (.and x (.un s y p) q)) :
    ev v (.and x (.un s y p) q) = ev v (.un s y (.and x p q)) := by
  have w := g.1
  have ly : (FPT.un s y p).concl y ≠ none := by simpa [FPT.concl] using w.1.2.1
  have dy : q.concl y = none := (w.2.2.2.2.2.2 y).resolve_left ly
  have root {z} (n : z ≠ 1::x) (m : q.concl z ≠ none) :
      (FPT.and x (.un s y p) q).concl z ≠ none := by
    have n' : z ≠ x := by rintro rfl; exact m w.2.2.2.2.2.1
    have n₀ : z ≠ 0::x := by
      rintro rfl; exact (w.2.2.2.2.2.2 (0::x)).elim w.2.2.1 m
    rw [and_concl_of_ne n' n₀ n]
    cases (FPT.un s y p).concl z <;> simp [m]
  have ny := ny_of h
  have ry : (FPT.and x (.un s y p) q).concl y ≠ none := by
    rw [and_concl_of_ne ny.1 ny.2.1 ny.2.2]
    obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp ly
    simp [hB]
  have di (z) (m : z ∈ Inputs s y) : q.concl z = none := by
    by_contra k
    obtain ⟨d,hd,rfl⟩ := mem_inputs.mp m
    have n : d::y ≠ 1::x := fun e => h.ne (List.cons.inj e).2.symm
    exact cons_ne_self d y (g.2 _ _ ry (root n k) (List.suffix_cons d y)).symm
  have R : v.rv y (ev v (.and x p q)) s ↔ v.rv y (ev v p) s :=
    rv_congr fun d hd => by
      have n (e : ℕ) : d::y ≠ e::x := fun f => h.ne (List.cons.inj f).2.symm
      have n' : d::y ≠ x := fun e => h.2 (e ▸ List.suffix_cons _ _)
      rw [ev_and_of n' (n 0) (n 1),ev_dead w.2.1 (di _ (mem_inputs.mpr ⟨d,hd,rfl⟩)),or_false]
  have O : ev v (.un s y p) (0::x) ↔ ev v p (0::x) := ev_un_of (cons_ne' h) (cons_out h)
  funext z
  apply propext
  by_cases e : z = x
  · subst e
    rw [ev_and_self,ev_un_of h.ne (ne_inputs h),ev_and_self]
    exact op_congr O .rfl
  by_cases f : z = y
  · subst f
    rw [ev_and_of ny.1 ny.2.1 ny.2.2,ev_un_self,ev_un_self,R,ev_dead w.2.1 dy,or_false]
  by_cases m : z ∈ Inputs s y
  · have n (e : ℕ) : z ≠ e::x := by
      obtain ⟨d,-,rfl⟩ := mem_inputs.mp m
      exact fun f => h.ne (List.cons.inj f).2.symm
    rw [ev_and_of e (n 0) (n 1),ev_dead w.2.1 (di z m),or_false]
    exact iff_of_false (ev_un_input m) (ev_un_input m)
  rw [ev_un_of f m]
  by_cases n₀ : z = 0::x
  · subst n₀; simp [ev]
  by_cases n₁ : z = 1::x
  · subst n₁; simp [ev]
  rw [ev_and_of e n₀ n₁,ev_and_of e n₀ n₁,ev_un_of f m]

theorem ev_andR (h : Indep x y) (g : FGood (.and x p (.un s y q))) :
    ev v (.and x p (.un s y q)) = ev v (.un s y (.and x p q)) := by
  have w := g.1
  have ly : (FPT.un s y q).concl y ≠ none := by simpa [FPT.concl] using w.2.1.2.1
  have dy : p.concl y = none := (w.2.2.2.2.2.2 y).resolve_right ly
  have root {z} (n : z ≠ 0::x) (m : p.concl z ≠ none) :
      (FPT.and x p (.un s y q)).concl z ≠ none := by
    have n' : z ≠ x := by rintro rfl; exact m w.2.2.2.2.1
    have n₀ : z ≠ 1::x := by
      rintro rfl; exact (w.2.2.2.2.2.2 (1::x)).elim m w.2.2.2.1
    rw [and_concl_of_ne n' n n₀]
    obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp m
    simp [hB]
  have ny := ny_of h
  have ry : (FPT.and x p (.un s y q)).concl y ≠ none := by
    rw [and_concl_of_ne ny.1 ny.2.1 ny.2.2,dy]
    simpa using ly
  have di (z) (m : z ∈ Inputs s y) : p.concl z = none := by
    by_contra k
    obtain ⟨d,hd,rfl⟩ := mem_inputs.mp m
    have n : d::y ≠ 0::x := fun e => h.ne (List.cons.inj e).2.symm
    exact cons_ne_self d y (g.2 _ _ ry (root n k) (List.suffix_cons d y)).symm
  have R : v.rv y (ev v (.and x p q)) s ↔ v.rv y (ev v q) s :=
    rv_congr fun d hd => by
      have n (e : ℕ) : d::y ≠ e::x := fun f => h.ne (List.cons.inj f).2.symm
      have n' : d::y ≠ x := fun e => h.2 (e ▸ List.suffix_cons _ _)
      rw [ev_and_of n' (n 0) (n 1),ev_dead w.1 (di _ (mem_inputs.mpr ⟨d,hd,rfl⟩)),false_or]
  have O : ev v (.un s y q) (1::x) ↔ ev v q (1::x) := ev_un_of (cons_ne' h) (cons_out h)
  funext z
  apply propext
  by_cases e : z = x
  · subst e
    rw [ev_and_self,ev_un_of h.ne (ne_inputs h),ev_and_self]
    exact op_congr .rfl O
  by_cases f : z = y
  · subst f
    rw [ev_and_of ny.1 ny.2.1 ny.2.2,ev_un_self,ev_un_self,R,ev_dead w.1 dy,false_or]
  by_cases m : z ∈ Inputs s y
  · have n (e : ℕ) : z ≠ e::x := by
      obtain ⟨d,-,rfl⟩ := mem_inputs.mp m
      exact fun f => h.ne (List.cons.inj f).2.symm
    rw [ev_and_of e (n 0) (n 1),ev_dead w.1 (di z m),false_or]
    exact iff_of_false (ev_un_input m) (ev_un_input m)
  rw [ev_un_of f m]
  by_cases n₀ : z = 0::x
  · subst n₀; simp [ev]
  by_cases n₁ : z = 1::x
  · subst n₁; simp [ev]
  rw [ev_and_of e n₀ n₁,ev_and_of e n₀ n₁,ev_un_of f m]

section Two

variable {P Q R : FPT}

/-! ### Two conjunctions, and a conjunction and Mix -/

theorem ev_aa00 (h : Indep x y) (hh : P.concl (0 :: x) ≠ none) (g : FGood (.and x (.and y P Q) R)) :
    ev v (.and x (.and y P Q) R) = ev v (.and y (.and x P R) Q) := by
  obtain ⟨I,wR,-,-,hPx,hQx,k₂,k₃,hRy,hR0y,hR1y,-,-⟩ := aa_left h g
  have o := ev_dead (v := v) I.wQ ((I.dPQ _).resolve_left hh)
  have a := ny_of h; have a₀ := ndy_of h 0; have a₁ := ndy_of h 1
  have b := nx_of h; have b₀ := ndx_of h 0; have b₁ := ndx_of h 1
  have r₀ := ev_dead (v := v) wR hR0y
  have r := ev_dead (v := v) wR hRy
  have r₁ := ev_dead (v := v) wR hR1y
  have k := ev_dead (v := v) I.wQ hQx
  have k₁ := ev_dead (v := v) I.wQ k₃
  funext z; apply propext
  by_cases e : z = x
  · subst e
    simp [ev,b,b₀,b₁,k,o,k₁]
  by_cases f : z = y
  · subst f
    simp [ev,a,a₀,a₁,r,r₀,r₁]
  by_cases c₀ : z = 0::x
  · subst c₀; simp [ev,b₀,o,k₁]
  by_cases c₁ : z = 1::x
  · subst c₁; simp [ev,b₁,o,k₁]
  by_cases d₀ : z = 0::y
  · subst d₀; simp [ev,a₀,r₀]
  by_cases d₁ : z = 1::y
  · subst d₁; simp [ev,a₁,r₁]
  simp only [ev,e,f,c₀,c₁,d₀,d₁,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  tauto

theorem ev_aa01 (h : Indep x y) (hh : Q.concl (0 :: x) ≠ none) (g : FGood (.and x (.and y P Q) R)) :
    ev v (.and x (.and y P Q) R) = ev v (.and y P (.and x Q R)) := by
  obtain ⟨I,wR,-,-,hPx,hQx,k₂,k₃,hRy,hR0y,hR1y,-,-⟩ := aa_left h g
  have o := ev_dead (v := v) I.wP ((I.dPQ _).resolve_right hh)
  have a := ny_of h; have a₀ := ndy_of h 0; have a₁ := ndy_of h 1
  have b := nx_of h; have b₀ := ndx_of h 0; have b₁ := ndx_of h 1
  have r₀ := ev_dead (v := v) wR hR0y
  have r := ev_dead (v := v) wR hRy
  have r₁ := ev_dead (v := v) wR hR1y
  have k := ev_dead (v := v) I.wP hPx
  have k₁ := ev_dead (v := v) I.wP k₂
  funext z; apply propext
  by_cases e : z = x
  · subst e
    simp [ev,b,b₀,b₁,k,o,k₁]
  by_cases f : z = y
  · subst f
    simp [ev,a,a₀,a₁,r,r₀,r₁]
  by_cases c₀ : z = 0::x
  · subst c₀; simp [ev,b₀,o,k₁]
  by_cases c₁ : z = 1::x
  · subst c₁; simp [ev,b₁,o,k₁]
  by_cases d₀ : z = 0::y
  · subst d₀; simp [ev,a₀,r₀]
  by_cases d₁ : z = 1::y
  · subst d₁; simp [ev,a₁,r₁]
  simp only [ev,e,f,c₀,c₁,d₀,d₁,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  tauto

theorem ev_aa10 (h : Indep x y) (hh : P.concl (1 :: x) ≠ none) (g : FGood (.and x R (.and y P Q))) :
    ev v (.and x R (.and y P Q)) = ev v (.and y (.and x R P) Q) := by
  obtain ⟨I,wR,-,-,hPx,hQx,k₂,k₃,hRy,hR0y,hR1y,-,-⟩ := aa_right h g
  have o := ev_dead (v := v) I.wQ ((I.dPQ _).resolve_left hh)
  have a := ny_of h; have a₀ := ndy_of h 0; have a₁ := ndy_of h 1
  have b := nx_of h; have b₀ := ndx_of h 0; have b₁ := ndx_of h 1
  have r₀ := ev_dead (v := v) wR hR0y
  have r := ev_dead (v := v) wR hRy
  have r₁ := ev_dead (v := v) wR hR1y
  have k := ev_dead (v := v) I.wQ hQx
  have k₁ := ev_dead (v := v) I.wQ k₃
  funext z; apply propext
  by_cases e : z = x
  · subst e
    simp [ev,b,b₀,b₁,k,o,k₁]
  by_cases f : z = y
  · subst f
    simp [ev,a,a₀,a₁,r,r₀,r₁]
  by_cases c₀ : z = 0::x
  · subst c₀; simp [ev,b₀,o,k₁]
  by_cases c₁ : z = 1::x
  · subst c₁; simp [ev,b₁,o,k₁]
  by_cases d₀ : z = 0::y
  · subst d₀; simp [ev,a₀,r₀]
  by_cases d₁ : z = 1::y
  · subst d₁; simp [ev,a₁,r₁]
  simp only [ev,e,f,c₀,c₁,d₀,d₁,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  tauto

theorem ev_aa11 (h : Indep x y) (hh : Q.concl (1 :: x) ≠ none) (g : FGood (.and x R (.and y P Q))) :
    ev v (.and x R (.and y P Q)) = ev v (.and y P (.and x R Q)) := by
  obtain ⟨I,wR,-,-,hPx,hQx,k₂,k₃,hRy,hR0y,hR1y,-,-⟩ := aa_right h g
  have o := ev_dead (v := v) I.wP ((I.dPQ _).resolve_right hh)
  have a := ny_of h; have a₀ := ndy_of h 0; have a₁ := ndy_of h 1
  have b := nx_of h; have b₀ := ndx_of h 0; have b₁ := ndx_of h 1
  have r₀ := ev_dead (v := v) wR hR0y
  have r := ev_dead (v := v) wR hRy
  have r₁ := ev_dead (v := v) wR hR1y
  have k := ev_dead (v := v) I.wP hPx
  have k₁ := ev_dead (v := v) I.wP k₂
  funext z; apply propext
  by_cases e : z = x
  · subst e
    simp [ev,b,b₀,b₁,k,o,k₁]
  by_cases f : z = y
  · subst f
    simp [ev,a,a₀,a₁,r,r₀,r₁]
  by_cases c₀ : z = 0::x
  · subst c₀; simp [ev,b₀,o,k₁]
  by_cases c₁ : z = 1::x
  · subst c₁; simp [ev,b₁,o,k₁]
  by_cases d₀ : z = 0::y
  · subst d₀; simp [ev,a₀,r₀]
  by_cases d₁ : z = 1::y
  · subst d₁; simp [ev,a₁,r₁]
  simp only [ev,e,f,c₀,c₁,d₀,d₁,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  tauto

theorem ev_ma00 (g : FGood (.mix (.and y P Q) R)) : ev v (.mix (.and y P Q) R) = ev v (.and y (.mix P R) Q) := by
  obtain ⟨I,wR,hRy,hR0,hR1,-,-⟩ := ma_left g
  have r := ev_dead (v := v) wR hRy
  have r₀ := ev_dead (v := v) wR hR0
  have r₁ := ev_dead (v := v) wR hR1
  funext z; apply propext
  by_cases e : z = y
  · subst e; simp [ev,r,r₀,r₁]
  by_cases c₀ : z = 0::y
  · subst c₀; simp [ev,r₀]
  by_cases c₁ : z = 1::y
  · subst c₁; simp [ev,r₁]
  simp only [ev,e,c₀,c₁,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  tauto

theorem ev_ma01 (g : FGood (.mix (.and y P Q) R)) : ev v (.mix (.and y P Q) R) = ev v (.and y P (.mix Q R)) := by
  obtain ⟨I,wR,hRy,hR0,hR1,-,-⟩ := ma_left g
  have r := ev_dead (v := v) wR hRy
  have r₀ := ev_dead (v := v) wR hR0
  have r₁ := ev_dead (v := v) wR hR1
  funext z; apply propext
  by_cases e : z = y
  · subst e; simp [ev,r,r₀,r₁]
  by_cases c₀ : z = 0::y
  · subst c₀; simp [ev,r₀]
  by_cases c₁ : z = 1::y
  · subst c₁; simp [ev,r₁]
  simp only [ev,e,c₀,c₁,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  tauto

theorem ev_ma10 (g : FGood (.mix R (.and y P Q))) : ev v (.mix R (.and y P Q)) = ev v (.and y (.mix R P) Q) := by
  obtain ⟨I,wR,hRy,hR0,hR1,-,-⟩ := ma_right g
  have r := ev_dead (v := v) wR hRy
  have r₀ := ev_dead (v := v) wR hR0
  have r₁ := ev_dead (v := v) wR hR1
  funext z; apply propext
  by_cases e : z = y
  · subst e; simp [ev,r,r₀,r₁]
  by_cases c₀ : z = 0::y
  · subst c₀; simp [ev,r₀]
  by_cases c₁ : z = 1::y
  · subst c₁; simp [ev,r₁]
  simp only [ev,e,c₀,c₁,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  tauto

theorem ev_ma11 (g : FGood (.mix R (.and y P Q))) : ev v (.mix R (.and y P Q)) = ev v (.and y P (.mix R Q)) := by
  obtain ⟨I,wR,hRy,hR0,hR1,-,-⟩ := ma_right g
  have r := ev_dead (v := v) wR hRy
  have r₀ := ev_dead (v := v) wR hR0
  have r₁ := ev_dead (v := v) wR hR1
  funext z; apply propext
  by_cases e : z = y
  · subst e; simp [ev,r,r₀,r₁]
  by_cases c₀ : z = 0::y
  · subst c₀; simp [ev,r₀]
  by_cases c₁ : z = 1::y
  · subst c₁; simp [ev,r₁]
  simp only [ev,e,c₀,c₁,false_and,false_or,ne_eq,not_false_eq_true,true_and]
  tauto

end Two

/-! ### Contraction -/

lemma comm_children {t : FPT} (hg : FGood (.un .ctr x t)) :
    ∀ y, t.Principals y → ∀ d, commMap x (d :: y) = d :: commMap x y := by
  intro y hy d
  have hy' := hg.not_principal_above (d := 2) (by simp [URule.digits]) hy
  refine stemMap_cons x commR y d (fun w hw => commR_append _ d ?_)
    (fun h => hy' (h ▸ List.suffix_cons d y))
  intro h0
  rw [List.reverse_eq_nil_iff] at h0
  subst h0
  exact hy' (by simp [hw])

lemma assoc_children {t : FPT} (hg : FGood (.un .ctr x (.un .ctr (2 :: x) t))) :
    ∀ y, t.Principals y → ∀ d, assocMap x (d :: y) = d :: assocMap x y := by
  have hgS := hg.un
  intro y hy d
  have hy' := hgS.not_principal_above (d := 2) (by simp [URule.digits]) hy
  refine stemMap_cons x assocR y d (fun w hw => assocR_append _ d ?_ ?_)
    (fun h => hy' ((h ▸ List.suffix_cons d y).trans (List.suffix_cons 2 x)))
  · intro h0
    rw [List.reverse_eq_nil_iff] at h0
    subst h0
    exact hy' (by simp [hw])
  · intro h0
    have : w = [2] := by simpa using congrArg List.reverse h0
    subst this
    exact hy' (by simp [hw])

lemma ev_cone (g : FGood (.un r x t)) (hv : x <:+ z) (n : z ≠ x) (m : z ∉ Inputs r x) :
    ¬ ev v t z := ev_none g.1.1 (g.cone_none hv n m)

/-- A permutation of the addresses above `x` that maps the two copies to the two copies. -/
lemma ev_ctr_perm {σ : Addr ≃ Addr} (g : FGood (.un .ctr x t)) (g' : FGood (.un .ctr x (t.readdress σ)))
    (k : ∀ y, t.Principals y → ∀ d, σ (d::y) = d :: σ y) (out : ∀ w, ¬ x <:+ w → σ.symm w = w)
    (e : (ev v t (σ.symm (2::x)) ∨ ev v t (σ.symm (3::x))) ↔ (ev v t (2::x) ∨ ev v t (3::x))) :
    ev v (.un .ctr x t) = ev v (.un .ctr x (t.readdress σ)) := by
  funext z; apply propext
  by_cases n : z = x
  · subst n
    rw [ev_un_self,ev_un_self]
    simp only [Vl.rv,ev_equiv g.1.1 k]
    exact e.symm
  by_cases m : z ∈ Inputs .ctr x
  · exact iff_of_false (ev_un_input m) (ev_un_input m)
  rw [ev_un_of n m,ev_un_of n m]
  by_cases c : x <:+ z
  · exact iff_of_false (ev_cone g c n m) (ev_cone g' c n m)
  · rw [ev_equiv g.1.1 k,out z c]

theorem ev_ctrComm (g : FGood (.un .ctr x t)) :
    ev v (.un .ctr x t) = ev v (.un .ctr x (t.readdress (commMap x))) := by
  refine ev_ctr_perm g (Rotation.ctrComm g).good (comm_children g)
    (fun w n => commMap_symm_of_not n) ?_
  rw [commMap_symm_two,commMap_symm_three]; exact or_comm

theorem ev_ctrAssoc (g : FGood (.un .ctr x (.un .ctr (2::x) t))) :
    ev v (.un .ctr x (.un .ctr (2::x) t)) =
      ev v (.un .ctr x (.un .ctr (3::x) (t.readdress (assocMap x)))) := by
  have g' := (Rotation.ctrAssoc g).good
  have k := assoc_children g
  have E (z) := ev_equiv (v := v) (z := z) g.un.un.1 k
  have s2 := assocMap_symm_2 x
  have s23 := assocMap_symm_23 x
  have s33 := assocMap_symm_33 x
  funext z; apply propext
  by_cases n : z = x
  · subst n
    simp only [ev_un_self,Vl.rv]
    rw [ev_un_of (r := .ctr) (x := 2::z) (z := 3::z) (by simp) (by simp [Inputs,URule.digits]),
      ev_un_of (r := .ctr) (x := 3::z) (z := 2::z) (by simp) (by simp [Inputs,URule.digits]),
      E,s2,E,E,s23,s33]
    exact or_assoc
  by_cases m : z ∈ Inputs .ctr x
  · exact iff_of_false (ev_un_input m) (ev_un_input m)
  rw [ev_un_of n m,ev_un_of n m]
  by_cases c : x <:+ z
  · exact iff_of_false (ev_cone g c n m) (ev_cone g' c n m)
  have o (d) : z ≠ d::x ∧ z ∉ Inputs .ctr (d::x) := by
    refine ⟨fun e => c (e ▸ List.suffix_cons _ _),fun i => c ?_⟩
    obtain ⟨e,-,rfl⟩ := mem_inputs.mp i
    exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
  rw [ev_un_of (o 2).1 (o 2).2,ev_un_of (o 3).1 (o 3).2,E,assocMap_symm_of_not c]

/-- **The 24 rotations keep the values.** -/
theorem ev_rotation (m : Rotation p q) : ev v p = ev v q := by
  cases m with
  | uu i g => exact ev_uu i
  | mixL g => exact ev_mixL g
  | mixR g => exact ev_mixR g
  | andL i g => exact ev_andL i g
  | andR i g => exact ev_andR i g
  | aa00 i k g => exact ev_aa00 i k g
  | aa01 i k g => exact ev_aa01 i k g
  | aa10 i k g => exact ev_aa10 i k g
  | aa11 i k g => exact ev_aa11 i k g
  | ma00 g => exact ev_ma00 g
  | ma01 g => exact ev_ma01 g
  | ma10 g => exact ev_ma10 g
  | ma11 g => exact ev_ma11 g
  | mixComm g => exact ev_mixComm
  | mixAssoc g => funext z; exact propext or_assoc
  | ctrComm g => exact ev_ctrComm g
  | ctrAssoc g => exact ev_ctrAssoc g

/-! ## O1 to O5 -/

lemma ev_wk_self : ev v (.wk x A t) x ↔ v.w A := by simp [ev]

lemma ev_wk_of (n : z ≠ x) : ev v (.wk x A t) z ↔ ev v t z := by simp [ev,n]

theorem ev_o2 {d c : ℕ} (b : Copies d c) (g : FGood (.un .ctr x (.wk (d::x) A p))) :
    ev v (.un .ctr x (.wk (d::x) A p)) = ev v (p.readdress (dropCopy x c)) := by
  obtain ⟨s,a⟩ := only_copy b g
  have hp := g.un.wk
  have w := ((law_o2 b).good g).1
  rw [readdress_drop hp s] at w ⊢
  have k := promote_children hp s
  have E (z) := ev_equiv (v := v) (σ := promote p x c) (z := z) hp.1 k
  have m : (promote p x c).symm x = c::x := (Equiv.symm_apply_eq _).mpr (promote_main p x c).symm
  have nc : c::x ≠ d::x := by unfold Copies at b; simp; omega
  have dc : d ∈ URule.ctr.digits ∧ c ∈ URule.ctr.digits := by
    unfold Copies at b; simp only [URule.digits,List.mem_cons,List.not_mem_nil,or_false]; omega
  funext z; apply propext
  by_cases n : z = x
  · subst n
    rw [ev_un_self,E,m]
    have l : v.w A → ev v p (c::z) := ev_lower hp.1 a
    rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change (ev v (.wk (2::z) A p) (2::z) ∨ ev v (.wk (2::z) A p) (3::z)) ↔ _
      rw [ev_wk_self,ev_wk_of nc]; exact or_iff_right_of_imp l
    · change (ev v (.wk (3::z) A p) (2::z) ∨ ev v (.wk (3::z) A p) (3::z)) ↔ _
      rw [ev_wk_self,ev_wk_of nc]; exact or_iff_left_of_imp l
  by_cases h : x <:+ z
  · refine iff_of_false ?_ ?_
    · by_cases i : z ∈ Inputs .ctr x
      · exact ev_un_input i
      · rw [ev_un_of n i]; exact ev_cone g h n i
    · rw [E]
      intro e
      have l := s.only _ (ev_live hp.1 e) (by
        by_contra n
        have := promote_out p c n
        rw [Equiv.apply_symm_apply] at this
        exact n (this ▸ h))
      exact n (((Equiv.symm_apply_eq _).mp l).trans (promote_main p x c))
  · have i : z ∉ Inputs .ctr x := fun i => by
      obtain ⟨e,-,rfl⟩ := mem_inputs.mp i; exact h (List.suffix_cons _ _)
    have j : z ≠ d::x := by rintro rfl; exact h (List.suffix_cons _ _)
    rw [ev_un_of n i,ev_wk_of j,E,(Equiv.symm_apply_eq _).mpr (promote_out p c h).symm]

/-- An atomic or compound identity whose other conjunct is weakened may be deleted without
changing the values. `P` is the weakened conjunct, `Q` the conjunct in the axiom. -/
def Vl.Quiet (v : Vl) (P Q R : Formula) : Prop :=
  (v.op (v.w P) (v.s Q) → v.op (v.w P) (v.w Q)) ∧
    (v.op (v.s Q) (v.w P) → v.op (v.w Q) (v.w P)) ∧ (v.s R → v.w R)

lemma ev_deadR (hq : (FPT.and x (.wk (0::x) A p) q).WF) {C D : Formula}
    (e₁ : v.w D → ev v q (1::x)) (l : ev v q y ↔ v.w C) (n : y ≠ 1::x)
    (o : ∀ z, z ≠ 1::x → z ≠ y → ¬ ev v q z) (ly : q.concl y ≠ none)
    (k : v.op (v.w A) (ev v q (1::x)) → v.op (v.w A) (v.w D)) :
    ev v (.and x (.wk (0::x) A p) q) = ev v (.wk x (.conj A D) (.wk y C p)) := by
  have yx : y ≠ x := by rintro rfl; exact ly hq.2.2.2.2.2.1
  have yp : p.concl y = none := by
    have := (hq.2.2.2.2.2.2 y).resolve_right ly
    simp only [FPT.concl,addRoot] at this; split_ifs at this; exact this
  have y0 : y ≠ 0::x := by
    rintro rfl
    exact (hq.2.2.2.2.2.2 (0::x)).elim hq.2.2.1 ly
  have px : p.concl x = none := by simpa [FPT.concl,addRoot] using hq.2.2.2.2.1
  have p1 : p.concl (1::x) = none := by
    have := (hq.2.2.2.2.2.2 (1::x)).resolve_right hq.2.2.2.1
    simpa [FPT.concl,addRoot] using this
  have wp := hq.1.1
  funext z; apply propext
  by_cases e : z = x
  · subst e
    rw [ev_and_self,ev_wk_self,ev_wk_self]
    exact ⟨k,op_mono id e₁⟩
  by_cases e₀ : z = 0::x
  · subst e₀
    rw [ev_wk_of (by simp),ev_wk_of y0.symm,ev_dead wp hq.1.2]; simp [ev]
  by_cases e' : z = 1::x
  · subst e'
    rw [ev_wk_of (by simp),ev_wk_of n.symm,ev_dead wp p1]; simp [ev]
  rw [ev_and_of e e₀ e',ev_wk_of e₀,ev_wk_of e]
  by_cases f : z = y
  · subst f
    rw [ev_wk_self,ev_dead wp yp,false_or]; exact l
  · rw [ev_wk_of f,iff_false_intro (o z e' f),or_false]

lemma ev_deadL (hq : (FPT.and x q (.wk (1::x) B p)).WF) {C D : Formula}
    (e₁ : v.w D → ev v q (0::x)) (l : ev v q y ↔ v.w C) (n : y ≠ 0::x)
    (o : ∀ z, z ≠ 0::x → z ≠ y → ¬ ev v q z) (ly : q.concl y ≠ none)
    (k : v.op (ev v q (0::x)) (v.w B) → v.op (v.w D) (v.w B)) :
    ev v (.and x q (.wk (1::x) B p)) = ev v (.wk x (.conj D B) (.wk y C p)) := by
  have yx : y ≠ x := by rintro rfl; exact ly hq.2.2.2.2.1
  have yp : p.concl y = none := by
    have := (hq.2.2.2.2.2.2 y).resolve_left ly
    simp only [FPT.concl,addRoot] at this; split_ifs at this; exact this
  have y0 : y ≠ 1::x := by
    rintro rfl
    exact (hq.2.2.2.2.2.2 (1::x)).elim ly hq.2.2.2.1
  have px : p.concl x = none := by simpa [FPT.concl,addRoot] using hq.2.2.2.2.2.1
  have p1 : p.concl (0::x) = none := by
    have := (hq.2.2.2.2.2.2 (0::x)).resolve_left hq.2.2.1
    simpa [FPT.concl,addRoot] using this
  have wp := hq.2.1.1
  funext z; apply propext
  by_cases e : z = x
  · subst e
    rw [ev_and_self,ev_wk_self,ev_wk_self]
    exact ⟨k,op_mono e₁ id⟩
  by_cases e₀ : z = 1::x
  · subst e₀
    rw [ev_wk_of (by simp),ev_wk_of y0.symm,ev_dead wp hq.2.1.2]; simp [ev]
  by_cases e' : z = 0::x
  · subst e'
    rw [ev_wk_of (by simp),ev_wk_of n.symm,ev_dead wp p1]; simp [ev]
  rw [ev_and_of e e' e₀,ev_wk_of e₀,ev_wk_of e]
  by_cases f : z = y
  · subst f
    rw [ev_wk_self,ev_dead wp yp,or_false]; exact l
  · rw [ev_wk_of f,iff_false_intro (o z e' f),false_or]

/-- The two ends of an identity. -/
lemma ev_ends {a c : Addr} {A B : Formula} {q : FPT} (n : a ≠ c)
    (e : ∀ z, ev v q z ↔ (z = a ∧ v.s A) ∨ (z = c ∧ v.s B)) :
    (ev v q a ↔ v.s A) ∧ (ev v q c ↔ v.s B) ∧ ∀ z, z ≠ a → z ≠ c → ¬ ev v q z := by
  refine ⟨by simp [e,n],by simp [e,n.symm],fun z h k => by simp [e,h,k]⟩

lemma idt_ev (p q : Addr) (A : Formula) (z : Addr) :
    ev v (idt p q A) z ↔ (z = p ∧ v.s A) ∨ (z = q ∧ v.s A.dual) := by
  cases A with
  | lit n b => cases b <;> simp [idt,ev,Vl.s,Vl.val,Formula.dual,or_comm]
  | conj | disj => rfl

lemma axAt_ev (n : ℕ) (b : Bool) (z : Addr) :
    ev v (axAt x y n b) z ↔ (z = x ∧ v.s (.lit n b)) ∨ (z = y ∧ v.s (.lit n (!b))) := by
  cases b <;> simp [axAt,ev,Vl.s,Vl.val,or_comm]

lemma idAt_ev (C : Formula) (b : Bool) (z : Addr) :
    ev v (idAt x y C b) z ↔ (z = x ∧ v.s (cond b C.dual C)) ∨ (z = y ∧ v.s (cond b C C.dual)) := by
  cases b <;> simp [idAt,ev,or_comm]

theorem ev_o4 (g : FGood (.and x (.wk (0::x) A p) (.wk (1::x) B q))) :
    ev v (.and x (.wk (0::x) A p) (.wk (1::x) B q)) = ev v (.wk x (.conj A B) (.mix p q)) := by
  have w := g.1
  have d₀ : q.concl (0::x) = none := by
    have := (w.2.2.2.2.2.2 (0::x)).resolve_left w.2.2.1; simpa [FPT.concl,addRoot] using this
  have d₁ : p.concl (1::x) = none := by
    have := (w.2.2.2.2.2.2 (1::x)).resolve_right w.2.2.2.1; simpa [FPT.concl,addRoot] using this
  funext z; apply propext
  by_cases e : z = x
  · subst e; rw [ev_and_self,ev_wk_self,ev_wk_self,ev_wk_self]; rfl
  rw [ev_wk_of e]
  change _ ↔ (ev v p z ∨ ev v q z)
  by_cases i : z = 0::x
  · subst i; rw [ev_dead w.1.1 w.1.2,ev_dead w.2.1.1 d₀]; simp [ev]
  by_cases j : z = 1::x
  · subst j; rw [ev_dead w.1.1 d₁,ev_dead w.2.1.1 w.2.1.2]; simp [ev]
  rw [ev_and_of e i j,ev_wk_of i,ev_wk_of j]

/-- **O1 to O5 keep the values.** O5 under the condition `Quiet`. -/
theorem ev_garbage (m : Garbage p q) (g : FGood p)
    (k₁ : ∀ {x P Q y R}, p.concl x = some (.conj P Q) → p.concl y = some R → R.dual = Q →
      v.Quiet P Q R)
    (k₂ : ∀ {x P Q y R}, p.concl x = some (.conj Q P) → p.concl y = some R → R.dual = Q →
      v.Quiet P Q R) : ev v p = ev v q := by
  have L := (m.law g).2.1
  cases m with
  | o2 b => exact ev_o2 b g
  | @ww x y A B p =>
    have n : x ≠ y := by
      rintro rfl; have := g.1.2; simp [FPT.concl,addRoot] at this
    funext z; apply propext
    by_cases e : z = x
    · subst e; rw [ev_wk_of n,ev_wk_self,ev_wk_self]
    by_cases f : z = y
    · subst f; rw [ev_wk_of e,ev_wk_self,ev_wk_self]
    rw [ev_wk_of f,ev_wk_of e,ev_wk_of e,ev_wk_of f]
  | @wun x y A r p b =>
    have n : y ≠ x := by
      rintro rfl; have := g.1.2.2; simp [FPT.concl,addRoot] at this
    have R : v.rv x (ev v (.wk y A p)) r ↔ v.rv x (ev v p) r := rv_congr fun d hd =>
      ev_wk_of fun e => b (e ▸ mem_inputs.mpr ⟨d,hd,rfl⟩)
    funext z; apply propext
    by_cases e : z = x
    · subst e; rw [ev_un_self,ev_wk_of n.symm,ev_un_self,R]
    by_cases f : z = y
    · subst f; rw [ev_un_of e b,ev_wk_self,ev_wk_self]
    rw [ev_wk_of f]
    by_cases i : z ∈ Inputs r x
    · exact iff_of_false (ev_un_input i) (ev_un_input i)
    · rw [ev_un_of e i,ev_un_of e i,ev_wk_of f]
  | @wmixL x A p q =>
    have d : q.concl x = none := (g.1.2.2 x).resolve_left (by simp [FPT.concl,addRoot])
    funext z; apply propext
    change ev v (.wk x A p) z ∨ ev v q z ↔ _
    by_cases e : z = x
    · subst e; rw [ev_wk_self,ev_wk_self,ev_dead g.1.2.1 d,or_false]
    · rw [ev_wk_of e,ev_wk_of e]; rfl
  | @wmixR x A p q =>
    have d : p.concl x = none := (g.1.2.2 x).resolve_right (by simp [FPT.concl,addRoot])
    funext z; apply propext
    change ev v p z ∨ ev v (.wk x A q) z ↔ _
    by_cases e : z = x
    · subst e; rw [ev_wk_self,ev_wk_self,ev_dead g.1.1 d,false_or]
    · rw [ev_wk_of e,ev_wk_of e]; rfl
  | @wandL x y A p q b =>
    have d : q.concl y = none := (g.1.2.2.2.2.2.2 y).resolve_left (by simp [FPT.concl,addRoot])
    have n : y ≠ x := by
      rintro rfl; have := g.1.2.2.2.2.1; simp [FPT.concl,addRoot] at this
    have n₁ : y ≠ 1::x := by rintro rfl; exact g.1.2.2.2.1 d
    funext z; apply propext
    by_cases e : z = x
    · subst e; rw [ev_and_self,ev_wk_of n.symm,ev_and_self,ev_wk_of b.symm]
    by_cases f : z = y
    · subst f; rw [ev_and_of e b n₁,ev_wk_self,ev_wk_self,ev_dead g.1.2.1 d,or_false]
    rw [ev_wk_of f]
    by_cases i : z = 0::x
    · subst i; simp [ev]
    by_cases j : z = 1::x
    · subst j; simp [ev]
    rw [ev_and_of e i j,ev_and_of e i j,ev_wk_of f]
  | @wandR x y A p q b =>
    have d : p.concl y = none := (g.1.2.2.2.2.2.2 y).resolve_right (by simp [FPT.concl,addRoot])
    have n : y ≠ x := by
      rintro rfl; have := g.1.2.2.2.2.2.1; simp [FPT.concl,addRoot] at this
    have n₁ : y ≠ 0::x := by rintro rfl; exact g.1.2.2.1 d
    funext z; apply propext
    by_cases e : z = x
    · subst e; rw [ev_and_self,ev_wk_of n.symm,ev_and_self,ev_wk_of b.symm]
    by_cases f : z = y
    · subst f; rw [ev_and_of e n₁ b,ev_wk_self,ev_wk_self,ev_dead g.1.1 d,false_or]
    rw [ev_wk_of f]
    by_cases i : z = 0::x
    · subst i; simp [ev]
    by_cases j : z = 1::x
    · subst j; simp [ev]
    rw [ev_and_of e i j,ev_and_of e i j,ev_wk_of f]
  | @o3a x A p =>
    have d : p.concl (0::x) = none := g.1.1.2
    funext z; apply propext
    by_cases e : z = x
    · subst e
      rw [ev_un_self,ev_un_self]
      change (ev v (.wk (0::z) A p) (0::z) ∨ ev v (.wk (0::z) A p) (1::z)) ↔ (v.w A ∨ ev v p (1::z))
      rw [ev_wk_self,ev_wk_of (by simp)]
    by_cases i : z = 0::x
    · subst i
      rw [ev_un_of (r := .or₁ A) e (by simp [Inputs,URule.digits]),ev_dead g.1.1.1 d]
      exact iff_false_intro (ev_un_input (by simp [Inputs,URule.digits]))
    by_cases j : z = 1::x
    · subst j
      exact iff_of_false (ev_un_input (by simp [Inputs,URule.digits]))
        (ev_un_input (by simp [Inputs,URule.digits]))
    rw [ev_un_of e (by simp [Inputs,URule.digits,i,j]),ev_un_of e (by simp [Inputs,URule.digits,j]),
      ev_wk_of i]
  | @o3b x B p =>
    have d : p.concl (1::x) = none := g.1.1.2
    funext z; apply propext
    by_cases e : z = x
    · subst e
      rw [ev_un_self,ev_un_self]
      change (ev v (.wk (1::z) B p) (0::z) ∨ ev v (.wk (1::z) B p) (1::z)) ↔ (ev v p (0::z) ∨ v.w B)
      rw [ev_wk_self,ev_wk_of (by simp)]
    by_cases i : z = 1::x
    · subst i
      rw [ev_un_of (r := .or₀ B) e (by simp [Inputs,URule.digits]),ev_dead g.1.1.1 d]
      exact iff_false_intro (ev_un_input (by simp [Inputs,URule.digits]))
    by_cases j : z = 0::x
    · subst j
      exact iff_of_false (ev_un_input (by simp [Inputs,URule.digits]))
        (ev_un_input (by simp [Inputs,URule.digits]))
    rw [ev_un_of e (by simp [Inputs,URule.digits,i,j]),ev_un_of e (by simp [Inputs,URule.digits,j]),
      ev_wk_of i]
  | @o3c x A B p =>
    have d : p.concl (0::x) = none := g.1.1.2
    funext z; apply propext
    by_cases e : z = x
    · subst e
      rw [ev_un_self,ev_wk_self]
      change (ev v (.wk (0::z) A p) (0::z) ∨ v.w B) ↔ _
      rw [ev_wk_self]; rfl
    by_cases i : z = 0::x
    · subst i
      rw [ev_wk_of e,ev_dead g.1.1.1 d]
      exact iff_false_intro (ev_un_input (by simp [Inputs,URule.digits]))
    rw [ev_un_of e (by simp [Inputs,URule.digits,i]),ev_wk_of i,ev_wk_of e]
  | @o3d x A B p =>
    have d : p.concl (1::x) = none := g.1.1.2
    funext z; apply propext
    by_cases e : z = x
    · subst e
      rw [ev_un_self,ev_wk_self]
      change (v.w A ∨ ev v (.wk (1::z) B p) (1::z)) ↔ _
      rw [ev_wk_self]; rfl
    by_cases i : z = 1::x
    · subst i
      rw [ev_wk_of e,ev_dead g.1.1.1 d]
      exact iff_false_intro (ev_un_input (by simp [Inputs,URule.digits]))
    rw [ev_un_of e (by simp [Inputs,URule.digits,i]),ev_wk_of i,ev_wk_of e]
  | o4 => exact ev_o4 g
  | @o5R x y A p b n =>
    have ne : 1::x ≠ y := by cases b <;> [exact g.1.2.1; exact Ne.symm g.1.2.1]
    obtain ⟨e₁,e₂,o⟩ := ev_ends (v := v) (q := axAt (1::x) y n b) ne (axAt_ev n b)
    have ly : (axAt (1::x) y n b).concl y ≠ none := by
      cases b <;> simp [axAt,FPT.concl,axOp,ne.symm]
    have yx : y ≠ x := by rintro rfl; exact ly g.1.2.2.2.2.2.1
    have K := k₁ (x := x) (P := A) (Q := lit n b) (y := y) (R := lit n (!b)) (by rw [← L]; simp [FPT.concl,addRoot])
      (by rw [← L]; simp [FPT.concl,addRoot,yx]) (by simp [Formula.dual])
    exact ev_deadR g.1 (fun h => e₁.mpr (w_le h)) (e₂.trans ⟨K.2.2,w_le⟩) ne.symm o ly
      (fun h => K.1 (op_mono id e₁.mp h))
  | @o5L x y B q b n =>
    have ne : 0::x ≠ y := by cases b <;> [exact g.1.1; exact Ne.symm g.1.1]
    obtain ⟨e₁,e₂,o⟩ := ev_ends (v := v) (q := axAt (0::x) y n b) ne (axAt_ev n b)
    have ly : (axAt (0::x) y n b).concl y ≠ none := by
      cases b <;> simp [axAt,FPT.concl,axOp,ne.symm]
    have yx : y ≠ x := by rintro rfl; exact ly g.1.2.2.2.2.1
    have K := k₂ (x := x) (P := B) (Q := lit n b) (y := y) (R := lit n (!b)) (by rw [← L]; simp [FPT.concl,addRoot])
      (by rw [← L]; simp [FPT.concl,addRoot,yx]) (by simp [Formula.dual])
    exact ev_deadL g.1 (fun h => e₁.mpr (w_le h)) (e₂.trans ⟨K.2.2,w_le⟩) ne.symm o ly
      (fun h => K.2.1 (op_mono e₁.mp id h))
  | @o5Rid x y A C p b =>
    have ne : 1::x ≠ y := by cases b <;> [exact g.1.2.1.2; exact Ne.symm g.1.2.1.2]
    obtain ⟨e₁,e₂,o⟩ := ev_ends (v := v) (q := idAt (1::x) y C b) ne (idAt_ev C b)
    have ly : (idAt (1::x) y C b).concl y ≠ none := by
      cases b <;> simp [idAt,FPT.concl,axOp,ne.symm]
    have yx : y ≠ x := by rintro rfl; exact ly g.1.2.2.2.2.2.1
    have K := k₁ (x := x) (P := A) (Q := cond b C.dual C) (y := y) (R := cond b C C.dual)
      (by rw [← L]; simp [FPT.concl,addRoot])
      (by rw [← L]; simp [FPT.concl,addRoot,yx]) (by cases b <;> simp)
    exact ev_deadR g.1 (fun h => e₁.mpr (w_le h)) (e₂.trans ⟨K.2.2,w_le⟩) ne.symm o ly
      (fun h => K.1 (op_mono id e₁.mp h))
  | @o5Lid x y B C q b =>
    have ne : 0::x ≠ y := by cases b <;> [exact g.1.1.2; exact Ne.symm g.1.1.2]
    obtain ⟨e₁,e₂,o⟩ := ev_ends (v := v) (q := idAt (0::x) y C b) ne (idAt_ev C b)
    have ly : (idAt (0::x) y C b).concl y ≠ none := by
      cases b <;> simp [idAt,FPT.concl,axOp,ne.symm]
    have yx : y ≠ x := by rintro rfl; exact ly g.1.2.2.2.2.1
    have K := k₂ (x := x) (P := B) (Q := cond b C.dual C) (y := y) (R := cond b C C.dual)
      (by rw [← L]; simp [FPT.concl,addRoot])
      (by rw [← L]; simp [FPT.concl,addRoot,yx]) (by cases b <;> simp)
    exact ev_deadL g.1 (fun h => e₁.mpr (w_le h)) (e₂.trans ⟨K.2.2,w_le⟩) ne.symm o ly
      (fun h => K.2.1 (op_mono e₁.mp id h))

/-! ## Expansions and D -/

lemma ev_expand {p q : Addr} {A B : Formula} (I : Indep p q) :
    ∀ z, ev v (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) z ↔
      (z = p ∧ v.op (v.s A) (v.s B)) ∨ (z = q ∧ (v.s A.dual ∨ v.s B.dual)) := by
  have a := ny_of I; have a₀ := ndy_of I 0; have a₁ := ndy_of I 1
  have b := nx_of I
  have c₀ (d) := (I.cons_ne_cons d 0); have c₁ (d) := (I.cons_ne_cons d 1)
  intro z
  by_cases e : z = q
  · subst e
    rw [ev_un_self]
    change (ev v (.and p _ _) (0::z) ∨ ev v (.and p _ _) (1::z)) ↔ _
    rw [ev_and_of a₀.1 a₀.2.1 a₀.2.2,ev_and_of a₁.1 a₁.2.1 a₁.2.2]
    simp [idt_ev,a₀,a₁,I.ne.symm]
  by_cases f : z = p
  · subst f
    rw [ev_un_of I.ne (by simp [Inputs,URule.digits,b]),ev_and_self]
    simp only [idt_ev]
    simp [e,c₀,c₁]
  by_cases i : z ∈ Inputs .or₂ q
  · exact iff_of_false (ev_un_input i) (by simp [e,f])
  rw [ev_un_of e i]
  simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    not_or] at i
  by_cases j₀ : z = 0::p
  · subst j₀; simp [ev,e]
  by_cases j₁ : z = 1::p
  · subst j₁; simp [ev,e]
  rw [ev_and_of f j₀ j₁]
  simp [idt_ev,e,f,i,j₀,j₁]

theorem ev_eConj {p q : Addr} (g : FGood (.ident p q (.conj A B))) :
    ev v (.ident p q (.conj A B)) =
      ev v (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) := by
  funext z; exact propext (ev_expand g.ident_indep z).symm

theorem ev_eDisj {p q : Addr} (g : FGood (.ident p q (.disj A B))) :
    ev v (.ident p q (.disj A B)) =
      ev v (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))) := by
  have I := g.ident_indep.symm
  have a := ny_of I; have a₀ := ndy_of I 0; have a₁ := ndy_of I 1
  have b := nx_of I
  have c₀ (d) := (I.cons_ne_cons d 0); have c₁ (d) := (I.cons_ne_cons d 1)
  funext z; apply propext
  by_cases e : z = p
  · subst e
    rw [ev_un_self]
    change _ ↔ (ev v (.and q _ _) (0::z) ∨ ev v (.and q _ _) (1::z))
    rw [ev_and_of a₀.1 a₀.2.1 a₀.2.2,ev_and_of a₁.1 a₁.2.1 a₁.2.2]
    simp only [idt_ev]
    simp [ev,a₀,a₁,I.ne.symm,Vl.s,Vl.val]
  by_cases f : z = q
  · subst f
    rw [ev_un_of I.ne (by simp [Inputs,URule.digits,b]),ev_and_self]
    simp only [idt_ev]
    simp [ev,e,c₀,c₁,Vl.s,Vl.val,Formula.dual]
  by_cases i : z ∈ Inputs .or₂ p
  · exact iff_of_false (by simp [ev,e,f]) (ev_un_input i)
  rw [ev_un_of e i]
  simp only [Inputs,URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    not_or] at i
  by_cases j₀ : z = 0::q
  · subst j₀; simp [ev,e]
  by_cases j₁ : z = 1::q
  · subst j₁; simp [ev,e]
  rw [ev_and_of f j₀ j₁]
  simp only [idt_ev]
  simp [ev,e,f,i,j₀,j₁]

theorem ev_d (g : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))) :
    ev v (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ))) =
      ev v (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x))))) := by
  obtain ⟨A,B,D⟩ := g.dRedex
  have g' := (law_d.good g)
  have E (z) : ev v (ρ.readdress (dMap x)) z ↔ ev v ρ (dMap x z) := ev_equiv D.good.1 D.principal z
  have s20 : dMap x (2::0::x) = 0::2::x := dMap_swap x [] 2 0 rfl
  have s30 : dMap x (3::0::x) = 0::3::x := dMap_swap x [] 3 0 rfl
  have s21 : dMap x (2::1::x) = 1::2::x := dMap_swap x [] 2 1 rfl
  have s31 : dMap x (3::1::x) = 1::3::x := dMap_swap x [] 3 1 rfl
  have out {d e : ℕ} (n : d ≠ e) {r : URule} {t} : ev v (.un r (d::x) t) (e::x) ↔ ev v t (e::x) :=
    ev_un_of (by simp [n.symm]) (by simp [Inputs])
  have out' {d e f : ℕ} (n : d ≠ f) {r : URule} {t} :
      ev v (.un r (d::x) t) (e::f::x) ↔ ev v t (e::f::x) :=
    ev_un_of (by simp) (by simp [Inputs,n])
  funext z; apply propext
  by_cases e : z = x
  · subst e
    rw [ev_un_self,ev_un_self]
    change (ev v _ (2::z) ∨ ev v _ (3::z)) ↔ (ev v _ (0::z) ∨ ev v _ (1::z))
    rw [ev_un_self,out (by decide),ev_un_self,ev_un_self,out (by decide),ev_un_self]
    change ((ev v _ (0::2::z) ∨ ev v _ (1::2::z)) ∨ (ev v ρ (0::3::z) ∨ ev v ρ (1::3::z))) ↔
      ((ev v _ (2::0::z) ∨ ev v _ (3::0::z)) ∨
        (ev v (ρ.readdress (dMap z)) (2::1::z) ∨ ev v (ρ.readdress (dMap z)) (3::1::z)))
    rw [out' (by decide),out' (by decide),out' (by decide),out' (by decide),E,E,E,E,s20,s30,s21,s31]
    tauto
  by_cases c : x <:+ z
  · refine iff_of_false ?_ ?_
    · by_cases i : z ∈ Inputs .ctr x
      · exact ev_un_input i
      · rw [ev_un_of e i]; exact ev_cone g c e i
    · by_cases i : z ∈ Inputs .or₂ x
      · exact ev_un_input i
      · rw [ev_un_of e i]; exact ev_cone g' c e i
  have o {d : ℕ} : ¬ d::x <:+ z := fun e => c (suffix_of_cons_suffix e)
  have O {w : Addr} {r : URule} {t} (h : ¬ w <:+ z) : ev v (.un r w t) z ↔ ev v t z :=
    ev_un_of (fun e => h (e ▸ List.suffix_refl _)) fun i => by
      obtain ⟨d,-,rfl⟩ := mem_inputs.mp i; exact h (List.suffix_cons _ _)
  rw [O c,O c,O o,O o,O o,O o,E,dMap_out c]

end Val

end PWS.LKStar.Weak.Full
