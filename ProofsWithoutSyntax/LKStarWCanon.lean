import ProofsWithoutSyntax.LKStarWHubIso

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-! The equivalence generated in all contexts by the 24 families and
the single whole-subproof garbage collection equation. -/

inductive Move : WPT → WPT → Prop
  | root {t t' : WPT} : Rotation t t' → Move t t'
  | gc {t : WPT} : WGood t → Move t (Weak.gc t)
  | wk {x : Addr} {A : Formula} {t t' : WPT} : Move t t' → Move (.wk x A t) (.wk x A t')
  | un {r : URule} {x : Addr} {t t' : WPT} : Move t t' → Move (.un r x t) (.un r x t')
  | andL {x : Addr} {t t' u : WPT} : Move t t' → Move (.and x t u) (.and x t' u)
  | andR {x : Addr} {t u u' : WPT} : Move u u' → Move (.and x t u) (.and x t u')
  | mixL {t t' u : WPT} : Move t t' → Move (.mix t u) (.mix t' u)
  | mixR {t u u' : WPT} : Move u u' → Move (.mix t u) (.mix t u')
def ExcEq : WPT → WPT → Prop := Relation.EqvGen Move

lemma Move.structural (m : Move p q) : (p.WF ↔ q.WF) ∧ q.concl = p.concl := by
  induction m with
  | root r =>
    obtain ⟨hp,w,c⟩ := r.sound
    exact ⟨iff_of_true hp.1 w,c.concl⟩
  | gc h => exact ⟨iff_of_true h.1 (gc_proves h).1,(gc_proves h).2.1⟩
  | wk _ ih | un _ ih | andL _ ih | andR _ ih | mixL _ ih | mixR _ ih =>
    exact ⟨by simp only [WPT.WF,ih.1,ih.2],by simp only [WPT.concl,ih.2]⟩

lemma Move.proves (m : Move p q) : WProves p Γ ↔ WProves q Γ := by
  obtain ⟨w,c⟩ := m.structural
  simp only [WProves,w,c]

lemma Move.reduces (m : Move p q) (h : WGood p) : Reduces p q := by
  induction m with
  | root r => exact r.reduces
  | gc h => exact reduces_gc h
  | wk _ ih => exact (ih h.wk).wk h
  | un _ ih => exact (ih h.un).un h
  | andL _ ih => exact (ih h.and.1).and (Reduces.refl h.and.2) h
  | andR _ ih => exact (Reduces.refl h.and.1).and (ih h.and.2) h
  | mixL _ ih => exact (ih h.mix.1).mix (Reduces.refl h.mix.2) h
  | mixR _ ih => exact (Reduces.refl h.mix.1).mix (ih h.mix.2) h

lemma Move.good (m : Move p q) (h : WGood p) : WGood q :=
  ⟨m.structural.1.mp h.1,by rw [m.structural.2]; exact h.2⟩

theorem Move.sound (m : Move p q) (h : WGood p) : HubIso p q :=
  (m.reduces h).iso h (m.good h) m.structural.2

theorem Rotation.sound_hub (m : Rotation p q) : HubIso p q :=
  (Move.root m).sound m.sound.1

/-- Proof contexts, including weakening and both sides of each binary rule. -/
inductive Context where
  | hole
  | wk (x : Addr) (A : Formula) (C : Context)
  | un (r : URule) (x : Addr) (C : Context)
  | andL (x : Addr) (C : Context) (q : WPT)
  | andR (x : Addr) (p : WPT) (C : Context)
  | mixL (C : Context) (q : WPT)
  | mixR (p : WPT) (C : Context)

def Context.plug : Context → WPT → WPT
  | .hole,t => t
  | .wk x A C,t => .wk x A (C.plug t)
  | .un r x C,t => .un r x (C.plug t)
  | .andL x C q,t => .and x (C.plug t) q
  | .andR x p C,t => .and x p (C.plug t)
  | .mixL C q,t => .mix (C.plug t) q
  | .mixR p C,t => .mix p (C.plug t)

lemma Context.move (C : Context) (m : Move p q) : Move (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact m
  | wk _ _ _ ih => exact .wk ih
  | un _ _ _ ih => exact .un ih
  | andL _ _ _ ih => exact .andL ih
  | andR _ _ _ ih => exact .andR ih
  | mixL _ _ ih => exact .mixL ih
  | mixR _ _ ih => exact .mixR ih

lemma Context.good {C : Context} (h : WGood (C.plug p)) : WGood p := by
  induction C with
  | hole => exact h
  | wk _ _ _ ih => exact ih h.wk
  | un _ _ _ ih => exact ih h.un
  | andL _ _ _ ih => exact ih h.and.1
  | andR _ _ _ ih => exact ih h.and.2
  | mixL _ _ ih => exact ih h.mix.1
  | mixR _ _ ih => exact ih h.mix.2

/-- Lemma G, with the original conclusion preserved. -/
theorem lemmaG (C : Context) (h : WGood (C.plug p)) :
    WProves (C.plug (gc p)) (C.plug p).concl ∧ HubIso (C.plug p) (C.plug (gc p)) := by
  have m := C.move (Move.gc (Context.good h))
  exact ⟨m.proves.mp ⟨h.1,rfl,h.2⟩,m.sound h⟩

theorem ExcEq.proves (m : ExcEq p q) : WProves p Γ ↔ WProves q Γ := by
  induction m with
  | rel _ _ h => exact h.proves
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem ExcEq.sound (m : ExcEq p q) (h : WProves p Γ) : HubIso p q := by
  induction m with
  | rel _ _ e => exact e.sound h.good
  | refl u => exact (hubIso_iff_gc h.good h.good).mpr (gc_iso_refl _)
  | symm u v e ih =>
    have w := (ExcEq.proves e).mpr h
    exact (hubIso_iff_gc h.good w.good).mpr
      (gc_iso_symm ((hubIso_iff_gc w.good h.good).mp (ih w)))
  | trans u v w e d i j =>
    have k := (ExcEq.proves e).mp h
    have l := (ExcEq.proves d).mp k
    exact (hubIso_iff_gc h.good l.good).mpr (gc_iso_trans
      ((hubIso_iff_gc h.good k.good).mp (i h)) ((hubIso_iff_gc k.good l.good).mp (j k)))

lemma strong_readdress (σ : Addr → Addr) (u : PT) :
    strong (u.readdress σ) = (strong u).readdress σ := by
  induction u <;> simp [PT.readdress,WPT.readdress,strong, *]

lemma strong_rotation {u v : PT} (m : Perm.RStep u v) : Rotation (strong u) (strong v) := by
  cases m with
  | uu h w => exact .uu h ((strong_good _).mpr w)
  | andL h w => exact .andL h ((strong_good _).mpr w)
  | andR h w => exact .andR h ((strong_good _).mpr w)
  | mixL w => exact .mixL ((strong_good _).mpr w)
  | mixR w => exact .mixR ((strong_good _).mpr w)
  | mixComm w => exact .mixComm ((strong_good _).mpr w)
  | mixAssoc w => exact .mixAssoc ((strong_good _).mpr w)
  | ma00 w => exact .ma00 ((strong_good _).mpr w)
  | ma01 w => exact .ma01 ((strong_good _).mpr w)
  | ma10 w => exact .ma10 ((strong_good _).mpr w)
  | ma11 w => exact .ma11 ((strong_good _).mpr w)
  | aa00 h d w => exact .aa00 h (by rw [strong_concl]; exact d) ((strong_good _).mpr w)
  | aa01 h d w => exact .aa01 h (by rw [strong_concl]; exact d) ((strong_good _).mpr w)
  | aa10 h d w => exact .aa10 h (by rw [strong_concl]; exact d) ((strong_good _).mpr w)
  | aa11 h d w => exact .aa11 h (by rw [strong_concl]; exact d) ((strong_good _).mpr w)
  | ctrComm w =>
    simp only [strong,strong_readdress]
    exact .ctrComm ((strong_good _).mpr w)
  | ctrAssoc w =>
    simp only [strong,strong_readdress]
    exact .ctrAssoc ((strong_good _).mpr w)

lemma strong_move {u v : PT} (m : Perm.Step u v) : Move (strong u) (strong v) := by
  induction m with
  | root r => exact .root (strong_rotation r)
  | un _ ih => exact .un ih
  | andL _ ih => exact .andL ih
  | andR _ ih => exact .andR ih
  | mixL _ ih => exact .mixL ih
  | mixR _ ih => exact .mixR ih

lemma strong_perm {u v : PT} (m : Perm.PermEq u v) : ExcEq (strong u) (strong v) := by
  induction m with
  | rel _ _ h => exact .rel _ _ (strong_move h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

lemma ExcEq.restore (m : ExcEq p q) (Γ : ASeq) (l : List Addr) :
    ExcEq (Weak.restore Γ l p) (Weak.restore Γ l q) := by
  induction m with
  | rel p q h =>
    apply Relation.EqvGen.rel
    induction l generalizing p q with
    | nil => exact h
    | cons x l ih => exact ih _ _ (Move.wk (A:=(Γ x).getD (.lit 0 false)) (x:=x) h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

/-- Theorem B, local canonicity for unit-free LK*W. -/
theorem theoremB (h : WProves p Γ) (w : WProves q Γ) : HubIso p q ↔ ExcEq p q := by
  refine ⟨fun e => ?_,fun m => m.sound h⟩
  have c := w.2.1.trans h.2.1.symm
  have a := e.core_perm h.good w.good c
  have b : (core q).concl = (core p).concl := a.sound.2.1
  have g : ExcEq (gc p) (gc q) := by
    rw [gc,gc,c,dead_eq c b]
    exact (strong_perm a).restore _ _
  exact .trans _ _ _ (.rel _ _ (.gc h.good))
    (.trans _ _ _ g (.symm _ _ (.rel _ _ (.gc w.good))))
