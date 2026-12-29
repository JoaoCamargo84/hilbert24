import ProofsWithoutSyntax.LKStarFMove

/-! # The old marked calculus inside the full one

Each single contextual step of G5d (`Marked.Step true`) and of G5-MF
(`Marked.MFStep`) is a single step of the full calculus, in the full context
obtained by embedding the old context. The embedding preserves the conclusion,
well-formedness, the lax drawing, the forced tokens and hence the marked
semantics (`iso_ofM`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ : ASeq} {t p q : Marked.MPT} {x y z : Addr} {A B : Formula} {r : URule}

lemma ofM_readdress (σ : Addr → Addr) (t : Marked.MPT) :
    ofM (t.readdress σ) = (ofM t).readdress σ := by
  induction t <;> simp [ofM, Marked.MPT.readdress, FPT.readdress, *]

lemma ofM_marks (l : List Addr) (t : Marked.MPT) : ofM (Marked.marks l t) = marks l (ofM t) := by
  induction l <;> simp [Marked.marks, marks, ofM, *]

/-- The embedding of the old marked syntax is faithful. -/
lemma ofM_injective : Function.Injective ofM := by
  intro a b e
  induction a generalizing b with
  | ax => cases b <;> simp_all [ofM]
  | star => cases b <;> simp_all [ofM]
  | un r x a ih =>
    cases b <;> simp only [ofM, FPT.un.injEq, reduceCtorEq] at e
    obtain ⟨rfl, rfl, h⟩ := e
    rw [ih h]
  | wk x A a ih =>
    cases b <;> simp only [ofM, FPT.wk.injEq, reduceCtorEq] at e
    obtain ⟨rfl, rfl, h⟩ := e
    rw [ih h]
  | mark x a ih =>
    cases b <;> simp only [ofM, FPT.mark.injEq, reduceCtorEq] at e
    obtain ⟨rfl, h⟩ := e
    rw [ih h]
  | and x a a' i j =>
    cases b <;> simp only [ofM, FPT.and.injEq, reduceCtorEq] at e
    obtain ⟨rfl, h, k⟩ := e
    rw [i h, j k]
  | mix a a' i j =>
    cases b <;> simp only [ofM, FPT.mix.injEq, reduceCtorEq] at e
    obtain ⟨h, k⟩ := e
    rw [i h, j k]

/-- Embedding of old contexts. -/
def ofMC : Marked.Context → Context
  | .hole => .hole
  | .wk x A C => .wk x A (ofMC C)
  | .un r x C => .un r x (ofMC C)
  | .andL x C q => .andL x (ofMC C) (ofM q)
  | .andR x p C => .andR x (ofM p) (ofMC C)
  | .mixL C q => .mixL (ofMC C) (ofM q)
  | .mixR p C => .mixR (ofM p) (ofMC C)
  | .mark x C => .mark x (ofMC C)

lemma ofM_plugC (C : Marked.Context) (t : Marked.MPT) :
    ofM (C.plug t) = (ofMC C).plug (ofM t) := by
  induction C <;> simp [Marked.Context.plug, Context.plug, ofMC, ofM, *]

lemma lift_rotation (m : Marked.Rotation p q) : Rotation (ofM p) (ofM q) := by
  cases m with
  | uu h w => exact .uu h (ofM_good w)
  | andL h w => exact .andL h (ofM_good w)
  | andR h w => exact .andR h (ofM_good w)
  | mixL w => exact .mixL (ofM_good w)
  | mixR w => exact .mixR (ofM_good w)
  | mixComm w => exact .mixComm (ofM_good w)
  | mixAssoc w => exact .mixAssoc (ofM_good w)
  | ma00 w => exact .ma00 (ofM_good w)
  | ma01 w => exact .ma01 (ofM_good w)
  | ma10 w => exact .ma10 (ofM_good w)
  | ma11 w => exact .ma11 (ofM_good w)
  | aa00 h d w => exact .aa00 h (by rw [ofM_concl w.1.1.1]; exact d) (ofM_good w)
  | aa01 h d w => exact .aa01 h (by rw [ofM_concl w.1.1.2.1]; exact d) (ofM_good w)
  | aa10 h d w => exact .aa10 h (by rw [ofM_concl w.1.2.1.1]; exact d) (ofM_good w)
  | aa11 h d w => exact .aa11 h (by rw [ofM_concl w.1.2.1.2.1]; exact d) (ofM_good w)
  | ctrComm w =>
    simp only [ofM, ofM_readdress]
    exact .ctrComm (ofM_good w)
  | ctrAssoc w =>
    simp only [ofM, ofM_readdress]
    exact .ctrAssoc (ofM_good w)

lemma lift_rule (m : Marked.Rule p q) (h : Marked.MGood p) : Rule (ofM p) (ofM q) := by
  cases m with
  | o2 b =>
    simp only [ofM, ofM_readdress]
    exact .o2 b
  | ww => exact .ww
  | wun b => exact .wun b
  | wmixL => exact .wmixL
  | wmixR => exact .wmixR
  | wandL b => exact .wandL b
  | wandR b => exact .wandR b
  | o4 => exact .o4
  | o3a => exact .o3a
  | o3b => exact .o3b
  | o3c => exact .o3c
  | o3d => exact .o3d
  | m2un =>
    simp only [ofM, ofM_marks]
    exact .m2un
  | m2side n => exact .m2side n
  | m2wk n => exact .m2wk n
  | m2and => exact .m2and
  | m2mixL a => exact .m2mixL (by rw [ofM_concl h.1.1.1]; exact a)
  | m2mixR a => exact .m2mixR (by rw [ofM_concl h.1.1.2.1]; exact a)
  | m2andL a n => exact .m2andL (by rw [ofM_concl h.1.1.1]; exact a) n
  | m2andR a n => exact .m2andR (by rw [ofM_concl h.1.1.2.1]; exact a) n
  | m2comm => exact .m2comm
  | m2idem => exact .m2idem
  | m3 => exact .m3
  | m5L => exact .m5L
  | m5R => exact .m5R
  | m1R => exact .m1R
  | m1L => exact .m1L
  | m4 b => exact .m4 b

/-- A single old contextual step is a single full step. -/
theorem lift_step {b : Bool} (m : Marked.Step b p q) : Step (ofM p) (ofM q) := by
  induction m with
  | localRule m h => exact .localRule (lift_rule m h) (ofM_good h)
  | perm m => exact .perm (lift_rotation m)
  | ctx C _ ih =>
    rw [ofM_plugC, ofM_plugC]
    exact .ctx (ofMC C) ih

lemma lift_steps {b : Bool} (m : Marked.Steps b p q) : MarkedEq (ofM p) (ofM q) := by
  induction m with
  | rel _ _ s => exact MarkedEq.one (lift_step s)
  | refl => exact MarkedEq.refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma ofM_sem {t : Marked.MPT} (h : t.WF) (j : t.Wire → ι) :
    sem (ofM t) (j ∘ ofMWire t) = Marked.sem t j := by
  unfold sem Marked.sem
  rw [ofM_concl h, ofM_lax, ofM_forced]

/-- The full marked semantics restricts to the old one. -/
theorem iso_ofM (hp : p.WF) (hq : q.WF) : Iso (ofM p) (ofM q) ↔ Marked.Iso p q := by
  constructor
  · rintro ⟨ι, l, j, hl, hj, e⟩
    refine ⟨ι, l ∘ (ofMWire p).symm, j ∘ (ofMWire q).symm,
      hl.comp (ofMWire p).symm.injective, hj.comp (ofMWire q).symm.injective, ?_⟩
    rw [← ofM_sem hp, ← ofM_sem hq]
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using e
  · rintro ⟨ι, l, j, hl, hj, e⟩
    exact ⟨ι, l ∘ ofMWire p, j ∘ ofMWire q, hl.comp (ofMWire p).injective,
      hj.comp (ofMWire q).injective, by rw [ofM_sem hp, ofM_sem hq, e]⟩

end PWS.LKStar.Weak.Full
