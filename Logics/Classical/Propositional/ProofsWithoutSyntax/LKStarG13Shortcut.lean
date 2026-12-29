import ProofsWithoutSyntax.LKStarG12Mixed
import ProofsWithoutSyntax.LKStarFMF

/-!
# G1 · The nine shortcuts for D without Mix

The paths of `G12.c6` consist of O2, O3, binary D and exchanges of a weakening with an ∨-rule. None of
them changes the number of Mix rules. So `g1_mixless` gives, for all nine cases and every marked context,
a path of the binary moves through proofs of the same sequent without Mix.
-/

set_option linter.unusedSimpArgs false

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13

open Perm PWS.LKStar.Formula Weak Weak.Full MixFree
open G12 (Intro kappa merge fill full to_kappa drop_outside drop_other drop_base drop_low
  dMap_stem)

variable {t p q ρ : FPT} {x y z : Addr} {A B : Formula} {r : URule} {Γ : ASeq}

/-- The binary moves of Theorem C that keep the number of Mix rules. -/
def Calm : FPT → FPT → Prop := Relation.EqvGen fun a b => Step a b ∧ fMixes a = fMixes b

namespace Calm

lemma one (e : Step p q) (c : fMixes p = fMixes q) : Calm p q := .rel _ _ ⟨e,c⟩
lemma refl (p : FPT) : Calm p p := Relation.EqvGen.refl _
lemma symm (e : Calm p q) : Calm q p := Relation.EqvGen.symm _ _ e
lemma trans (e : Calm p q) (a : Calm q t) : Calm p t := Relation.EqvGen.trans _ _ _ e a

lemma sound (e : Calm p q) : MarkedEq p q := by
  induction e with
  | rel _ _ h => exact .one h.1
  | refl => exact .refl _
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma good (e : Calm p q) (h : FGood p) : FGood q := e.sound.good h

lemma ctx (e : Calm p q) (C : Full.Context) : Calm (C.plug p) (C.plug q) := by
  induction e with
  | rel a b m => exact one (.ctx C m.1) (by rw [C.mixes (p:=a),C.mixes (p:=b),m.2])
  | refl => exact refl _
  | symm _ _ _ i => exact symm i
  | trans _ _ _ _ _ i j => exact trans i j

/-- All vertices prove the sequent without Mix. -/
lemma path (e : Calm p q) (h : FProves p Γ) (m : fMixes p = 0) :
    PathIn (fun a => FProves a Γ ∧ fMixes a = 0) Step p q := by
  have a := PathIn.of_eqvGen (ok:=fun u => FProves u Γ ∧ fMixes u = 0) e (by
    rintro a b ⟨s,c⟩
    obtain ⟨w,l⟩ := s.structural
    simp only [FProves,w,l,c]) ⟨h,m⟩
  exact a.map _root_.id (fun _ x => x) (fun k => k.1)

end Calm

/-- A path from a well-formed proof. -/
def Go (p q : FPT) : Prop := FGood p → Calm p q

namespace Go
lemma refl (p : FPT) : Go p p := fun _ => .refl _
lemma trans (e : Go p q) (d : Go q t) : Go p t := fun h => (e h).trans (d ((e h).good h))
lemma ctx (C : Full.Context) (e : Go p q) : Go (C.plug p) (C.plug q) :=
  fun h => (e (Context.good h)).ctx C
lemma rule (m : Rule p q) (c : fMixes p = fMixes q) : Go p q := fun h => .one (.localRule m h) c
lemma un (e : Go p q) : Go (.un r x p) (.un r x q) := e.ctx (.un r x .hole)
lemma wk (e : Go p q) : Go (.wk x A p) (.wk x A q) := e.ctx (.wk x A .hole)
end Go

/-! ## One-sided rules as binary rules -/

lemma expand (i : Intro) :
    Go (.un (i.rule A B) x t) (.un .or₂ x (fill A B x t i)) := by
  intro h
  cases i with
  | both => exact .refl _
  | left =>
    have b := h.child_none h.un_seq 1
    simp [Intro.rule,FPT.concl,unOp,URule.digits] at b
    obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none h.1.2.1 (z:=0::x) (by simp [Intro.rule,URule.digits]))
    refine (Calm.one (.localRule .o3b (h.build ⟨⟨h.un.1,b⟩,
      by simp [URule.fseq,FPT.concl,addRoot,k],by simp [FPT.concl,addRoot,h.1.2.2]⟩ ?_)) rfl).symm
    funext y
    by_cases e : y = 1::x
    · simp [Intro.rule,FPT.concl,e,b,unOp,URule.digits]
    simp [Intro.rule,FPT.concl,addRoot,URule.fseq,unOp,URule.digits,e,k]
  | right =>
    have b := h.child_none h.un_seq 0
    simp [Intro.rule,FPT.concl,unOp,URule.digits] at b
    obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
      (URule.finput_ne_none h.1.2.1 (z:=1::x) (by simp [Intro.rule,URule.digits]))
    refine (Calm.one (.localRule .o3a (h.build ⟨⟨h.un.1,b⟩,
      by simp [URule.fseq,FPT.concl,addRoot,k],by simp [FPT.concl,addRoot,h.1.2.2]⟩ ?_)) rfl).symm
    funext y
    by_cases e : y = 0::x
    · simp [Intro.rule,FPT.concl,e,b,unOp,URule.digits]
    simp [Intro.rule,FPT.concl,addRoot,URule.fseq,unOp,URule.digits,e,k]

lemma lift_wk (b : y ∉ Inputs r x) (d : y ≠ x) :
    Go (.wk y A (.un r x t)) (.un r x (.wk y A t)) := by
  intro h
  have n := h.1.2
  simp only [FPT.concl,unOp_of_ne _ _ d b] at n
  have c := r.fseq_congr (x:=x) (Γ:=(FPT.wk y A t).concl) (Γ':=t.concl)
    (fun i m => by
      have : i::x ≠ y := fun k => b (mem_inputs.mpr ⟨_,m,k.symm⟩)
      simp [FPT.concl,addRoot,this])
  refine (Calm.one (.localRule (.wun b) (h.build ⟨⟨h.wk.1.1,n⟩,by rw [c]; exact h.wk.1.2.1,
    by simp [FPT.concl,addRoot,d.symm,h.wk.1.2.2]⟩ ?_)) rfl).symm
  funext z
  simp only [FPT.concl] at c ⊢
  rw [c]
  by_cases k : z = y
  · subst z; rw [unOp_of_ne _ _ d b]; simp [addRoot]
  simp [addRoot,unOp,k]

lemma lift_fill (i : Intro) (x : Addr) : Go (fill A B (2::x) (.un .or₂ (3::x) t) i)
    (.un .or₂ (3::x) (fill A B (2::x) t i)) := by
  cases i with
  | both => exact .refl _
  | left | right => exact lift_wk (by simp [Inputs,URule.digits]) (by simp)

lemma to_full (a b : Intro) :
    Go (.un .ctr x (.un (a.rule A B) (2::x) (.un (b.rule A B) (3::x) ρ)))
      (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) (full a b A B x ρ)))) :=
  (Go.un (((expand b).un).trans ((expand a).trans (Go.un (lift_fill a x)))))

/-! ## Removing the copies of weakenings -/

/-- O2 at the copy d; the copy c survives. -/
lemma o2 {d c : ℕ} (b : Copies d c) :
    Go (.un .ctr y (.wk (d::y) A t)) (t.readdress (dropCopy y c)) := .rule (.o2 b) (by simp [fMixes])

lemma past {c : ℕ} : Go (.un .ctr (1::x) (.wk (c::0::x) A t))
    (.wk (c::0::x) A (.un .ctr (1::x) t)) :=
  .rule (.wun (by simp [Inputs,URule.digits])) rfl

lemma collapse (a b : Intro)
    (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) (full a b A B x ρ))))) :
    Go (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) ((full a b A B x ρ).readdress (dMap x)))))
      (.un ((a.join b).rule A B) x
        (merge a b 0 x (merge a b 1 x (ρ.readdress (kappa a b x))))) := by
  have s (d c : ℕ) (hd : d = 0 ∨ d = 1) (hc : c = 2 ∨ c = 3) :
      dMap x (d::c::x) = c::d::x := dMap_stem [] hd hc
  have s02 := s 0 2 (by simp) (by simp)
  have s12 := s 1 2 (by simp) (by simp)
  have s03 := s 0 3 (by simp) (by simp)
  have s13 := s 1 3 (by simp) (by simp)
  have c23 : Copies 2 3 := .inl ⟨rfl,rfl⟩
  have c32 : Copies 3 2 := .inr ⟨rfl,rfl⟩
  have out {e c : ℕ} {z : Addr} (n : ¬ x <:+ z) : dropCopy (e::x) c z = z := drop_outside n
  have hit {e c : ℕ} : dropCopy (e::x) c (c::e::x) = e::x := drop_append (e::x) c []
  have miss {e d c c' : ℕ} (n : d ≠ e) : dropCopy (e::x) c (c'::d::x) = c'::d::x :=
    drop_other n []
  have stem {u : Addr} {d c : ℕ} := dMap_stem (x:=x) u (d:=d) (c:=c)
  cases a <;> cases b <;>
    simp only [full,fill,FPT.readdress,s02,s12,s03,s13,merge,Intro.uses,Intro.join,Intro.rule] <;>
    norm_num
  · -- left, left
    rw [← to_kappa (dropCopy (1::x) 3 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    refine (Go.un (Go.un (o2 c23))).trans ?_
    simp only [FPT.readdress,hit]
    exact (Go.un (.rule (.wun (by simp [Inputs,URule.digits])) rfl)).trans (.rule .o3b rfl)
  · -- left, right
    rw [← to_kappa (dropCopy (0::x) 2 ∘ dropCopy (1::x) 3 ∘ dMap x) h
      (fun z n => by simp [dMap_out n,out n]) (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp,← readdress_comp]
    refine (Go.un (Go.un (o2 c23))).trans ?_
    simp only [FPT.readdress,miss (show 0 ≠ 1 by decide)]
    exact Go.un (o2 c32)
  · -- left, both
    rw [← to_kappa (dropCopy (1::x) 3 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    exact Go.un (Go.un (o2 c23))
  · -- right, left
    rw [← to_kappa (dropCopy (0::x) 3 ∘ dropCopy (1::x) 2 ∘ dMap x) h
      (fun z n => by simp [dMap_out n,out n]) (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp,← readdress_comp]
    refine (Go.un (Go.un (past.trans (Go.wk (o2 c32))))).trans ?_
    exact Go.un (o2 c23)
  · -- right, right
    rw [← to_kappa (dropCopy (0::x) 3 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    refine (Go.un ((Go.un (past.trans (Go.wk past))).trans (o2 c23))).trans ?_
    simp only [FPT.readdress,hit,drop_low]
    exact .rule .o3a rfl
  · -- right, both
    rw [← to_kappa (dropCopy (0::x) 3 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    refine (Go.un ((Go.un past).trans (o2 c23))).trans ?_
    simp only [FPT.readdress,drop_low]
    exact .refl _
  · -- both, left
    rw [← to_kappa (dropCopy (1::x) 2 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    exact Go.un (Go.un (o2 c32))
  · -- both, right
    rw [← to_kappa (dropCopy (0::x) 2 ∘ dMap x) h (fun z n => by simp [dMap_out n,out n])
      (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base]),← readdress_comp]
    refine (Go.un ((Go.un past).trans (o2 c32))).trans ?_
    simp only [FPT.readdress,drop_low]
    exact .refl _
  · -- both, both
    rw [← to_kappa (dMap x) h (fun z n => dMap_out n) (by
        rintro u d c (rfl|rfl) (⟨rfl,k⟩|⟨rfl,k⟩) <;>
          simp_all [Intro.uses,drop_append,drop_other,drop_base])]
    exact .refl _

/-- The redex of the shortcut for the rules a and b at the copies 2 and 3. -/
def shortL (a b : Intro) (A B : Formula) (x : Addr) (ρ : FPT) : FPT :=
  .un .ctr x (.un (a.rule A B) (2::x) (.un (b.rule A B) (3::x) ρ))

/-- The other side: one ∨-rule, and a contraction for each part that both copies have. -/
def shortR (a b : Intro) (A B : Formula) (x : Addr) (ρ : FPT) : FPT :=
  .un ((a.join b).rule A B) x (merge a b 0 x (merge a b 1 x (ρ.readdress (kappa a b x))))

theorem shortcut (a b : Intro) : Go (shortL a b A B x ρ) (shortR a b A B x ρ) := fun h =>
  have e := to_full a b h
  have g := e.good h
  e.trans ((Go.trans (.rule .d (by simp [fMixes])) (collapse a b g)) g)

/-- **G1 with Mix.** Every shortcut is a path of the binary moves through marked proofs of the sequent. -/
theorem g1 (a b : Intro) (A B : Formula) (x : Addr) (ρ : FPT) (C : Full.Context) (Γ : ASeq)
    (h : FProves (C.plug (shortL a b A B x ρ)) Γ) :
    PathIn (fun t => FProves t Γ) Step (C.plug (shortL a b A B x ρ)) (C.plug (shortR a b A B x ρ)) :=
  (((shortcut a b).ctx C) ⟨h.1,h.2.1 ▸ h.2.2⟩).sound.path h

/-- **G1 without Mix.** If the proof has no Mix, then no vertex of the path has one. -/
theorem g1_mixless (a b : Intro) (A B : Formula) (x : Addr) (ρ : FPT) (C : Full.Context) (Γ : ASeq)
    (h : FProves (C.plug (shortL a b A B x ρ)) Γ) (m : fMixes (C.plug (shortL a b A B x ρ)) = 0) :
    PathIn (fun t => FProves t Γ ∧ fMixes t = 0) Step
      (C.plug (shortL a b A B x ρ)) (C.plug (shortR a b A B x ρ)) :=
  (((shortcut a b).ctx C) ⟨h.1,h.2.1 ▸ h.2.2⟩).path h m

end PWS.LKStar.G13
