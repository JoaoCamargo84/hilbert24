import ProofsWithoutSyntax.LKStarG12Need

/-! # c3: schemes that change the number of rules

`o4` is the only scheme that changes the number of conjunction rules and `absorb` the only one
that changes the number of axioms. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Need

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch In Closed)
open PWS.LKStar.Syn.Need.Act (l d)
open PWS.LKStar.G12.Erase (Real)
open Weak.WPT

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r : URule} {n : ℕ} {σ : Addr → Addr}

/-- The number of conjunction rules. -/
def ands : MPT → ℕ
  | .ax .. | .star => 0
  | .wk _ _ p | .mark _ p | .un _ _ p => ands p
  | .and _ p q => ands p + ands q + 1
  | .mix p q => ands p + ands q

/-- The number of axioms. -/
def axs : MPT → ℕ
  | .ax .. => 1
  | .star => 0
  | .wk _ _ p | .mark _ p | .un _ _ p => axs p
  | .and _ p q | .mix p q => axs p + axs q

lemma ands_addr : ands (p.readdress σ) = ands p := by
  induction p <;> simp_all [MPT.readdress,ands]
lemma axs_addr : axs (p.readdress σ) = axs p := by
  induction p <;> simp_all [MPT.readdress,axs]

lemma all_in (Γ : ASeq) : In (fun _ => True) Γ := fun _ _ _ => trivial
lemma all_closed : Closed fun _ => True := ⟨fun _ => ⟨trivial,trivial⟩,fun _ => ⟨trivial,trivial⟩⟩

theorem ands_inv : Invariant ands (fun _ => True) (· = .o4) where
  ctx C _ e _ := by
    clear * - e
    induction C <;> simp_all [Context.plug,ands]
  rule k o e _ _ _ _ _ := by
    cases e
    case exchange => exact (k.1 rfl).elim
    case swap => exact (k.2.1 rfl).elim
    case drop => exact (k.2.2 rfl).elim
    case o4 => exact (o rfl).elim
    all_goals simp [ands,ands_addr,marks,dax] <;> omega
  rot e _ _ _ _ := by cases e <;> simp [ands,ands_addr] <;> omega

theorem axs_inv : Invariant axs (fun _ => True) (· = .absorb) where
  ctx C _ e _ := by
    clear * - e
    induction C <;> simp_all [Context.plug,axs]
  rule k o e _ _ _ _ _ := by
    cases e
    case exchange => exact (k.1 rfl).elim
    case swap => exact (k.2.1 rfl).elim
    case drop => exact (k.2.2 rfl).elim
    case absorb => exact (o rfl).elim
    all_goals simp [axs,axs_addr,marks,dax,K] <;> omega
  rot e _ _ _ _ := by cases e <;> simp [axs,axs_addr] <;> omega

/-- The verdict from two examples. -/
theorem c3_pair {α : Type} {F : MPT → α} {n : Nm} (I : Invariant F (fun _ => True) (· = n)) {m : ℕ}
    {a b : Weak.WPT} (e : PWS.LKStar.Syn.Need.Check.same m a b = true)
    (ne : F (embed a) ≠ F (embed b)) : Qc3 (sch n) := by
  obtain ⟨ha,hb,i⟩ := PWS.LKStar.Syn.Need.Check.same_spec e
  exact c3_of I all_closed ha hb (all_in _) i ne

theorem c3_o4 : Qc3 s_o4 := by
  refine c3_pair ands_inv (m := 12)
    (a := and [1] (wk [0,1] (l 5) (ax [2] [3] 0)) (wk [1,1] (l 6) (ax [4] [5] 1)))
    (b := wk [1] (.conj (l 5) (l 6)) (mix (ax [2] [3] 0) (ax [4] [5] 1))) (by decide +kernel) ?_
  simp [embed,ands]

theorem c3_absorb : Qc3 s_absorb := by
  refine c3_pair axs_inv (m := 12)
    (a := and [1] (wk [0,1] (l 5) (ax [2] [3] 0)) (ax [1,1] [4] 1))
    (b := wk [1] (.conj (l 5) (l 1)) (wk [4] (d 1) (ax [2] [3] 0))) (by decide +kernel) ?_
  simp [embed,axs]

end PWS.LKStar.G12.Need
