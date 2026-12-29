import ProofsWithoutSyntax.LKStarUnweakenedTree
import ProofsWithoutSyntax.LKStarGentzenSchedule

/-!
# The Gentzen strategy without weakening

Start the strategy of G8e from proofs without weakening. At every checkpoint the proof is
equivalent to one without weakening, and the strategy can end the phase there. Inside a phase
the strategy does use weakening: it pads every branch that has no occurrence of the cut formula.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unweakened

open PWS.LKStar.Formula Image CutTree
open Perm (Addr ASeq PT)
open Compound (Frame Reduce Target)
open Gentzen (Paper Related Elim Code)
open Weak.Full (FPT)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula}

/-! ## Ordinary proofs without weakening -/

/-- An ordinary proof without weakening and without default rules. -/
def Weakless : FPT → Prop
  | .ax _ _ _ | .ident _ _ _ => True
  | .un (.or₀ _) _ _ | .un (.or₁ _) _ _ => False
  | .un .or₂ _ t | .un .ctr _ t => Weakless t
  | .and _ l r | .mix l r => Weakless l ∧ Weakless r
  | .wk _ _ _ | .star | .mark _ _ => False

lemma weakless_strong (t : PT) : Weakless (Weak.Full.ofW (Weak.strong t)) ↔ NoDefault t := by
  induction t with
  | ax => exact Iff.rfl
  | un r x t ih => cases r <;> first | exact Iff.rfl | exact ih
  | and x l r i j => exact and_congr i j
  | mix l r i j => exact and_congr i j

/-- An LK* derivation as an ordinary proof. -/
def paper {t : PT} (h : Perm.Proves t Γ) : Paper Γ :=
  have k := strong_proves h
  ⟨Weak.Full.ofW (Weak.strong t),⟨Weak.Full.ofW_wf k.1,(Weak.Full.ofW_concl k.1).trans k.2.1,k.2.2⟩,
    Weak.Full.ofW_ordinary _⟩

theorem paper_iso {t : PT} (h : Perm.Proves t Γ) :
    (paper h).cp.toData.Iso (strongProof h).toData :=
  Weak.Full.toCombinatorialProof_indep _ _ (strong_proves h) (Weak.Full.LaxEq.refl _)

/-- A proof is unweakened iff the permitted equations lead to a proof without weakening that
comes from LK*. -/
theorem paper_iff (hi : Perm.Incomp Γ) (p : Paper Γ) : Unweakened p.cp ↔
    ∃ (t : PT) (h : Perm.Proves t Γ), NoDefault t ∧ Related p (paper h) := by
  constructor
  · intro u
    obtain ⟨t,h,n,i⟩ := (unweakened_iff hi p.cp).mp ⟨p.joins,u⟩
    exact ⟨t,h,n,Gentzen.related_iff.mpr (iso_trans i (iso_symm (paper_iso h)))⟩
  · rintro ⟨t,h,n,r⟩
    exact unweakened_of_iso
      (iso_symm (iso_trans (Gentzen.related_iff.mp r) (paper_iso h))) ((unweakened_strong h).mpr n)

/-- One phase. The result is unweakened, and the same phase can end at a proof without
weakening. -/
theorem phase (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (c : Perm.Incomp Ω)
    {p : Paper Γ} {q : Paper Δ} (up : Unweakened p.cp) (uq : Unweakened q.cp) {r : Paper Ω}
    (h : Elim f p q r) : Unweakened r.cp ∧
      ∃ r' : Paper Ω, Weakless r'.tree ∧ Related r r' ∧ Elim f p q r' := by
  have u := reduce f a.inc b.inc c p.joins q.joins up uq h.project
  obtain ⟨t,k,n,e⟩ := (paper_iff c r).mp u
  exact ⟨u,paper k,(weakless_strong t).mpr n,e,h.change (.refl _) (.refl _) e⟩

/-! ## All checkpoints of a schedule -/

variable {V E : Type} [Fintype V] {D : Diagram V E}

lemma trace_light {s t : State D} {log : List (E × State D)}
    (h : Trace (@Reduce) s log t) (o : Light s) : ∀ c ∈ log, Light c.2 := by
  induction h with
  | nil => exact fun _ m => by cases m
  | cons k _ ih =>
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · exact step_light k o
    · exact ih (step_light k o) c m

/-- Every checkpoint and the final proof of every complete program, in every order. -/
theorem program [Fintype E] {I : D.Input} (o : ∀ v, Unweakened (I.X v))
    {a : Gentzen.Schedule.Supply I} {es : List E} {x : Gentzen.Term E D.Ω}
    {log : List (E × State D)} {t : State D} {r : Paper D.Ω}
    (h : Gentzen.Schedule.Complete a es x log t r) :
    (∀ c ∈ log, Light c.2) ∧ Unweakened r.cp ∧ ∃ r' : Paper D.Ω, Weakless r'.tree ∧ Related r r' := by
  have s := start_light o
  have u : Unweakened r.cp := by
    obtain ⟨Z,k,i⟩ := h.attains
    exact unweakened_of_iso i (outcome_light k s)
  obtain ⟨t,k,n,e⟩ := (paper_iff r.proves.2.2 r).mp u
  exact ⟨trace_light h.ledger.trace s,u,paper k,(weakless_strong t).mpr n,e⟩

/-! ## Weakening inside a phase -/

/-- No weakening occurs in the list expression. -/
def Dry : Code → Prop
  | .ax _ => True
  | .wk _ _ => False
  | .ex _ p | .par p | .ctr p => Dry p
  | .tensor _ p q | .mix _ p q | .cut _ p q => Dry p ∧ Dry q

lemma dry_pad {D : Seq} {p : Code} (h : Dry (p.pad D)) : D = [] := by
  cases D with
  | nil => rfl
  | cons => exact h.elim

lemma dry_gather (d : ℕ) (p : Code) (h : Dry (Code.gather d p)) : Dry p := by
  induction d generalizing p with
  | zero => exact h
  | succ d ih => exact ih (Code.roll 1 (d+d) (.ctr (.ex (.keep (.roll d 1)) p))) h

lemma dry_combine {n m d : ℕ} {p : Code} (h : Dry (p.combine n m d)) : Dry p :=
  dry_gather d (((p.weave n m d)).roll (n+m) (d+d)) h

/-- A branch of the receiver without an occurrence of the cut formula gets a weakening for
every formula of the other context. So a phase uses weakening whenever a conjunction or Mix of
the receiver has all occurrences of the cut formula on one side. -/
theorem send_dry {R : Gentzen.Method} {D : Seq} {Q p r : Code} {w : Gentzen.Mask}
    (h : Gentzen.Send R A D Q w p r) (n : ∀ x ∈ w, x.2 = false) (d : Dry r) : D = [] := by
  have off {x : Formula × Bool} {w : Gentzen.Mask} (n : ∀ y ∈ x :: w, y.2 = false) {X Y : Formula} :
      ∀ y ∈ (X,false) :: (Y,false) :: w, y.2 = false := by
    intro y m
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|m
    · rfl
    · rfl
    · exact n y (List.mem_cons_of_mem _ m)
  induction h with
  | ax a => exact dry_pad (p:=.ax a) d
  | plugL a e => exact absurd (n _ (List.mem_cons_self ..)) (by simp)
  | plugR a e => exact absurd (n _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by simp)
  | ex s _ ih => exact ih (fun x m => n x ((s.perm _).mem_iff.mp m)) d
  | wk => exact d.elim
  | par _ ih => exact ih (off n) d
  | ctr _ ih => exact ih (off n) d
  | split _ _ => exact absurd (n _ (List.mem_cons_self ..)) (by simp)
  | mix _ _ i _ => exact i (fun x m => n x (List.mem_append_left _ m)) (dry_combine d).1
  | tensor _ _ i _ =>
    refine i (fun x m => ?_) (dry_combine d).1
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    · exact n x (List.mem_cons_of_mem _ (List.mem_append_left _ m))
  | fire => exact absurd (n _ (List.mem_cons_self ..)) (by simp)

/-- The case that needs weakening in a cut of proofs without weakening: the receiver ends with
a conjunction whose second premise has no occurrence of the cut formula. -/
theorem idle_branch {R : Gentzen.Method} {D : Seq} {Q q s s' : Code} {t : Gentzen.Mask}
    {Y : Formula} {n m d : ℕ} (o : D ≠ [])
    (k : Gentzen.Send R A D Q ((Y,false) :: t) q s') (e : ∀ x ∈ t, x.2 = false) :
    ¬ Dry (.rebuild n m d s s') := fun g => o (send_dry k (fun x m => by
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      · exact e x m) (dry_combine g).2)

end PWS.LKStar.Unweakened
