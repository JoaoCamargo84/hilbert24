import ProofsWithoutSyntax.LKStarG11CutTime
import ProofsWithoutSyntax.LKStarG11CutBlank

/-!
# A cut whose runs have no garbage

Both inputs use a compound cut formula, and still the time of garbage collection does not
matter, because every coupling of every run lifts. The left input needs a Mix rule. So the
condition that neither input uses the cut formula is not necessary.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)
open Image (Annals strongProof)
open Atomic (StrongAt)
open Linking

namespace Eval

variable {F : ℕ → Formula} {S t : State} {K : List ℕ} {T : Tab}

/-- Every table of every run without collection is its own hub. -/
def calm (F : ℕ → Formula) (n : ℕ) : List ℕ → Tab → Bool :=
  Nat.rec (fun _ _ => false) (fun _ r K T => cond (Nat.beq (size (hub F T)) (size T))
    (every (fun p => r p.1 p.2) (next F K T)) false) n

lemma hub_lifts {Γ : ASeq} {X : Linking Γ} (h : X.Shows T.table) (f : Forms Γ (spell F))
    (e : Nat.beq (size (hub F T)) (size T) = true) : X.Lifts Set.univ := by
  rw [beq_iff,size_eq,size_eq] at e
  have a := (shows_hub h f).card
  have b := h.card
  rw [Fintype.card_fin] at a b
  have q : X.hub.ncard = Nat.card X.ι := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α:=X.ι),b,← e,← a]
    exact Nat.card_eq_fintype_card (α:=X.core.ι)
  exact hub_univ.mp (Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ,q]) (Set.toFinite _))

lemma calm_lifts (h : On F K T S) (e : Nat.beq (size (hub F T)) (size T) = true) :
    S.X.Lifts Set.univ := hub_lifts h.table h.forms e

theorem calm_eager {n : ℕ} (h : On F K T S) (c : calm F n K T = true) (r : Run S t) :
    Relation.ReflTransGen Eager S t := by
  induction r using Relation.ReflTransGen.head_induction_on generalizing K T n with
  | refl => exact .refl
  | head st _ ih =>
    cases n with
    | zero => cases c
    | succ n =>
      have c : cond (Nat.beq (size (hub F T)) (size T))
        (every (fun p => calm F n p.1 p.2) (next F K T)) false = true := c
      cases e : Nat.beq (size (hub F T)) (size T) with
      | false => rw [e] at c; cases c
      | true =>
        rw [e] at c
        have l := calm_lifts h e
        rcases st with st|⟨_,_,i,f,_⟩
        · obtain ⟨p,m,o⟩ := h.step st
          exact .head (.inr ⟨l,st⟩) (ih o ((every_eq _ _).mp c p m))
        · exact (lifts_iff.mp l i trivial f).elim

end Eval

namespace Calm

open Eval

/-- The cut formula ¬p ∨ q. -/
def A₉ : Formula := disj (lit 0 true) (lit 1 false)

def G₉ : Ctx := [(1,A₉),(4,lit 0 false),(8,lit 1 true)]

/-- Two axioms joined by Mix, with a disjunction of their literals. -/
def T₉ : Tab := [(⟨4,[],0⟩,⟨1,[false],0⟩),(⟨1,[true],0⟩,⟨8,[],0⟩)]

/-- Two axioms joined by the dual conjunction. -/
def y₉ : PT := .and [1] (.ax [0,1] [4] 0) (.ax [5] [1,1] 1)

def H₉ : Ctx := [(2,A₉.dual),(16,lit 0 true),(32,lit 1 false)]

lemma T₉_fits : T₉.table.Fits (fun z => (seqOf G₉ z).getD A₉) (fun k => k.val) (fun _ => 1) where
  leaf := by
    rintro ⟨⟨_|_|_,h⟩,_|_⟩ <;> first | (simp [T₉] at h; done) | skip
    all_goals
      change Spot ((find (code (dec _)) G₉).getD A₉) _ _
      rw [code_dec]
      rfl
  symm := by decide +kernel
  hom := by decide +kernel
  p4 := by decide +kernel
  col := by decide +kernel
  nice := by decide +kernel

lemma T₉_form : ∀ u, seqOf G₉ (T₉.table.loc u).1 =
    some ((seqOf G₉ (T₉.table.loc u).1).getD A₉) := by
  rintro ⟨⟨_|_|_,h⟩,_|_⟩ <;> first | (simp [T₉] at h; done) | skip
  all_goals
    change find (code (dec _)) G₉ = some ((find (code (dec _)) G₉).getD A₉)
    rw [code_dec]
    rfl

def split₉ : Linking (seqOf G₉) := Table.linking T₉_fits T₉_form

lemma split_shows : split₉.Shows T₉.table := Table.linking_shows T₉_fits T₉_form

lemma split_lifts : split₉.Lifts Set.univ :=
  hub_lifts (F:=look G₉) split_shows (forms_spec (by decide +kernel)) (by decide +kernel)

def left₉ : Annals (seqOf G₉) := split₉.proof ⟨(⟨0,by decide⟩ : Fin 2)⟩ split_lifts

lemma left_shows : (ofAnnals left₉).Shows T₉.table :=
  split_shows.iso (ofAnnals_proof split₉ _ split_lifts).symm

lemma y_check : check y₉ = some H₉ := by decide +kernel

lemma y_proves : Perm.Proves y₉ (seqOf H₉) :=
  ⟨(check_spec y_check).1,(check_spec y_check).2.2,flat_incomp (by decide +kernel)⟩

def right₉ : Annals (seqOf H₉) := strongProof y_proves

lemma frame₉ : Compound.Frame (seqOf G₉) (seqOf H₉) (seqOf (remain 1 2 G₉ H₉)) (dec 1) (dec 2)
    A₉ := by
  rw [← residue_eq]
  refine residue_frame (by rw [seqOf_dec]; rfl) (by rw [seqOf_dec]; rfl) fun z u v => ?_
  exact remain_apart (by decide +kernel) z u v

lemma scene₉ : Scene G₉ H₉ frame₉ := ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,by decide +kernel⟩

lemma meets_of {G : Ctx} {P : Annals (seqOf G)} {T : Tab} (s : (ofAnnals P).Shows T.table)
    {c : ℕ} (h : someOf (fun x => Nat.beq x.2.root c) (seats T) = true) : Meets P (dec c) := by
  obtain ⟨x,m,e⟩ := (someOf_eq _ _).mp h
  obtain ⟨u,rfl⟩ := mem_seats.mp m
  obtain ⟨f,_,loc⟩ := s
  refine (ofAnnals_reaches P _).mp ⟨(f u.1,u.2),trivial,?_⟩
  rw [loc]
  exact congrArg dec (beq_iff.mp e)

theorem calm₉ (Z : Annals (seqOf (remain 1 2 G₉ H₉))) :
    Eliminate frame₉ left₉ right₉ Z ↔ EliminateEarly frame₉ left₉ right₉ Z := by
  obtain ⟨_,_,a,b,_,c,d⟩ := scene₉.parts
  have clear := flat_clear (n:=7) a b
  refine ⟨fun h => ?_,EliminateEarly.any⟩
  obtain ⟨t,r,fin,i⟩ := (eliminate_iff clear).mp h
  have o := start_on frame₉ clear left_shows (strong_shows y_proves (check_spec y_check).2.1)
    (cuts_spec c) (forms_spec d)
  exact (eliminateEarly_iff clear).mpr ⟨t,calm_eager (n:=8) o (by decide +kernel) r,fin,i⟩

end Calm

/-- **The condition of `time_unused` is not necessary.** Both inputs use a compound cut formula,
the right one is Mix-free, and the time of collection does not matter. -/
theorem time_used : ∃ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula)
    (f : Compound.Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ), (∀ x s, A ≠ lit x s) ∧
      Compound.Target Γ ∧ Compound.Target Δ ∧ Compound.Target Ω ∧ Meets P i ∧ Meets Q j ∧
        StrongAt Q 0 ∧ ∀ Z, Eliminate f P Q Z ↔ EliminateEarly f P Q Z := by
  have b := (Eval.check_spec Calm.y_check).2.1
  refine ⟨Eval.seqOf Calm.G₉,Eval.seqOf Calm.H₉,Eval.seqOf (Eval.remain 1 2 Calm.G₉ Calm.H₉),_,_,
    Calm.A₉,Calm.frame₉,Calm.left₉,Calm.right₉,fun _ _ h => Formula.noConfusion h,?_,?_,?_,?_,?_,
    Eval.strong_free _ b,Calm.calm₉⟩
  · exact ⟨Eval.flat_incomp (by decide +kernel),Eval.seqOf_finite _⟩
  · exact ⟨Eval.flat_incomp (by decide +kernel),Eval.seqOf_finite _⟩
  · exact ⟨Eval.flat_incomp (by decide +kernel),Eval.seqOf_finite _⟩
  · exact Calm.meets_of Calm.left_shows (by decide +kernel)
  · exact Calm.meets_of (Eval.strong_shows Calm.y_proves b) (by decide +kernel)

end PWS.LKStar.Hughes
