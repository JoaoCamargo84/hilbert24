import ProofsWithoutSyntax.LKStarG13ProcExamples

/-!
# G13 I3: Hughes's procedure for derivations of LK* with ⊤ and ⊥

* `strong_agree`: the inputs are derivations of LK* without Mix, with or without contraction of ⊤.
  At every cut on a literal, ⊤ or ⊥ early collection has exactly the results of G7e. Such a
  derivation has no root ⊥, so the cut formula is a literal.
* `i3`: the answers to the row in one statement, for all Annals proofs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Proc

set_option linter.concreteInstances false

open PWS.LKStar.Units PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Covers Plain unitOK_plain)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq PT URule contractible ctr_seq_ne_none ctr_seq_eq)
open PWS.LKStar.Units.Structural.Compound (Frame Target Reduce WeakReduce falsehood_blank)
open PWS.LKStar.Units.Structural.G13.Dress
open PWS.LKStar.Units.Structural.G13.Whole (Fair)
open PWS.LKStar.G13.Proc (Rule)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {t s : PT} {r : Rule}

section Widen
variable [pol : Policy]

/-- A derivation without contraction of ⊤ is one with it. -/
theorem widen (h : t.WF) : @PT.WF wide t ∧ @PT.concl wide t = t.concl := by
  cases pol with
  | mk w =>
  cases w with
  | true => exact ⟨h,rfl⟩
  | false =>
    let _ : Policy := narrow
    have rule {Γ : ASeq} (r : URule) (x : Addr) (h : r.seq x Γ ≠ none) :
        @URule.seq wide x Γ r = r.seq x Γ := by
      cases r with
      | or₀ | or₁ | or₂ => rfl
      | ctr =>
        obtain ⟨A,a,b,c⟩ := ctr_seq_ne_none h
        have d : @contractible wide A = true := by
          cases A <;> first | rfl | contradiction
        exact (@ctr_seq_eq wide _ _ _ a b d).trans (ctr_seq_eq a b c).symm
    induction t with
    | one | ax => exact ⟨h,rfl⟩
    | un r x p i =>
      obtain ⟨w,c⟩ := i h.1
      have e := rule r x h.2.1
      simp only [PT.WF,PT.concl,c]
      rw [show @URule.seq wide x p.concl r = r.seq x p.concl from e]
      exact ⟨⟨w,h.2⟩,rfl⟩
    | mix p q i j | and _ p q i j =>
      obtain ⟨w,c⟩ := i h.1
      obtain ⟨v,b⟩ := j h.2.1
      simp only [PT.WF,PT.concl,c,b]
      exact ⟨⟨w,v,h.2.2⟩,trivial⟩

/-- A derivation of LK* without Mix, on its graph. -/
lemma strong_facts (h : Perm.Proves t Γ) (m : Wide.mixes t = 0) (x : Wide.Realizes t X) :
    Covers X ∧ JoinOK X ∧ Fair X ∧ (pol.wide = false → UnitOK X) := by
  obtain ⟨c,j,u⟩ := (Structural.Image.strong_image_iff h.2.2 X).mp ⟨t,h,x⟩
  obtain ⟨w,e⟩ := widen h.1
  have b := Wide.strong_balance (Γ:=Γ) ⟨w,e.trans h.2.1,h.2.2⟩ x
  exact ⟨c,j,by unfold Fair; omega,u⟩

/-- **I3 for derivations of LK* without Mix**, with ⊤ contracted (`wide`) or not (`narrow`). At a cut on a
literal, ⊤ or ⊥ the early procedure has exactly the results of G7e, with or without merging. -/
theorem strong_agree (f : Frame Γ Δ Ω i j A) (e : ∃ x s, dress A = .lit x s)
    (ht : Perm.Proves t Γ) (hs : Perm.Proves s Δ) (mt : Wide.mixes t = 0) (ms : Wide.mixes s = 0)
    (x : Wide.Realizes t X) (y : Wide.Realizes s Y) (r : Rule) :
    (∀ Z, Eliminate true r false f X Y Z ↔ Reduce f X Y Z) ∧
    (pol.wide = false → ∀ Z, Eliminate true r true f X Y Z ↔ WeakReduce f X Y Z) ∧
    ∃ n b, A = .lit n b := by
  obtain ⟨cx,jx,fx,ux⟩ := strong_facts ht mt x
  obtain ⟨cy,jy,fy,uy⟩ := strong_facts hs ms y
  have roots {Θ : ASeq} {T : Annals Θ} (h : Covers T) : Structural.Image.FiniteRoots Θ :=
    (Set.finite_range fun x => (T.h x).z).subset fun z a => h z a
  have tx : Target Γ := ⟨ht.2.2,roots cx⟩
  have ty : Target Δ := ⟨hs.2.2,roots cy⟩
  have fin := f.finite tx ty
  have live : Uses X i := cx i (by rw [f.first]; simp)
  refine ⟨(early_fair f e fin tx.inc ty.inc jx jy fx fy).mpr (.inl live),fun w =>
    (early_weak f e fin tx.inc ty.inc jx jy fx fy (ux w) (uy w)).mpr (.inl live),?_⟩
  cases A with
  | lit n b => exact ⟨n,b,rfl⟩
  | top =>
    obtain ⟨v,m⟩ := cy j (by rw [f.second]; simp)
    exact (falsehood_blank f.second Y v m).elim
  | bot =>
    obtain ⟨v,m⟩ := live
    exact (falsehood_blank f.first X v m).elim
  | conj | disj => obtain ⟨_,_,e⟩ := e; cases e

end Widen

/-- The answers to I3, for every rule for constants, with and without merging, and for collection at any
time or first: Hughes's procedure terminates, every cut has a result, every maximal run ends with an
Annals proof, the image of full LK with Mix is kept, and with merging that of LK*W as well. -/
theorem i3 (r : Rule) (thin : Bool) :
    WellFounded (fun t s : Hughes.State => s.Ok ∧ LKStar.G13.Proc.Step r thin s t) ∧
    ∀ {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} (f : Frame Γ Δ Ω i j A) (X : Annals Γ)
      (Y : Annals Δ) (early : Bool),
      (Structural.Image.FiniteRoots Ω → ∃ Z, Eliminate early r thin f X Y Z) ∧
      ∀ Z, Eliminate early r thin f X Y Z → JoinOK X → JoinOK Y →
        JoinOK Z ∧ (thin = true → UnitOK Z) := by
  refine ⟨LKStar.G13.Proc.terminates r thin,fun f X Y early =>
    ⟨fun fin => total early r thin f fin X Y,fun Z h x y => ⟨keeps_full x y h,fun e => ?_⟩⟩⟩
  subst e; exact (keeps_weak x y h).2

end PWS.LKStar.Units.Structural.G13.Proc
