import ProofsWithoutSyntax.LKStarG13WholeExamples
import ProofsWithoutSyntax.LKStarUnitETreeStrong

/-!
# G13 I2: cuts of derivations without weakening

`strict_full` and `strict_weakly` say it for derivations: a cut of two derivations without default
rules has a derivation without default rules for every result, and no Mix arises. The first is for
full LK, whose core contracts ⊤, the second for LK* with units and the relation of LK*W. `passes`,
`hollow_only`, `slices` and `wasted` are small positive and negative examples of the graph test.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Whole

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt PT URule)
open PWS.LKStar.Units.Structural.Wide (Enumerates truth atom)
open PWS.LKStar.Units.Structural.Compound.Cell
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Covers)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {t s : PT}

lemma covers_finite (h : Covers X) : Structural.Image.FiniteRoots Γ :=
  (Set.finite_range fun x => (X.h x).z).subset fun z a => h z a

/-- The strict fragment of full LK, by derivations of its core. -/
theorem strict_full (f : Frame Γ Δ Ω i j A) (tz : Target Ω) (ht : @Perm.Proves wide t Γ)
    (hs : @Perm.Proves wide s Δ) (pt : Proper Never t) (ps : Proper Never s)
    (x : Wide.Realizes t X) (y : Wide.Realizes s Y) (r : Reduce f X Y Z) :
    ∃ u, @Perm.Proves wide u Ω ∧ Proper Never u ∧ Wide.Realizes u Z ∧
      (Wide.mixes t = 0 → Wide.mixes s = 0 → Wide.mixes u = 0) := by
  let _ : Policy := wide
  have cx := (Wide.strong_image_iff ht.2.2 X).mp ⟨t,ht,x⟩
  have cy := (Wide.strong_image_iff hs.2.2 Y).mp ⟨s,hs,y⟩
  have crit {Θ : ASeq} {W : Annals Θ} (h : JoinOK W) : Structural.Image.Criterion W :=
    ⟨h,nofun⟩
  have ux := ((strict_iff ht.2.2 X).mpr ⟨t,ht,pt,x⟩).2
  have uy := ((strict_iff hs.2.2 Y).mpr ⟨s,hs,ps,y⟩).2
  have tx : Target Γ := ⟨ht.2.2,covers_finite cx.1⟩
  have ty : Target Δ := ⟨hs.2.2,covers_finite cy.1⟩
  obtain ⟨jz,uz⟩ := strict_cut f tx ty tz.inc cx.2 cy.2 ux uy r
  obtain ⟨u,hu,pu,z⟩ := (strict_iff tz.inc Z).mp ⟨crit jz,uz⟩
  refine ⟨u,hu,pu,z,fun a b => ?_⟩
  have fx := Wide.strong_balance ht x
  have fy := Wide.strong_balance hs y
  have fz := Wide.strong_balance hu z
  have g := strict_fair f tx ty tz.inc cx.2 cy.2 ux uy (by unfold Fair; omega)
    (by unfold Fair; omega) r
  unfold Fair at g
  omega

/-- The strict fragment of LK* with units, whose results collapse the twins. -/
theorem strict_weakly (f : Frame Γ Δ Ω i j A) (tz : Target Ω) (ht : @Perm.Proves narrow t Γ)
    (hs : @Perm.Proves narrow s Δ) (pt : Proper Never t) (ps : Proper Never s)
    (x : Wide.Realizes t X) (y : Wide.Realizes s Y) (r : WeakReduce f X Y Z) :
    ∃ u, @Perm.Proves narrow u Ω ∧ Proper Never u ∧ Wide.Realizes u Z := by
  let _ : Policy := narrow
  obtain ⟨cx,ux⟩ := (strict_iff ht.2.2 X).mpr ⟨t,ht,pt,x⟩
  obtain ⟨cy,uy⟩ := (strict_iff hs.2.2 Y).mpr ⟨s,hs,ps,y⟩
  have tx : Target Γ := ⟨ht.2.2,covers_finite (unused_covers ux)⟩
  have ty : Target Δ := ⟨hs.2.2,covers_finite (unused_covers uy)⟩
  obtain ⟨jz,uz,_⟩ := strict_weak f tx ty tz cx.1 cy.1 ux uy r
  obtain ⟨U,_,c⟩ := r
  obtain ⟨u,hu,pu,z⟩ := (strict_iff tz.inc Z).mp
    ⟨⟨jz,fun _ => (Units.Image.unitOK_plain jz).mpr c.2⟩,uz⟩
  exact ⟨u,hu,pu,z⟩

/-! ## Examples of the test -/

section Tests
variable {l : List (Addr × Formula)} {r : Rows}

/-- A row of trees over a finite sequent has a proof, on which the test reads the row. -/
lemma sample (inc : ∀ y ∈ l.map Prod.fst, ∀ z ∈ l.map Prod.fst, y <:+ z → y = z)
    (n : (l.map Prod.fst).Nodup) (fit : FitsAt (seqOf l) (l.map Prod.fst) r) (s : Sound r) :
    ∃ X : Annals (seqOf l), JoinOK X ∧ ∀ H, Unused H X ↔ ∀ c ∈ r, Filled H c := by
  obtain ⟨X,v,j⟩ := realize (seqOf_target inc).inc (seqOf_enum n) fit s
  exact ⟨X,j,fun H => view_unused v (seqOf_target inc).inc (seqOf_enum n) s⟩

/-- ⊢ p, ¬p has no unused part. -/
theorem passes : ∃ X : Annals (seqOf [([1],P),([2],P')]), JoinOK X ∧ Unused Never X := by
  obtain ⟨X,j,u⟩ := sample (l:=[([1],P),([2],P')]) (r:=[hit (atom 0 false 0),hit (atom 0 true 0)])
    (by decide) (by decide) (by unfold FitsAt; rfl) (Sound.ax 0 0)
  exact ⟨X,j,(u _).mpr (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨trivial,trivial⟩)⟩

/-- In ⊢ ⊤ ∨ ⊥ the unused part is hollow. -/
theorem hollow_only : ∃ X : Annals (seqOf [([1],.disj .top .bot)]),
    JoinOK X ∧ Unused Hollow X ∧ ¬ Unused Never X := by
  obtain ⟨X,j,u⟩ := sample (l:=[([1],.disj .top .bot)]) (r:=[Compound.par (hit (truth 0)) (gap .bot)])
    (by decide) (by decide) (by unfold FitsAt; rfl)
    (Sound.closePar (((Sound.one 0).gap .bot).perm (.swap ..)))
  refine ⟨X,j,(u _).mpr ?_,fun h => ?_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨trivial,trivial⟩
  · exact ((u _).mp h _ (List.mem_singleton_self _)).2

/-- In ⊢ ⊤ ∨ q the unused part is not hollow. -/
theorem wasted : ∃ X : Annals (seqOf [([1],.disj .top Q)]),
    JoinOK X ∧ ¬ Unused Hollow X := by
  obtain ⟨X,j,u⟩ := sample (l:=[([1],.disj .top Q)]) (r:=[Compound.par (hit (truth 0)) (gap Q)])
    (by decide) (by decide) (by unfold FitsAt; rfl)
    (Sound.closePar (((Sound.one 0).gap Q).perm (.swap ..)))
  exact ⟨X,j,fun h => ((u _).mp h _ (List.mem_singleton_self _)).2⟩

/-- Both sides of ⊤ ∨ q are hit, but in different copies of (⊤ ∨ q) ∧ ⊤. The test looks at each
component, so it fails. -/
theorem slices : ∃ X : Annals (seqOf [([1],.conj (.disj .top Q) .top),([2],Q')]),
    JoinOK X ∧ ¬ Unused Hollow X := by
  let a : Slot := hit (Perm.andVal ⟨.disj .top Q,(.left (truth 0).2 : Tree ℕ (.disj .top Q))⟩ (truth 1))
  let c : Slot := hit (Perm.andVal ⟨.disj .top Q,(.right (atom 1 false 2).2 : Tree ℕ (.disj .top Q))⟩
    (truth 3))
  let d : Slot := hit ⟨.conj (.disj .top Q) .top,Atomic.glue (.conj (.disj .top Q) .top)
    (Perm.andVal ⟨.disj .top Q,(.left (truth 0).2 : Tree ℕ (.disj .top Q))⟩ (truth 1)).2
    (Perm.andVal ⟨.disj .top Q,(.right (atom 1 false 2).2 : Tree ℕ (.disj .top Q))⟩ (truth 3)).2⟩
  have sa : Sound [a] := (Sound.closePar (((Sound.one 0).gap Q).perm (.swap ..))).tensor
    (l:=[]) (m:=[]) (Sound.one 1) (by
      simp [Multiset.disjoint_left,ends,Wide.bag,live,Cell.val])
  have sc : Sound [c,hit (atom 1 true 2)] :=
    (Sound.closePar ((Sound.ax 1 2).gap .top)).tensor (l:=[hit (atom 1 true 2)]) (m:=[])
      (Sound.one 3) (by
        simp [Multiset.disjoint_left,ends,Wide.bag,live,Cell.val])
  have sd : Sound [d,hit (atom 1 true 2)] := Sound.add (x:=a) (y:=c)
    (sa.mix sc (by
      have e : Perm.Val.toks ⟨.disj .top Q,(.left (truth 0).2 : Tree ℕ (.disj .top Q))⟩ =
        ({(0,false)} : Multiset (Token ℕ)) := Wide.toks_truth 0
      have g : Perm.Val.toks ⟨.disj .top Q,(.right (atom 1 false 2).2 : Tree ℕ (.disj .top Q))⟩ =
        ({(2,false)} : Multiset (Token ℕ)) := Wide.toks_atom 1 false 2
      simp [Multiset.disjoint_left,ends,Wide.bag,live,Cell.val,a,c,e,g])) (.plus _ _ _)
  obtain ⟨X,j,u⟩ := sample (l:=[([1],.conj (.disj .top Q) .top),([2],Q')])
    (r:=[d,hit (atom 1 true 2)]) (by decide) (by decide) (by unfold FitsAt; rfl) sd
  refine ⟨X,j,fun h => ?_⟩
  have k := (u _).mp h d (List.mem_cons_self ..)
  exact (k ((.left (truth 0).2 : Tree ℕ (.disj .top Q)),(truth 1).2)
    (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)))).1.2

end Tests

end PWS.LKStar.Units.Structural.G13.Whole
