import ProofsWithoutSyntax.LKStarAgreementRepair

/-!
# Two orders of repairs on one proof

Hughes's ten-token proof fails the test at its third root. Two of them side by side, with a
common context, have two failing roots. Repairing them in the two possible orders gives two
proofs in the domain of G8b that are not isomorphic.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend.Pairs

open PWS.LKStar.Formula Hughes Hughes.Linking Hughes.Figure
open Image (Annals JoinOK)
open Compound (Target)
open Perm (Addr ASeq)

/-- Two copies of the third formula. -/
def double : ASeq :=
  fun z => if z = [0] ∨ z = [1] ∨ z = [2] ∨ z = [3] then some (form z) else none

/-- Move the third root to the fourth one. -/
def shift (b : Bool) (l : Loc) : Loc := if l.1 = [2] ∧ b = true then ([3],l.2) else l

def half (b : Bool) : Table (Fin 5) := ⟨fun u => shift b (table.loc u),table.adj⟩

lemma fits_half (b : Bool) : (half b).Fits form (fun k => if k.val < 2 then 0 else 1)
    (fun k => if k = 0 then 2 else if k = 1 then 1 else 0) where
  leaf := by
    rintro ⟨⟨_|_|_|_|_|k,l⟩,_|_⟩ <;> cases b
    all_goals first | rfl | exact absurd l (by omega)
  symm := by cases b <;> decide +kernel
  hom := by cases b <;> decide +kernel
  p4 := by cases b <;> decide +kernel
  col := by cases b <;> decide +kernel
  nice := by cases b <;> decide +kernel

lemma at_double (b : Bool) : ∀ u, double ((half b).loc u).1 = some (form ((half b).loc u).1) := by
  cases b <;> decide +kernel

lemma forms_double : Forms double form := by
  intro z B h
  unfold double at h
  split_ifs at h
  exact (Option.some.inj h).symm

lemma live_half (b : Bool) : ∀ k, ¬ (half b).Bad form (fun _ => True) k := by
  cases b <;> decide +kernel

/-- The proof, with its third formula at [2] or at [3]. -/
def side (b : Bool) : Linking double := Table.linking (fits_half b) (at_double b)

lemma side_lifts (b : Bool) : (side b).Lifts Set.univ :=
  (Table.linking_shows (fits_half b) (at_double b)).lifts forms_double (live_half b)

lemma double_live {z : Addr} (h : double z ≠ none) : z = [0] ∨ z = [1] ∨ z = [2] ∨ z = [3] := by
  by_contra n
  exact h (ite_eq_right n)

lemma double_target : Target double :=
  ⟨Examples.incomp_digits fun z h => by rcases double_live h with e|e|e|e <;> exact ⟨_,e⟩,
    (Set.toFinite {[0],[1],[2],[3]}).subset fun _ h => double_live h⟩

lemma side_away (b : Bool) : Away (side b) (cond b [2] [3]) := by
  have : ∀ u : Token (Fin 5), ((half b).loc u).1 ≠ cond b [2] [3] := by
    cases b <;> decide +kernel
  exact this

lemma side_fails (b : Bool) : ¬ TightAt (side b) (cond b [3] [2]) := by
  intro t
  have a := t (x:=((2 : Fin 5),false)) (y:=((0 : Fin 5),false)) (w:=((4 : Fin 5),false))
    (show ((half b).loc ((2 : Fin 5),false)).1 = _ by cases b <;> decide +kernel)
    (show table.adj (2,false) (4,false) = true by decide +kernel)
    (show table.adj (4,false) (0,false) = true by decide +kernel)
    (by cases b <;> exact inside_part (by decide))
    ((raw_at (at_double b (2,false))).mpr ⟨by cases b <;> decide +kernel,
      (meet_iff ⟨_,(fits_half b).leaf (2,false)⟩ (by
        have := (fits_half b).leaf (0,false)
        cases b <;> exact ⟨_,this⟩)).mpr (by cases b <;> decide +kernel)⟩)
  have : table.adj (2,false) (0,false) = false := by decide +kernel
  exact absurd (show table.adj (2,false) (0,false) = true from a) (by rw [this]; simp)

/-- Every link has an end at one of the two large formulas. -/
lemma pinned (W : Linking double) (k : W.ι) :
    ∃ s, (W.loc (k,s)).1 = [2] ∨ (W.loc (k,s)).1 = [3] := by
  by_contra n
  push Not at n
  have key : (W.loc (k,false)).1 = [0] ∨ (W.loc (k,false)).1 = [1] := by
    obtain ⟨F,e,_⟩ := W.leaf (k,false)
    rcases double_live (z:=(W.loc (k,false)).1) (by rw [e]; simp) with h|h|h|h
    · exact .inl h
    · exact .inr h
    · exact ((n false).1 h).elim
    · exact ((n false).2 h).elim
  obtain ⟨F,e,t⟩ := W.leaf (k,false)
  rcases key with h|h
  · rw [h] at e
    cases e
    obtain ⟨b,q,_,t⟩ := spot_conj.mp t
    cases b <;> cases q <;> simp [Spot,Graph.litLabel] at t
  · rw [h] at e
    cases e
    generalize (W.loc (k,false)).2 = q at t
    change Spot (lit 1 true) q _ at t
    cases q <;> simp [Spot,Graph.litLabel] at t

lemma both_lift : ((side false).mix (side true)).Lifts Set.univ := by
  have := mix_lifts.mpr ⟨side_lifts false,side_lifts true⟩
  have e : both (X:=side false) (Y:=side true) Set.univ Set.univ = Set.univ := by
    ext i; rcases i with i|i <;> exact Iff.rfl
  rwa [e] at this

/-- The two copies side by side. -/
def beside : Annals double :=
  ((side false).mix (side true)).proof ⟨.inl (0 : Fin 5)⟩ both_lift

/-- The two common roots pass the test. -/
lemma side_good (b : Bool) {z : Addr} (n : z = [0] ∨ z = [1]) : TightAt (side b) z := by
  intro x y w q _ _ _ r
  have key : ∀ x y : Token (Fin 5), ((half b).loc x).1 = [0] ∨ ((half b).loc x).1 = [1] →
      ((half b).loc x).1 = ((half b).loc y).1 →
        meet (form ((half b).loc x).1) ((half b).loc x).2 ((half b).loc y).2 = true →
          table.adj x y = true := by cases b <;> decide +kernel
  have r' := (raw_at (at_double b x)).mp r
  have e : ((half b).loc x).1 = ((half b).loc y).1 := r'.1
  have ly := (fits_half b).leaf y
  rw [← e] at ly
  exact key x y (n.imp q.trans q.trans) e
    ((meet_iff ⟨_,(fits_half b).leaf x⟩ ⟨_,ly⟩).mp r'.2)

/-- Without edges between them, both sides can be tested separately. -/
lemma mix_tight {Γ : ASeq} {X Y : Linking Γ} {z : Addr} (a : TightAt X z) (b : TightAt Y z) :
    TightAt (X.mix Y) z := by
  rintro ⟨x|x,s⟩ ⟨y|y,t⟩ ⟨w|w,r⟩ q c d i o
  · exact a (x:=(x,s)) (y:=(y,t)) (w:=(w,r)) q c d i o
  · exact c.1.elim
  · exact d.1.elim
  · exact c.1.elim
  · exact c.1.elim
  · exact d.1.elim
  · exact c.1.elim
  · exact b (x:=(x,s)) (y:=(y,t)) (w:=(w,r)) q c d i o

lemma beside_good {z : Addr} (h : z ≠ [2] ∧ z ≠ [3]) : Passes beside z := by
  cases m : double z with
  | none => exact passes_free _ m
  | some F =>
    have n : z = [0] ∨ z = [1] := by
      rcases double_live (z:=z) (by rw [m]; simp) with e|e|e|e
      · exact .inl e
      · exact .inr e
      · exact (h.1 e).elim
      · exact (h.2 e).elim
    exact (passes_iff _ m).mpr
      ((mix_tight (side_good false n) (side_good true n)).iso (ofAnnals_proof _ _ both_lift).symm)

/-- Two orders of repairs give two proofs in the domain of G8b that are not isomorphic. -/
theorem order_matters : ∃ P₁ P₂ Q₁ Q₂, Repair beside [2] P₁ ∧ Repair P₁ [3] P₂ ∧
    Repair beside [3] Q₁ ∧ Repair Q₁ [2] Q₂ ∧ JoinOK P₂ ∧ JoinOK Q₂ ∧
      ¬ P₂.toData.Iso Q₂.toData ∧ ¬ Full (ofAnnals Q₂) [3] := by
  obtain ⟨P₁,P₂,Q₁,Q₂,a,b,c,d,n,f⟩ := orders_differ double_target.inc rfl rfl (by decide)
    (side_lifts false) (side_lifts true) ⟨(0 : Fin 5)⟩ (side_away false) (side_away true)
      (side_fails false) (side_fails true) pinned (ofAnnals_proof _ _ both_lift)
  refine ⟨P₁,P₂,Q₁,Q₂,a,b,c,d,fun z => ?_,fun z => ?_,n,f⟩
  · by_cases e₂ : z = [2]
    · exact e₂ ▸ b.passes.2 _ a.passes.1
    by_cases e₃ : z = [3]
    · exact e₃ ▸ b.passes.1
    exact b.passes.2 _ (a.passes.2 _ (beside_good ⟨e₂,e₃⟩))
  · by_cases e₂ : z = [2]
    · exact e₂ ▸ d.passes.1
    by_cases e₃ : z = [3]
    · exact e₃ ▸ d.passes.2 _ c.passes.1
    exact d.passes.2 _ (c.passes.2 _ (beside_good ⟨e₂,e₃⟩))

/-- Rebuilding a root can change a proof although every root passes the test. So the condition
of `Repair` cannot be dropped. -/
theorem good_root_changes : ∃ (Q : Annals double) (A : Formula) (m : double [3] = some A)
    (r : Room double [3]), JoinOK Q ∧ ¬ (invert A [3] m r (ofAnnals Q)).core.Iso (ofAnnals Q) := by
  obtain ⟨_,_,_,Q,_,_,_,_,_,j,_,f⟩ := order_matters
  exact ⟨Q,_,rfl,room_of_incomp double_target.inc (by decide),j,rebuild_changes rfl _ f⟩

end PWS.LKStar.Mend.Pairs
