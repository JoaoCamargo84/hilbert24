import ProofsWithoutSyntax.LKStarOpaque
import ProofsWithoutSyntax.LKStarMcKinleyFigure

/-!
# Two pairs outside the image

Hughes's ten-token proof fails the test of G6 at its third root only. Cut on the first root, it
fails in the context. Cut on the third root, it fails inside the cut formula. The other input is
an identity.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend.Pairs

open PWS.LKStar.Formula Hughes Hughes.Linking Hughes.Figure
open Image (Annals JoinOK)
open Compound (Frame Target Reduce)
open Perm (Addr ASeq axOp)
open Hughes.Every

variable {A : Formula} {i : Addr}

/-- Only the third root fails. -/
theorem fails_once : ¬ Passes proof [2] ∧ ∀ z, z ≠ [2] → Passes proof z := by
  have iso := (ofAnnals_proof _ ⟨(0 : Fin 5)⟩ lifts).symm
  have good (z : Addr) (n : z ≠ [2]) : Passes proof z := by
    cases m : goal z with
    | none => exact passes_free _ m
    | some A =>
      refine (passes_iff proof m).mpr (TightAt.iso iso ?_)
      intro x y w q _ _ _ r
      have key : ∀ x y : Token (Fin 5), (table.loc x).1 ≠ [2] →
          (table.loc x).1 = (table.loc y).1 →
            meet (form (table.loc x).1) (table.loc x).2 (table.loc y).2 = true →
              table.adj x y = true := by decide +kernel
      have r' := (raw_at (at_goal x)).mp r
      have e : (table.loc x).1 = (table.loc y).1 := r'.1
      have ly := fits.leaf y
      rw [← e] at ly
      exact key x y (fun h => n (q.symm.trans h)) e ((meet_iff ⟨_,fits.leaf x⟩ ⟨_,ly⟩).mp r'.2)
  refine ⟨fun h => fails fun z => ?_,good⟩
  by_cases e : z = [2]
  · exact e ▸ h
  · exact good z e

/-! ## The second input -/

lemma apart : Perm.Indep [5] [6] := ⟨by decide,by decide⟩

/-- The identity on A.dual, at two new addresses. -/
def mirror (A : Formula) : ASeq := axOp [5] [6] A.dual A.dual.dual

lemma mirror_proves (A : Formula) : Perm.Proves (copycat [5] [6] A.dual) (mirror A) :=
  let ⟨w,c,_⟩ := copycat_net A.dual apart
  ⟨w,c,axOp_incomp apart⟩

lemma mirror_target (A : Formula) : Target (mirror A) :=
  ⟨axOp_incomp apart,(Set.toFinite {[5],[6]}).subset fun _ h => axOp_live h⟩

def identity (A : Formula) : Annals (mirror A) := Image.strongProof (mirror_proves A)

lemma identity_joinOK (A : Formula) : JoinOK (identity A) :=
  ((Image.strong_image_iff (mirror_target A).inc _).mp ⟨_,mirror_proves A,Image.iso_refl _⟩).2

/-- The conclusion: the root i is exchanged for a copy at a new address. -/
def after (i : Addr) (A : Formula) : ASeq :=
  fun z => if z = i then none else if z = [6] then some A.dual.dual else goal z

lemma goal_live {z : Addr} (h : goal z ≠ none) : z = [0] ∨ z = [1] ∨ z = [2] := by
  by_contra n
  exact h (ite_eq_right n)

lemma frame (h : goal i = some A) : Frame goal (mirror A) (after i A) i [5] A := by
  have ni : i ≠ [6] := by
    rintro rfl
    rcases goal_live (z:=[6]) (by rw [h]; simp) with e|e|e <;> cases e
  refine ⟨h,rfl,?_,?_,?_,?_⟩
  · intro z n k
    have : z ≠ [6] := by
      rintro rfl
      rcases goal_live k with e|e|e <;> cases e
    simp [after,n,this]
  · intro z n k
    rcases axOp_live k with rfl|rfl
    · exact (n rfl).elim
    · simp only [after,ni.symm,ite_false,ite_true]
      rfl
  · intro z _ k n l
    rcases axOp_live l with rfl|rfl
    · exact n rfl
    · rcases goal_live k with e|e|e <;> cases e
  · intro z k
    by_cases e : z = i
    · exact (k (ite_eq_left e)).elim
    by_cases s : z = [6]
    · subst s
      exact .inr ⟨by decide,by simp [mirror,axOp]⟩
    · exact .inl ⟨e,by simpa [after,e,s] using k⟩

lemma after_incomp (i : Addr) (A : Formula) : Perm.Incomp (after i A) := by
  refine incomp_singles fun z h => ?_
  unfold after at h
  split_ifs at h with a b
  · exact (h rfl).elim
  · exact ⟨_,b⟩
  · rcases goal_live h with e|e|e <;> exact ⟨_,e⟩

/-- A pair that fails only in the context. `Reduce` has no result. The test at the cut roots
holds, so the reduction that does not inspect the context has one, and so does the total one. -/
theorem context_pair : ∃ (A : Formula) (f : Frame goal (mirror A) (after [0] A) [0] [5] A),
    (∀ a s, A ≠ lit a s) ∧ Target goal ∧ Target (mirror A) ∧ Perm.Incomp (after [0] A) ∧
      ¬ JoinOK proof ∧ JoinOK (identity A) ∧ (∀ z, ¬ Passes proof z ↔ z = [2]) ∧
        (¬ ∃ Z, Reduce f proof (identity A) Z) ∧ (∃ Z, Opaque.Shallow f proof (identity A) Z) ∧
          (∃ Z, Cut f proof (identity A) Z) ∧ ∃ Z, Eliminate f proof (identity A) Z := by
  have h : goal [0] = some (conj (lit 0 true) (lit 0 true)) := rfl
  have ne : ∀ a s, conj (lit 0 true) (lit 0 true) ≠ lit a s := by intro _ _ e; cases e
  have t := mirror_target (conj (lit 0 true) (lit 0 true))
  refine ⟨_,frame h,ne,target,t,after_incomp _ _,fails,identity_joinOK _,?_,?_,?_,?_,?_⟩
  · intro z
    refine ⟨fun k => ?_,fun e => e ▸ fails_once.1⟩
    by_contra n
    exact k (fails_once.2 z n)
  · exact fun k => fails ((reduce_defined ne (frame h) target t (after_incomp _ _)).mp k).1
  · exact (Opaque.shallow_defined ne (frame h) target t (after_incomp _ _) _ _).mpr
      ⟨fails_once.2 _ (by decide),identity_joinOK _ _⟩
  · exact cut_total (frame h) target t (after_incomp _ _) _ _
  · exact eliminate_total (frame h) ((frame h).finite target t) _ _

/-- A pair that fails inside the cut formula. Neither `Reduce` nor the reduction that does not
inspect the context has a result. The total relation has one. -/
theorem port_pair : ∃ (A : Formula) (f : Frame goal (mirror A) (after [2] A) [2] [5] A),
    (∀ a s, A ≠ lit a s) ∧ Target goal ∧ Target (mirror A) ∧ Perm.Incomp (after [2] A) ∧
      ¬ JoinOK proof ∧ JoinOK (identity A) ∧ ¬ Passes proof [2] ∧
        (¬ ∃ Z, Reduce f proof (identity A) Z) ∧ (¬ ∃ Z, Opaque.Shallow f proof (identity A) Z) ∧
          (∃ Z, Cut f proof (identity A) Z) ∧ ∃ Z, Eliminate f proof (identity A) Z := by
  have h : goal [2] = some (form [2]) := by decide +kernel
  have ne : ∀ a s, form [2] ≠ lit a s := by intro _ _ e; cases e
  have t := mirror_target (form [2])
  refine ⟨_,frame h,ne,target,t,after_incomp _ _,fails,identity_joinOK _,fails_once.1,?_,?_,?_,?_⟩
  · exact fun k => fails ((reduce_defined ne (frame h) target t (after_incomp _ _)).mp k).1
  · exact fun k => fails_once.1
      ((Opaque.shallow_defined ne (frame h) target t (after_incomp _ _) _ _).mp k).1
  · exact cut_total (frame h) target t (after_incomp _ _) _ _
  · exact eliminate_total (frame h) ((frame h).finite target t) _ _

/-! ## The candidates from G8h -/

/-- Neither of these relations agrees with `Reduce` on pairs that pass the test, at any formula
with a connective: Hughes's procedure with garbage collected at any time, and before every
step. -/
theorem hughes_refuted (h : ∀ a s, A ≠ lit a s) : ∃ (Γ Δ Ω : ASeq) (i j : Addr)
    (f : Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ), Target Γ ∧ Target Δ ∧ Target Ω ∧
      JoinOK P ∧ JoinOK Q ∧ (∃ Z, Eliminate f P Q Z ∧ ¬ Reduce f P Q Z) ∧
        (∃ Z, EliminateEarly f P Q Z ∧ ¬ Reduce f P Q Z) ∧
          ∃ Z, Reduce f P Q Z ∧ ¬ Eliminate f P Q Z := by
  obtain ⟨Γ,Δ,Ω,i,j,f,P,Q,a,b,c,p,q,_,_,no⟩ := compound_apart h
  have x := ((Image.strong_image_iff a.inc P).mp (by
    obtain ⟨t,h,_,e⟩ := p; exact ⟨t,h,e⟩)).2
  have y := ((Image.strong_image_iff b.inc Q).mp (by
    obtain ⟨t,h,_,e⟩ := q; exact ⟨t,h,e⟩)).2
  obtain ⟨Z,k⟩ := eliminate_total f c.fin P Q
  obtain ⟨W,l⟩ := eliminateEarly_total f c.fin P Q
  obtain ⟨V,m⟩ := Compound.reduce_total f a b c.inc x y
  exact ⟨Γ,Δ,Ω,i,j,f,P,Q,a,b,c,x,y,⟨Z,k,fun r => no ⟨Z,k,r⟩⟩,⟨W,l,fun r => no ⟨W,l.any,r⟩⟩,
    V,m,fun r => no ⟨V,r,m⟩⟩

end PWS.LKStar.Mend.Pairs
