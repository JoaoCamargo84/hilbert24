import ProofsWithoutSyntax.LKStarG11CutDouble

/-!
# Two examples with a part next to an identity

A repair at a root that passes would change some proofs, for every conjunction. A cut on any
formula keeps a copy of the ten-token proof beside its cut root, so all results of Hughes's
procedure fail the test of G6.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq axOp)
open Image (Annals JoinOK iso_refl)
open Compound (Frame Target)
open Hughes.Every

variable {A B : Formula} {z : Addr}

/-- The identity on A.dual at the roots [a] and [b]. -/
def twin (A : Formula) (a b : ℕ) : ASeq := axOp [a] [b] A.dual A.dual.dual

section Twin

variable {a b : ℕ}

lemma twin_apart (n : a ≠ b) : Perm.Indep [a] [b] := by
  constructor <;> intro h <;> have := h.eq_of_length rfl <;> simp_all

lemma twin_proves (A : Formula) (n : a ≠ b) :
    Perm.Proves (copycat [a] [b] A.dual) (twin A a b) :=
  let ⟨w,c,_⟩ := copycat_net A.dual (twin_apart n)
  ⟨w,c,axOp_incomp (twin_apart n)⟩

lemma twin_target (A : Formula) (n : a ≠ b) : Target (twin A a b) :=
  ⟨axOp_incomp (twin_apart n),(Set.toFinite {[a],[b]}).subset fun _ h => axOp_live h⟩

def same (A : Formula) (n : a ≠ b) : Annals (twin A a b) := Image.strongProof (twin_proves A n)

lemma same_ok (A : Formula) (n : a ≠ b) : JoinOK (same A n) ∧ Image.Covers (same A n) := by
  have := (Image.strong_image_iff (twin_target A n).inc _).mp ⟨_,twin_proves A n,iso_refl _⟩
  exact ⟨this.2,this.1⟩

lemma same_tight (A : Formula) (n : a ≠ b) : TightAt (ofAnnals (same A n)) z := by
  cases m : twin A a b z with
  | none =>
    intro x _ _ q _ _ _ _
    exact (((ofAnnals (same A n)).leaf x).live (by rw [q]; exact m)).elim
  | some F => exact (passes_iff _ m).mp ((same_ok A n).1 z)

end Twin

/-! ## A repair at a root that passes -/

/-- Two identities with four roots. -/
def pairs (A : Formula) (z : Addr) : Option Formula :=
  if z = [0] ∨ z = [1] then twin A 0 1 z else twin (lit 0 true) 2 3 z

lemma pairs_left (z) (h : twin A 0 1 z ≠ none) : pairs A (id z) = twin A 0 1 z := by
  rcases axOp_live h with rfl|rfl <;> rfl

lemma pairs_right (z) (h : twin (lit 0 true) 2 3 z ≠ none) :
    pairs A (id z) = twin (lit 0 true) 2 3 z := by
  rcases axOp_live h with rfl|rfl <;> rfl

lemma pairs_target : Target (pairs A) := by
  have key {z} (h : pairs A z ≠ none) : z = [0] ∨ z = [1] ∨ z = [2] ∨ z = [3] := by
    unfold pairs at h
    split_ifs at h with k
    · tauto
    · rcases axOp_live h with e|e <;> tauto
  exact ⟨Examples.incomp_digits fun z h => by
    rcases key h with e|e|e|e <;> exact ⟨_,e⟩,
    (Set.toFinite {[0],[1],[2],[3]}).subset fun _ h => key h⟩

/-- **The condition in `Repair` is needed.** For every conjunction there is a proof that passes
the test everywhere, and rebuilding the conjunction changes it. -/
theorem good_root_changes (A B : Formula) : ∃ (Γ : ASeq) (P : Annals Γ) (c : Addr)
    (e : Γ c = some (conj A B)) (r : Room Γ c), Target Γ ∧ JoinOK P ∧
      (∃ P' : Annals Γ, (ofAnnals P').Iso (invert (conj A B) c e r (ofAnnals P)).core) ∧
        ∀ P' : Annals Γ, (ofAnnals P').Iso (invert (conj A B) c e r (ofAnnals P)).core →
          ¬ P.toData.Iso P'.toData := by
  let D := (conj A B).dual
  have dd : D.dual = conj A B := dual_dual _
  let X := place (ofAnnals (same (conj A B) zero_ne_one)) Function.injective_id
    (pairs_left (A:=conj A B))
  let Y := place (ofAnnals (same (lit 0 true) (show 2 ≠ 3 by decide))) Function.injective_id
    (pairs_right (A:=conj A B))
  have x : X.Lifts Set.univ := place_lifts _ _ (ofAnnals_lifts _)
  have y : Y.Lifts Set.univ := place_lifts _ _ (ofAnnals_lifts _)
  have nx : Nonempty X.ι := ⟨⟨(ofAnnals_lax (same (conj A B) zero_ne_one)).some,trivial⟩⟩
  have ny : Nonempty Y.ι :=
    ⟨⟨(ofAnnals_lax (same (lit 0 true) (show 2 ≠ 3 by decide))).some,trivial⟩⟩
  have e : pairs (conj A B) [1] = some (conj A B) := (congrArg some dd :)
  have r : Room (pairs (conj A B)) [1] := room_of_incomp pairs_target.inc (by rw [e]; simp)
  let P := beside X Y nx x y
  have off (u : Token Y.ι) : (Y.loc u).1 ≠ [1] :=
    place_away _ _ (fun w h => by rcases axOp_live h with rfl|rfl <;> decide) u
  obtain ⟨g,k⟩ : ∃ g, Island Y (ofAnnals P) g := beside_right
  refine ⟨_,P,[1],e,r,pairs_target,?_,?_,fun P' i => ?_⟩
  · exact (joinOK_iff P).mpr fun z =>
      beside_passes ((place_tight (z:=z) _ _).mpr (same_tight _ _))
        ((place_tight (z:=z) _ _).mpr (same_tight _ _))
  · exact ⟨_,ofAnnals_result _ (invert_lax e r (ofAnnals_lax P))⟩
  · exact repair_changes e r ⟨g ny.some,island_spare k off _⟩ i

/-! ## Hughes's procedure on inputs that fail -/

/-- The target of the ten-token proof with an identity beside it. -/
def wide (A : Formula) (z : Addr) : Option Formula :=
  if z = [5] ∨ z = [6] then twin A 5 6 z else Figure.goal z

lemma wide_left (z) (h : Figure.goal z ≠ none) : wide A (id z) = Figure.goal z := by
  rcases Pairs.goal_live h with rfl|rfl|rfl <;> rfl

lemma wide_right (z) (h : twin A 5 6 z ≠ none) : wide A (id z) = twin A 5 6 z := by
  rcases axOp_live h with rfl|rfl <;> rfl

lemma wide_live (h : wide A z ≠ none) : z = [5] ∨ z = [6] ∨ Figure.goal z ≠ none := by
  unfold wide at h
  split_ifs at h with k
  · tauto
  · exact .inr (.inr h)

lemma wide_target : Target (wide A) := by
  have key {z} (h : wide A z ≠ none) : z ∈ ({[0],[1],[2],[5],[6]} : Finset Addr) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases wide_live h with e|e|e
    · tauto
    · tauto
    · rcases Pairs.goal_live e with e|e|e <;> tauto
  exact ⟨Examples.incomp_digits fun z h => by
    have := key h
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with e|e|e|e|e <;> exact ⟨_,e⟩,
    (Finset.finite_toSet _).subset fun _ h => key h⟩

/-- The conclusion of the cut of `wide A` at [6] with an identity at [7]. -/
def ended (A : Formula) (z : Addr) : Option Formula :=
  if z = [6] then none else if z = [8] then some A.dual.dual else wide A z

lemma wide_frame : Frame (wide A) (twin A 7 8) (ended A) [6] [7] A := by
  have no {z} (h : wide A z ≠ none) : z ≠ [7] ∧ z ≠ [8] := by
    constructor <;> rintro rfl <;> rcases wide_live h with e|e|e <;> first
      | cases e
      | (rcases Pairs.goal_live e with e|e|e <;> cases e)
  refine ⟨(congrArg some (dual_dual A) :),rfl,fun {z} n k => ?_,fun {z} n k => ?_,
    fun {z} _ k n l => ?_,fun {z} k => ?_⟩
  · simp [ended,n,(no k).2]
  · rcases axOp_live k with rfl|rfl
    · exact (n rfl).elim
    · rfl
  · rcases axOp_live l with rfl|rfl
    · exact n rfl
    · exact (no k).2 rfl
  · by_cases e : z = [6]
    · exact (k (ite_eq_left e)).elim
    by_cases s : z = [8]
    · subst s
      exact .inr ⟨by decide,by simp [twin,axOp]⟩
    · exact .inl ⟨e,by simpa [ended,e,s] using k⟩

lemma ended_target : Target (ended A) := by
  have key {z} (h : ended A z ≠ none) : z = [8] ∨ wide A z ≠ none := by
    unfold ended at h
    split_ifs at h with a b
    · exact (h rfl).elim
    · exact .inl b
    · exact .inr h
  have t := wide_target (A:=A)
  refine ⟨Examples.incomp_digits fun z h => ?_,
    ((Set.finite_singleton [8]).union t.fin).subset fun _ h => key h⟩
  rcases key h with e|e
  · exact ⟨_,e⟩
  · rcases wide_live e with e|e|e
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩
    · rcases Pairs.goal_live e with e|e|e <;> exact ⟨_,e⟩

/-- **Inputs that fail can give only results that fail.** At every formula there is a cut whose
left input fails the test of G6 at one root in the context. Both inputs use the cut formula, and
the cut roots pass. No result of Hughes's procedure passes the test, whenever garbage is
collected. -/
theorem hughes_refused (A : Formula) : ∃ (Γ Δ Ω : ASeq) (i j : Addr) (f : Frame Γ Δ Ω i j A)
    (P : Annals Γ) (Q : Annals Δ), Target Γ ∧ Target Δ ∧ Target Ω ∧ JoinOK Q ∧
      (∀ z, ¬ Passes P z ↔ z = [2]) ∧ i ≠ [2] ∧ (∃ u, ((ofAnnals P).loc u).1 = i) ∧
        (∃ u, ((ofAnnals Q).loc u).1 = j) ∧ (∃ Z, Eliminate f P Q Z) ∧
          ∀ Z, Eliminate f P Q Z → ¬ JoinOK Z := by
  let X := place Double.F Function.injective_id (wide_left (A:=A))
  let Y := place (ofAnnals (same A (show 5 ≠ 6 by decide))) Function.injective_id
    (wide_right (A:=A))
  have x : X.Lifts Set.univ := place_lifts _ _ Figure.lifts
  have y : Y.Lifts Set.univ := place_lifts _ _ (ofAnnals_lifts _)
  have bad : ¬ TightAt X [2] := fun h => Double.f_fails ((place_tight (z:=[2]) _ _).mp h)
  let P := beside X Y ⟨⟨(0 : Fin 5),trivial⟩⟩ x y
  let Q := same A (show 7 ≠ 8 by decide)
  obtain ⟨g,k⟩ : ∃ g, Island X (ofAnnals P) g := beside_left
  obtain ⟨g',k'⟩ : ∃ g, Island Y (ofAnnals P) g := beside_right
  refine ⟨_,_,_,[6],[7],wide_frame,P,Q,wide_target,
    twin_target A (show 7 ≠ 8 by decide),ended_target,
    (same_ok A (show 7 ≠ 8 by decide)).1,
    fun z => ⟨fun n => ?_,fun e => e ▸ island_fails k bad⟩,by decide,?_,?_,?_,fun Z h => ?_⟩
  · by_contra q
    exact n (beside_passes ((place_tight (z:=z) _ _).mpr (Double.f_passes q))
      ((place_tight (z:=z) _ _).mpr (same_tight _ _)))
  · obtain ⟨u,_,e⟩ := (ofAnnals_reaches _ [6]).mpr
      ((same_ok A (show 5 ≠ 6 by decide)).2 [6] (by simp [twin,axOp]))
    exact ⟨(g' ⟨u.1,trivial⟩,u.2),(congrArg Prod.fst (k'.loc (⟨u.1,trivial⟩,u.2))).trans e⟩
  · obtain ⟨u,_,e⟩ := (ofAnnals_reaches _ [7]).mpr
      ((same_ok A (show 7 ≠ 8 by decide)).2 [7] (by simp [twin,axOp]))
    exact ⟨u,e⟩
  · exact eliminate_total _ ended_target.fin _ _
  · refine eliminate_fails k x ?_ (fun t => bad ((tight_all.mp t) [2])) h
    exact place_away _ _ fun w h => by
      rcases Pairs.goal_live h with rfl|rfl|rfl <;> decide

end PWS.LKStar.Mend
