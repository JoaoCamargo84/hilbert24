import ProofsWithoutSyntax.LKStarMcKinleyPreserve
import ProofsWithoutSyntax.LKStarHughesRounds
import ProofsWithoutSyntax.LKStarHughesDelay
import ProofsWithoutSyntax.LKStarHughesExamples

/-!
# McKinley's claim, with and without Mix

With Mix, Hughes's cut elimination stays in the images of LK*W and ordinary
full LK, and in the image of LK* if every root is still used. Without Mix it
can leave the images, also when the results of G8b do not.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals JoinOK Covers HasConj HasTensor rootsOf)
open Perm (Addr ASeq)
open Atomic (Strong StrongAt WeakImage WeakFree FullImage FullFree)
open Linking

variable {Γ Δ Ω : ASeq} {A : Formula} {i j : Addr} {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}
  {f : Compound.Frame Γ Δ Ω i j A}

/-! ## With Mix -/

theorem eliminate_weak (o : Compound.Target Ω) (h : Eliminate f P Q Z) (p : WeakImage P)
    (q : WeakImage Q) : WeakImage Z :=
  (Image.weak_image_iff o.inc o.fin Z).mpr (eliminate_joinOK h p.join q.join)

theorem eliminate_full (o : Compound.Target Ω) (h : Eliminate f P Q Z) (p : FullImage P)
    (q : FullImage Q) : FullImage Z :=
  (Image.full_image_iff o.inc o.fin Z).mpr (eliminate_joinOK h p.weak.join q.weak.join)

/-- In LK* the only obstacle is a root that is no longer used, as for G8b. -/
theorem eliminate_strong (o : Compound.Target Ω) (h : Eliminate f P Q Z) (p : JoinOK P)
    (q : JoinOK Q) : Strong Z ↔ Covers Z :=
  (Image.strong_image_iff o.inc Z).trans (and_iff_left (eliminate_joinOK h p q))

/-- The Mix-free images are kept exactly if the conclusion has a conjunction or the
result has one link. -/
theorem eliminate_free (o : Compound.Target Ω) (h : Eliminate f P Q Z) (p : JoinOK P)
    (q : JoinOK Q) : FullFree Z ↔ HasConj Ω ∨ Nat.card Z.W = 2 :=
  (Image.full_image_mixfree_iff o.inc o.fin Z).trans (and_iff_right (eliminate_joinOK h p q))

theorem free_iff (o : Compound.Target Ω) :
    FullFree Z ↔ JoinOK Z ∧ (HasConj Ω ∨ Nat.card Z.W = 2) :=
  Image.full_image_mixfree_iff o.inc o.fin Z

lemma joinOK_iso {X : Linking Ω} (i : (ofAnnals Z).Iso X) (t : X.Tight) : JoinOK Z :=
  (joinOK_iff_tight Z).mpr (i.symm.tight rfl t)

namespace Examples

/-! ## Without Mix -/

lemma ctx_target (S : Finset Addr) (h : ∀ z ∈ S, ∃ n, z = [n]) : Compound.Target (ctx S) :=
  ⟨incomp_digits fun z m => h z (ctx_mem m),ctx_finite⟩

lemma ctx_plain (S : Finset Addr) : ¬ HasConj (ctx S) := by
  rintro ⟨z,D,e,t⟩
  have m : z ∈ S := ctx_mem (by rw [e]; simp)
  rw [ctx_in m] at e
  unfold lits at e
  split_ifs at e <;> cases e <;> exact t

lemma bar_free {S : Finset Addr} {t : Unit → Kind} {h : ∀ k b, (t k).at_ b ∈ S}
    (o : Compound.Target (ctx S)) : FullFree (proof S t h) := by
  refine (free_iff o).mpr ⟨joinOK_iso proof_iso fun _ _ _ a => a.elim,.inr ?_⟩
  rw [links_half,links_card]; rfl

/-- Two Mix-free proofs that avoid the cut formula. Every result of Hughes, with garbage
collected at any time, needs a Mix. Every result of G8b is Mix-free. -/
theorem claim_mixfree : FullFree P₃ ∧ FullFree Q₄ ∧
    (∃ Z, Eliminate cut₃ P₃ Q₄ Z) ∧ (∀ Z, Eliminate cut₃ P₃ Q₄ Z → FullImage Z ∧ ¬ FullFree Z) ∧
      (∃ Z, Compound.Reduce cut₃ P₃ Q₄ Z) ∧ ∀ Z, Compound.Reduce cut₃ P₃ Q₄ Z → FullFree Z := by
  have o₁ := ctx_target {[0],[4],[5]} (by simp)
  have o₂ := ctx_target {[1],[6],[7]} (by simp)
  have o := ctx_target {[4],[5],[6],[7]} (by simp)
  have p : FullFree P₃ := bar_free o₁
  have q : FullFree Q₄ := bar_free o₂
  have size {R : Annals (ctx {[4],[5],[6],[7]}) → Prop} {n : ℕ} (e : sizes R = {n}) {Z}
      (r : R Z) : Fintype.card (ofAnnals Z).ι = n := by
    have : Fintype.card (ofAnnals Z).ι ∈ sizes R := ⟨Z,r,rfl⟩
    rwa [e] at this
  refine ⟨p,q,eliminate_total cut₃ o.fin P₃ Q₄,fun Z r => ⟨?_,fun n => ?_⟩,
    Compound.literal_total cut₃ P₃ Q₄,fun Z r => ?_⟩
  · exact (Image.full_image_iff o.inc o.fin Z).mpr
      (eliminate_joinOK r ((free_iff o₁).mp p).1 ((free_iff o₂).mp q).1)
  · rcases ((free_iff o).mp n).2 with c|c
    · exact ctx_plain _ c
    · rw [links_half,size unused_ports.1 r] at c
      omega
  · refine (free_iff o).mpr ⟨Compound.Reduce.sound r o.inc ((free_iff o₁).mp p).1
      ((free_iff o₂).mp q).1,.inr ?_⟩
    rw [links_half,size unused_ports.2 r]

lemma two_tight : two.Tight := by
  rintro ⟨u,a⟩ ⟨v,b⟩ ⟨w,c⟩ h k _ r
  have key : ∀ u v w a b : Bool, u ≠ a → u ≠ w → v ≠ b → w ≠ v → u = v ∧ a = b := by decide
  obtain ⟨rfl,rfl⟩ := key u v w a b h.1 h.2.2 k.2.1 k.2.2
  exact ((raw client).irrefl r).elim

lemma result_target : Compound.Target result :=
  ⟨incomp_digits fun z h => by
    unfold result at h
    split_ifs at h with a b
    · exact ⟨_,a⟩
    · exact ⟨_,b⟩
    · exact (h rfl).elim,result_finite⟩

lemma client_target : Compound.Target client := by
  have two {z} (h : client z ≠ none) : z = [1] ∨ z = [2] ∨ z = [3] := by
    unfold client result at h
    split_ifs at h with a b c
    · exact .inl a
    · exact .inr (.inl b)
    · exact .inr (.inr c)
    · exact (h rfl).elim
  exact ⟨incomp_digits fun z h => by rcases two h with e|e|e <;> exact ⟨_,e⟩,
    (Set.toFinite {[1],[2],[3]}).subset fun _ h => two h⟩

/-- Both proofs use every leaf of the cut formula once, and G8b gives the axiom. If garbage
is collected last, every result needs a Mix. -/
theorem claim_late : FullFree P₅ ∧ FullFree Q₅ ∧
    (∀ Z, EliminateEarly cut₅ P₅ Q₅ Z → FullFree Z) ∧
      (∃ Z, EliminateLate cut₅ P₅ Q₅ Z) ∧ ∀ Z, EliminateLate cut₅ P₅ Q₅ Z → ¬ FullFree Z := by
  have o₁ : Compound.Target middle :=
    ⟨incomp_digits fun _ h => ⟨0,by_contra fun n => h (ite_eq_right n)⟩,
      (Set.finite_singleton [0]).subset fun _ h => by_contra fun n => h (ite_eq_right n)⟩
  have p : JoinOK P₅ := joinOK_iso (ofAnnals_proof one _ one_lifts) fun _ _ _ a => a.elim
  have q : JoinOK Q₅ := joinOK_iso (ofAnnals_proof two _ two_lifts) two_tight
  have plain : ¬ HasConj result := by
    rintro ⟨z,D,e,t⟩
    obtain ⟨x,s,rfl⟩ := result_literal z D e
    exact t
  have size {R : Annals result → Prop} {n : ℕ} (e : sizes R = {n}) {Z} (r : R Z) :
      Fintype.card (ofAnnals Z).ι = n := by
    have : Fintype.card (ofAnnals Z).ι ∈ sizes R := ⟨Z,r,rfl⟩
    rwa [e] at this
  refine ⟨(free_iff o₁).mpr ⟨p,.inr ?_⟩,(free_iff client_target).mpr
    ⟨q,.inl ⟨_,_,client_at,trivial⟩⟩,fun Z r => ?_,eliminateLate_total cut₅ result_finite P₅ Q₅,
    fun Z r n => ?_⟩
  · rw [links_half,show Fintype.card (ofAnnals P₅).ι = 1 from
      (ofAnnals_proof one ⟨()⟩ one_lifts).card]
  · refine (free_iff result_target).mpr ⟨eliminate_joinOK r.any p q,.inr ?_⟩
    rw [links_half,size delay.1 r]
  · rcases ((free_iff result_target).mp n).2 with c|c
    · exact plain c
    · rw [links_half,size delay.2 r] at c
      omega

end Examples

end PWS.LKStar.Hughes
