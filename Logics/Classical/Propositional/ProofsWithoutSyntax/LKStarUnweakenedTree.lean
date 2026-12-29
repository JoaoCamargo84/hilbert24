import ProofsWithoutSyntax.LKStarUnweakenedCut
import ProofsWithoutSyntax.LKStarTreeRun

/-!
# Cut trees of proofs without weakening

The fragment of unweakened proofs is closed under every step of G8c. So a finite cut tree of
unweakened Mix-free proofs normalizes in every order to an unweakened Mix-free proof.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Unweakened

open Image CutTree
open Perm (Addr ASeq)
open Atomic (StrongAt)

variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D} {e : E} {l : List E}
  {Γ : ASeq} {X : Annals Γ} {Z : Annals D.Ω}

/-! ## Fresh addresses -/

lemma tag_row (v : V) (X : Annals Γ) (z : Addr) :
    row (tagProof v X).h (tag v z) = row X.h z := by
  funext u w
  change (tag v (X.h u).z = tag v z ∧ (X.h u).path = w) = _
  simp [row,tag_eq]

theorem tag_unweakened (v : V) (X : Annals Γ) : Unweakened (tagProof v X) ↔ Unweakened X := by
  constructor
  · intro h z A m
    have k := h (tag v z) A ((tagged_at v Γ z).trans m)
    rwa [tag_row] at k
  · intro h y A m
    obtain ⟨z,rfl,_⟩ := tagged_live (v:=v) (Γ:=Γ) (z:=y) (by rw [m]; simp)
    rw [tag_row]
    exact h z A ((tagged_at v Γ z).symm.trans m)

theorem tag_joins (v : V) (X : Annals Γ) : joins (tagProof v X) = joins X := by
  have a : ∀ u, ((tagProof v X).h u).z ∈
      (Finset.univ.image fun u => (X.h u).z).image (tag v) := fun u =>
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ (α:=X.W) u))
  rw [joins_eq_sum _ _ a,joins_eq_hit_sum X,
    Finset.sum_image fun x _ y _ h => (tag_eq.mp h).2]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tag_row,tagged_at]
  rfl

theorem tag_covers (v : V) (h : Covers X) : Covers (tagProof v X) := by
  intro y m
  obtain ⟨z,rfl,n⟩ := tagged_live m
  obtain ⟨u,k⟩ := h z n
  exact ⟨u,congrArg (tag v) k⟩

theorem tag_strong (v : V) (a : Compound.Target Γ) {k : ℕ} (h : StrongAt X k) :
    StrongAt (tagProof v X) k := by
  obtain ⟨c,j,n⟩ := h.data
  exact (strong_image_mixes_iff (tagged_target v a).inc _ k).mpr
    ⟨tag_covers v c,(tagProof_join v X).mpr j,by rw [tag_joins]; exact n⟩

/-! ## States -/

/-- Every current proof is unweakened. -/
def Light (s : State D) : Prop := ∀ v, Unweakened (s.node v).X

/-- Every current proof is also Mix-free. -/
def Pure (s : State D) : Prop := ∀ v, StrongAt (s.node v).X 0

lemma step_node (P : ∀ {Γ : ASeq}, Annals Γ → Prop) (h : Step s e t)
    (o : ∀ v, P (s.node v).X) (n : P (t.side e false).X) (v : V) : P (t.node v).X := by
  by_cases k : Touch D.d s.todo e v
  · rw [h.merged k]; exact n
  · rw [h.off v k]; exact o v

/-- Every step keeps unweakened proofs, with any number of Mix rules. -/
theorem step_light (h : Step s e t) (o : Light s) : Light t := by
  refine step_node Unweakened h o ?_
  obtain ⟨f,r⟩ := h.result
  exact reduce f (s.side e false).target.inc (s.side e true).target.inc
    (t.side e false).target.inc (s.side e false).ok (s.side e true).ok (o _) (o _) r

theorem step_pure (h : Step s e t) (o : Light s) (p : Pure s) : Pure t := by
  refine step_node (fun X => StrongAt X 0) h p ?_
  obtain ⟨f,r⟩ := h.result
  exact (reduce_mixfree f (t.side e false).target.inc (p _) (p _) (o _) (o _) r).1

/-- Every state of every run, for complete and incomplete orders. -/
theorem run_light (h : Run s l t) (o : Light s) : Light t := by
  induction h with
  | nil => exact o
  | cons k _ ih => exact ih (step_light k o)

theorem run_pure (h : Run s l t) (o : Light s) (p : Pure s) : Light t ∧ Pure t := by
  induction h with
  | nil => exact ⟨o,p⟩
  | cons k _ ih => exact ih (step_light k o) (step_pure k o p)

lemma final_node (h : Final t Z) : ∃ v, ∃ a h, t.node v = ⟨D.Ω,Z,a,h⟩ := by
  obtain ⟨v⟩ := D.tree.inhabited
  exact ⟨v,h.2 v⟩

theorem outcome_light (h : Outcome s l Z) (o : Light s) : Unweakened Z := by
  obtain ⟨t,r,f⟩ := h
  obtain ⟨v,_,_,e⟩ := final_node f
  have k := run_light r o v
  rw [e] at k
  exact k

theorem outcome_pure (h : Outcome s l Z) (o : Light s) (p : Pure s) :
    Unweakened Z ∧ StrongAt Z 0 := by
  obtain ⟨t,r,f⟩ := h
  obtain ⟨v,_,_,e⟩ := final_node f
  have k := run_pure r o p
  have a := k.1 v
  have b := k.2 v
  rw [e] at a b
  exact ⟨a,b⟩

/-! ## Cut elimination in the fragment -/

variable [Fintype E]

theorem start_light {p : D.Input} (h : ∀ v, Unweakened (p.X v)) : Light (start p) :=
  fun v => (tag_unweakened v (p.X v)).mpr (h v)

theorem start_pure {p : D.Input} (h : ∀ v, StrongAt (p.X v) 0) : Pure (start p) :=
  fun v => tag_strong v (D.target v) (h v)

/-- A finite cut tree of unweakened Mix-free proofs. Every order has a run, and every outcome
of every order is given by a Mix-free derivation without default rules. -/
theorem cut_elimination (p : D.Input) (h : ∀ v, Unweakened (p.X v) ∧ StrongAt (p.X v) 0)
    (a : l.Perm (Finset.univ : Finset E).toList) :
    (∃ Z, Outcome (start p) l Z) ∧ ∀ Z, Outcome (start p) l Z →
      ∃ (t : Perm.PT) (h : Perm.Proves t D.Ω), NoDefault t ∧ MixFree.mixes t = 0 ∧
        Z.toData.Iso (strongProof h).toData := by
  refine ⟨outcome_iff_order.mpr a,fun Z r => ?_⟩
  obtain ⟨u,m⟩ := outcome_pure r (start_light fun v => (h v).1) (start_pure fun v => (h v).2)
  have i : Perm.Incomp D.Ω := by obtain ⟨_,q,_⟩ := m; exact q.2.2
  exact (unweakened_mixes_iff i Z 0).mp ⟨m,u⟩

/-- With Mix in the inputs, still no weakening arises. -/
theorem cut_elimination_mix (p : D.Input) (h : ∀ v, Unweakened (p.X v))
    (a : l.Perm (Finset.univ : Finset E).toList) :
    (∃ Z, Outcome (start p) l Z) ∧ ∀ Z, Outcome (start p) l Z → JoinOK Z ∧ Unweakened Z :=
  ⟨outcome_iff_order.mpr a,fun _ r => ⟨r.images.graph,outcome_light r (start_light h)⟩⟩

end PWS.LKStar.Unweakened
