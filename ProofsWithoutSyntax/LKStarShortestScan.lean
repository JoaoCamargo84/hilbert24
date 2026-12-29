import ProofsWithoutSyntax.LKStarShortestCover
import ProofsWithoutSyntax.LKStarShortestTarget
import ProofsWithoutSyntax.LKStarShortestUpper

/-!
# Graph-dependent number of rounds and readout of the table
-/
noncomputable section
open scoped Classical
namespace PWS.LKStar.Shortest.DP
open Perm Weak Weak.Full Image

variable {Γ : ASeq} {X : Annals Γ} {ι : Type} {N : NetAt ι} {s : Mode}
  {n k h m : ℕ} {D : Finset Addr}

/-- Distance to a shallowest conjunction, counting disjunctions only.
The fallback is used on conjunction-free targets. -/
def depth (Γ : ASeq) : ℕ :=
  if a : HasConj Γ then Nat.find (slot_exists a) else 0

lemma depth_slot (a : HasConj Γ) : SlotAt Γ (depth Γ) := by
  rw [depth,dite_eq_left a]
  exact Nat.find_spec (slot_exists a)

/-- The extra allowance is needed only when the strong core has Mix
and the requested calculus forbids it. -/
def budget (mix : Bool) (X : Annals Γ) (m : ℕ) :=
  if mix = true ∨ required X = 0 then m else m + 3 * required X + 2 * depth Γ

lemma weak_to_mode (s : Mode) (X : Annals Γ) : weakLengths s.mix X ⊆ lengths s X := by
  unfold lengths
  split
  · exact weak_subset_full ..
  · exact Set.Subset.rfl

lemma weak_free_of_mode (n : ℕ) (e : n ∈ lengths s X) (f : s.mix = false) :
    ∃ j, j ∈ weakLengths false X := by
  obtain ⟨p,h,o,v,i,_⟩ := length_iff.mp e
  obtain ⟨u,k,z,l,_⟩ := Full.normalize h o
  have t := v.2.2.2.resolve_left (by simp [f])
  exact ⟨_,u,k,.inr (z.trans t),
    iso_trans i (Full.toCombinatorialProof_indep h o k l),rfl⟩

/-- A witness exists within the budget whenever there is any competitor,
including a full proof that uses partial compound identities. -/
theorem budget_suffices (hi : Incomp Γ) (hf : (rootsOf Γ).Finite)
    (a : IsLeast (weakLengths true X) m) (e : n ∈ lengths s X) :
    ∃ j ∈ lengths s X, j ≤ budget s.mix X m := by
  unfold budget
  split
  · rename_i l
    refine ⟨m,weak_to_mode s X ?_,le_rfl⟩
    rcases l with l|z
    · rw [l]; exact a.1
    · obtain ⟨u,g,_,i,_⟩ := a.1
      rw [a.unique (weak_minimum g i (.inl rfl))]
      exact (weak_minimum g i (.inr ((required_eq g i).symm.trans z))).1
  · rename_i b
    have k : 0 < required X := Nat.pos_of_ne_zero (fun t => b (.inr t))
    have f : s.mix = false := Bool.eq_false_iff.mpr (fun t => b (.inl t))
    obtain ⟨_,u,g,z,i,_⟩ := weak_free_of_mode _ e f
    have l := z.resolve_left (by decide +kernel)
    have w := ((weak_image_mixfree_iff hi hf X).mp ⟨u,g,l,i⟩).2
    have a' : HasConj Γ := w.resolve_right (by unfold required at k; omega)
    obtain ⟨j,mj,t⟩ := mixfree_upper a k (depth_slot a')
    exact ⟨j,weak_to_mode s X (by rw [f]; exact mj),t⟩

def start (Γ : ASeq) (D : Finset Addr) : Stock :=
  D.biUnion fun z => (Γ z).toFinset.image fun A => (z,A)

lemma start_stocks (e : (D : Set Addr) = rootsOf Γ) : stocks (start Γ D) Γ := by
  intro z A a
  have m : z ∈ D := by
    change z ∈ (D : Set Addr)
    rw [e]
    exact fun h => by simp [a] at h
  exact Finset.mem_biUnion.mpr ⟨z,m,by simp [a]⟩

/-- Only at the final readout do we pass from a lax drawing to its hub. -/
def scan (s : Mode) (Γ : ASeq) (D : Finset Addr) (N : NetAt ι) (h : ℕ) : Finset ℕ :=
  ((table s h (start Γ D)).filter fun w => Matches Γ N w.1).image Prod.snd

theorem scan_sound [Finite ι] (hi : Incomp Γ) (hf : (rootsOf Γ).Finite)
    (d : Signing X ι) (r : Decodes d.C d.tips N) (a : n ∈ scan s Γ D N h) :
    n ∈ lengths s X := by
  obtain ⟨w,t,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨j,m⟩ := Finset.mem_filter.mp t
  obtain ⟨p,v,b,k⟩ := table_sound _ _ _ _ j
  have g : FProves p Γ := ⟨v.1,b.1.trans m.1,hi⟩
  exact length_iff.mpr ⟨_,g,v.2.1,v,(matches_iff hi hf d r g v.2.1 b).mp m,k⟩

theorem scan_covers [Finite ι] (hi : Incomp Γ) (hf : (rootsOf Γ).Finite)
    (eq : (D : Set Addr) = rootsOf Γ) (d : Signing X ι) (r : Decodes d.C d.tips N)
    (a : n ∈ lengths s X) (b : n ≤ h) : ∃ j ∈ scan s Γ D N h, j ≤ n := by
  obtain ⟨p,g,o,v,i,rfl⟩ := length_iff.mp a
  have z : stocks (start Γ D) p.concl := by rw [g.2.1]; exact start_stocks eq
  obtain ⟨c,j,t,w,l⟩ := table_covers v b z
  exact ⟨j,Finset.mem_image.mpr ⟨(c,j),Finset.mem_filter.mpr
    ⟨t,(matches_iff hi hf d r g o w).mpr i⟩,rfl⟩,l⟩

end PWS.LKStar.Shortest.DP
