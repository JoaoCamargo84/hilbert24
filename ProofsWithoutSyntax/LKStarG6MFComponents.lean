import ProofsWithoutSyntax.LKStarG6Listed
import ProofsWithoutSyntax.LKStarWMixFree
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image
open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (WPT WProves WGood)

variable {V W ι κ : Type} {Γ : ASeq} {A B : Formula} {x y z : Addr}
  {G : SimpleGraph V} {P Q : V → Path → Prop} {D S : Set V}
  {N : NetAt ι} {t : PT} {p : WPT} {X Y : Annals Γ}

/-! ## Counting the induced components of each conjunction

`Together` is reachability on the indicated support (G6, `together_iff`).
Index components by their vertex sets. Only vertices of the occurrence
can start a component, so the empty preimage contributes zero.
-/

def block (G : SimpleGraph V) (D : Set V) (u : V) := {v | Together G D u v}

def blocks (G : SimpleGraph V) (D : Set V) := block G D '' D

lemma block_mem {u : V} (hu : u ∈ D) : block G D u ⊆ D :=
  fun _ h => h D (fun _ _ _ b _ _ => b) hu

lemma block_cut {u : V} (m : u ∈ S) (i : S ⊆ D) (c : ClosedIn G D S) :
    block G D u = block G S u := by
  ext v
  exact ⟨fun h => Together.mono (Together.restrict h m c) Set.inter_subset_right,
    fun h => Together.mono h i⟩

theorem blocks_union [Finite V] (d : Disjoint D S)
    (n : ∀ u ∈ D, ∀ v ∈ S, ¬ G.Adj u v) :
    (blocks G (D ∪ S)).ncard = (blocks G D).ncard + (blocks G S).ncard := by
  have cd : ClosedIn G (D ∪ S) D :=
    fun u v _ hv e m => hv.resolve_right fun h => n u m v h e
  have cs : ClosedIn G (D ∪ S) S :=
    fun u v _ hv e m => hv.resolve_left fun h => n v h u m e.symm
  have eq : blocks G (D ∪ S) = blocks G D ∪ blocks G S := by
    rw [blocks,Set.image_union]
    exact congrArg₂ (· ∪ ·)
      (Set.image_congr (fun _ m => block_cut m Set.subset_union_left cd))
      (Set.image_congr (fun _ m => block_cut m Set.subset_union_right cs))
  rw [eq]
  refine Set.ncard_union_eq ?_ ((Set.toFinite D).image _) ((Set.toFinite S).image _)
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have h : x ∈ block G S y := by rw [e]; exact Together.refl _ _ _
  exact Set.disjoint_left.mp d hx (block_mem hy h)

lemma blocks_one (m : D.Nonempty) (c : ∀ u ∈ D, ∀ v ∈ D, Together G D u v) :
    (blocks G D).ncard = 1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨D, ?_⟩
  ext E
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact Set.Subset.antisymm (block_mem hu) (fun v hv => c u hu v hv)
  · rintro (rfl : E = D)
    obtain ⟨u,hu⟩ := m
    exact ⟨u,hu,Set.Subset.antisymm (block_mem hu) (fun v hv => c u hu v hv)⟩

lemma blocks_map {H : SimpleGraph W} {F : W → Path → Prop}
    (e : V ≃ W) (a : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    (r : ∀ u s, P u s ↔ F (e u) s) :
    (blocks G (hit P)).ncard = (blocks H (hit F)).ncard := by
  have eq (u : V) : e '' block G (hit P) u = block H (hit F) (e u) := by
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [e.injective.mem_set_image]
    refine ⟨fun m => ?_,fun m => Together.back e a r m⟩
    intro S c h
    exact m (e ⁻¹' S) (fun x y hx hy k =>
      c ((hit_map e r _).mp hx) ((hit_map e r _).mp hy) ((a _ _).mp k)) h
  have b : (fun U => e '' U) '' blocks G (hit P) = blocks H (hit F) := by
    ext U
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨e u,(hit_map e r _).mp hu,(eq u).symm⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨u,rfl⟩ := e.surjective w
      exact ⟨_,⟨u,(hit_map e r _).mpr hw,rfl⟩,eq u⟩
  rw [← b,Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]

/-- Sum over the syntax tree of a single occurrence. -/
def localJoins (G : SimpleGraph V) : Formula → (V → Path → Prop) → ℕ
  | .lit .., _ => 0
  | .disj A B, R => localJoins G A (down R false) + localJoins G B (down R true)
  | .conj A B, R => (blocks G (hit R)).ncard +
      (localJoins G A (down R false) + localJoins G B (down R true))

lemma localJoins_empty (h : ∀ u, u ∉ hit P) : localJoins G A P = 0 := by
  induction A generalizing P with
  | lit => rfl
  | conj _ _ i j | disj _ _ i j =>
    have e : hit P = ∅ := Set.eq_empty_of_forall_notMem h
    simp [localJoins,i (P := down P false) (fun u m => h u (hit_down m)),
      j (P := down P true) (fun u m => h u (hit_down m)),blocks,e]

lemma localJoins_combine [Finite V] (d : ∀ u ∈ hit P, ∀ v ∈ hit Q, ¬ G.Adj u v)
    (n : ∀ u ∈ hit P, u ∉ hit Q) :
    localJoins G A (combine P Q) = localJoins G A P + localJoins G A Q := by
  have eq : hit (combine P Q) = hit P ∪ hit Q := Set.ext fun _ => hit_combine
  induction A generalizing P Q with
  | lit => rfl
  | conj _ _ i j | disj _ _ i j =>
    have f (b : Bool) : down (combine P Q) b = combine (down P b) (down Q b) := rfl
    have l := i (P := down P false) (Q := down Q false)
      (fun u m v k => d u (hit_down m) v (hit_down k))
      (fun u m k => n u (hit_down m) (hit_down k)) (Set.ext fun _ => hit_combine)
    have r := j (P := down P true) (Q := down Q true)
      (fun u m v k => d u (hit_down m) v (hit_down k))
      (fun u m k => n u (hit_down m) (hit_down k)) (Set.ext fun _ => hit_combine)
    simp only [localJoins,f,l,r,eq,blocks_union (Set.disjoint_left.mpr n) d]
    omega

lemma localJoins_map {H : SimpleGraph W} {F : W → Path → Prop}
    (e : V ≃ W) (a : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    (r : ∀ u s, P u s ↔ F (e u) s) :
    localJoins G A P = localJoins H A F := by
  induction A generalizing P F with
  | lit => rfl
  | conj _ _ i j | disj _ _ i j =>
    simp only [localJoins, blocks_map e a r,
      i (P := down P false) (F := down F false) (fun u s => r u (false :: s)),
      j (P := down P true) (F := down F true) (fun u s => r u (true :: s))]

/-- The G6 component sum depends only on the graph and the fixed sites.
Only finitely many roots can be hit by a finite proof. -/
def joins (X : Annals Γ) : ℕ :=
  ∑ᶠ z, ((Γ z).map (fun A => localJoins X.C A (row X.h z))).getD 0

/-- Finite evaluation on any list of distinct addresses containing all
images. In particular the input vertex set itself bounds the support,
without any sequentializability hypothesis. -/
theorem joins_eq_sum (X : Annals Γ) (s : Finset Addr)
    (h : ∀ v, (X.h v).z ∈ s) :
    joins X = ∑ z ∈ s, ((Γ z).map (fun A => localJoins X.C A (row X.h z))).getD 0 := by
  apply finsum_eq_sum_of_support_subset
  intro z m
  by_contra n
  apply m
  change ((Γ z).map (fun A => localJoins X.C A (row X.h z))).getD 0 = 0
  cases Γ z with
  | none => rfl
  | some A =>
    apply localJoins_empty (A:=A) (P:=row X.h z) (G:=X.C)
    intro v a
    exact n ((hit_row.mp a) ▸ h v)

theorem joins_eq_hit_sum (X : Annals Γ) :
    joins X = ∑ z ∈ Finset.univ.image (fun v => (X.h v).z),
      ((Γ z).map (fun A => localJoins X.C A (row X.h z))).getD 0 :=
  joins_eq_sum X _ fun v => Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

theorem joins_iso (i : X.toData.Iso Y.toData) : joins X = joins Y := by
  obtain ⟨e,a,_,c⟩ := i
  let f : X.W ≃ Y.W := e
  have p (u : X.W) : Y.h (f u) = X.h u := c u
  apply finsum_congr
  intro z
  cases Γ z with
  | none => rfl
  | some A => exact localJoins_map f a (fun u s => by simp only [row,p])

end PWS.LKStar.Image
