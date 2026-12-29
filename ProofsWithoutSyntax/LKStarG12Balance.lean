import ProofsWithoutSyntax.LKStarG12Mass

/-!
# The count for linkings

A linking that lifts, hits every root and satisfies the join condition of G6 has one link more
than its components, plus its Mix rules. Without a Mix rule no proper part of it lifts. The
roots need not be incomparable.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Image (Annals ClosedIn Together Join Test block blocks hit down localJoins row JoinOK Covers
  joins hit_down)
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking

variable {Γ : ASeq} {X : Linking Γ} {z : Addr}

/-- The ends at the root z, with their paths. -/
def ends (X : Linking Γ) (z : Addr) (v : Token X.ι) (p : Path) : Prop := X.loc v = (z,p)

lemma hit_ends {v : Token X.ι} : v ∈ hit (ends X z) ↔ (X.loc v).1 = z :=
  ⟨fun ⟨_,h⟩ => congrArg Prod.fst h,fun h => ⟨(X.loc v).2,Prod.ext h rfl⟩⟩

/-- The join condition of G6 at every root. -/
def Fits (X : Linking Γ) : Prop := ∀ z A, Γ z = some A → Test X.C A (ends X z)

/-- Every root is hit. -/
def Meets (X : Linking Γ) : Prop := ∀ z, Γ z ≠ none → ∃ v, (X.loc v).1 = z

/-- The number of components at the conjunctions below z. -/
def part (X : Linking Γ) (z : Addr) : ℕ :=
  ((Γ z).map fun A => localJoins X.C A (ends X z)).getD 0

lemma row_proof (n : Nonempty X.ι) (l : X.Lifts Set.univ) (z : Addr) :
    row (X.proof n l).h z = ends X z := by
  funext v p
  change Token X.ι at v
  refine propext ?_
  change (X.site v).z = z ∧ (X.site v).path = p ↔ X.loc v = (z,p)
  rw [← X.site_loc]
  exact Prod.mk_inj.symm

lemma raw_tagged {l m : Loc} : (raw (Atomic.tagged false Γ)).Adj (Atomic.tag false l.1,l.2)
    (Atomic.tag false m.1,m.2) ↔ (raw Γ).Adj l m := by
  change (_ ∧ ∃ A, Atomic.tagged false Γ (Atomic.tag false l.1) = some A ∧ _) ↔ _
  rw [Atomic.tagged_at]
  exact and_congr (Atomic.tag_eq.trans (and_iff_right rfl)) Iff.rfl

/-- The count of G6. -/
theorem balance (n : Nonempty X.ι) (l : X.Lifts Set.univ) (t : Fits X) (cov : Meets X)
    {s : Finset Addr} (hs : ∀ v, (X.loc v).1 ∈ s) :
    ∃ k, Fintype.card X.ι = 1 + ∑ z ∈ s, part X z + k ∧
      (k = 0 → ∀ K : Set X.ι, K.Nonempty → X.Lifts K → K = Set.univ) := by
  let P : Annals Γ := X.proof n l
  let P' := Atomic.mapProof false P
  have jP : JoinOK P := fun z A h => by rw [row_proof n l z]; exact t z A h
  have jP' : JoinOK P' := Compound.mapProof_join P false jP
  have root (v : Token X.ι) : (P'.h v).z = Atomic.tag false (X.loc v).1 :=
    congrArg (Atomic.tag false) (congrArg Prod.fst (X.site_loc v))
  have cP' : Covers P' := by
    intro z m
    obtain ⟨x,rfl,m'⟩ := Atomic.tagged_live m
    obtain ⟨v,e⟩ := cov x m'
    exact ⟨v,(root v).trans (by rw [e])⟩
  obtain ⟨p,h,i⟩ := (Image.strong_image_iff (Atomic.tagged_incomp _ _) P').mpr ⟨cP',jP'⟩
  refine ⟨MixFree.mixes p,?_,fun zero K ne lK => ?_⟩
  · have b := Image.strong_balance h i
    have c : Nat.card P'.W = 2 * Fintype.card X.ι := by
      change Nat.card (X.ι × Bool) = _
      rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_bool,
        mul_comm]
    have j : joins P' = ∑ z ∈ s, part X z := by
      rw [Image.joins_eq_sum P' (s.image (Atomic.tag false))
        (fun v => (root v).symm ▸ Finset.mem_image_of_mem _ (hs v)),
        Finset.sum_image fun a _ b _ e => (Atomic.tag_eq.mp e).2]
      refine Finset.sum_congr rfl fun z _ => ?_
      have r : row P'.h (Atomic.tag false z) = ends X z := by
        rw [← row_proof n l z]
        funext v q
        change (Atomic.tag false (P.h v).z = Atomic.tag false z ∧ (P.h v).path = q) = _
        simp [row,Atomic.tag_eq]
        rfl
      rw [Atomic.tagged_at,r]
      rfl
    omega
  · have st : Atomic.StrongAt P' 0 := ⟨p,h,zero,i⟩
    obtain ⟨φ,adj,col,over⟩ := ofAnnals_data P'
    change Token (ofAnnals P').ι ≃ Token X.ι at φ
    have adj (u v : Token (ofAnnals P').ι) : (ofAnnals P').C.Adj u v ↔ X.C.Adj (φ u) (φ v) :=
      adj u v
    have col (u v : Token (ofAnnals P').ι) : u.1 = v.1 ↔ (φ u).1 = (φ v).1 := col u v
    have over (u : Token (ofAnnals P').ι) : (ofAnnals P').loc u =
        (Atomic.tag false (X.loc (φ u)).1,(X.loc (φ u)).2) := by
      rw [← (ofAnnals P').site_loc,← X.site_loc]
      exact congrArg loc (over u).symm
    let K' : Set (ofAnnals P').ι := {k | ∃ u : Token (ofAnnals P').ι, u.1 = k ∧ (φ u).1 ∈ K}
    have mem (u : Token (ofAnnals P').ι) : u.1 ∈ K' ↔ (φ u).1 ∈ K :=
      ⟨fun ⟨v,e,m⟩ => (col v u).mp e ▸ m,fun m => ⟨u,rfl,m⟩⟩
    have full := mixfree_whole st (K:=K') (by
      intro u m y r
      rw [over] at r
      obtain ⟨y,rfl⟩ : ∃ m : Loc, y = (Atomic.tag false m.1,m.2) :=
        ⟨((X.loc (φ u)).1,y.2),Prod.ext r.1.symm rfl⟩
      obtain ⟨v,k,a,b⟩ := lK ((mem u).mp m) (raw_tagged.mp r)
      obtain ⟨v,rfl⟩ := φ.surjective v
      refine ⟨v,(mem v).mpr k,(adj u v).mpr a,?_⟩
      rw [over]
      exact fun q => b (raw_tagged.mp q)) (by
      obtain ⟨k,m⟩ := ne
      obtain ⟨u,e⟩ := φ.surjective (k,false)
      exact ⟨u.1,(mem u).mpr (by rw [e]; exact m)⟩)
    refine Set.eq_univ_iff_forall.mpr fun k => ?_
    obtain ⟨u,e⟩ := φ.surjective (k,false)
    have := (mem u).mp (full ▸ Set.mem_univ u.1)
    rwa [e] at this

/-- Only roots of the target count. -/
lemma part_none (h : Γ z = none) : part X z = 0 := by unfold part; rw [h]; rfl

lemma part_some {A : Formula} (h : Γ z = some A) : part X z = localJoins X.C A (ends X z) := by
  unfold part; rw [h]; rfl

/-- A root without an end does not count. -/
lemma part_unhit (h : ∀ v, (X.loc v).1 ≠ z) : part X z = 0 := by
  unfold part
  cases Γ z with
  | none => rfl
  | some A => exact Image.localJoins_empty fun u m => h u (hit_ends.mp m)

/-- At a root with one end per leaf and all edges. -/
lemma lone_full {A : Formula} (r : Γ z = some A) (h : X.Lone z A) : Full X.C A (ends X z) where
  leaf := fun {u p} m => by
    obtain ⟨q,e,s⟩ := (X.leaf u).at_root r (congrArg Prod.fst m)
    cases m.symm.trans e
    exact ⟨_,s⟩
  all := h.all
  adj := h.adj

lemma part_lone {A : Formula} (r : Γ z = some A) (h : X.Lone z A) : part X z = ands A := by
  rw [part_some r]; exact (lone_full r h).test.2

end PWS.LKStar.G12.Mass
