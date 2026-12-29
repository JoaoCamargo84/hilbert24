import ProofsWithoutSyntax.LKStarHughesCoupling

/-!
# Garbage collection

A set of couples lifts when (C5) holds inside it. The hub is the union of
all such sets. Lemma 5.2 says that repeated deletion of failing couples
ends there in every order, Lemma 5.4 that it is the union of the factors.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open Image (Annals iso_refl iso_symm iso_trans)
open Perm (Addr ASeq)
open Weak (Site target)

variable {Γ Δ : ASeq} {κ : Type}

namespace Linking

variable {X Y : Linking Γ} {K J : Set X.ι} {i : X.ι}

/-- Skew lifting (C5) for the couples of K alone. -/
def Lifts (X : Linking Γ) (K : Set X.ι) : Prop :=
  ∀ ⦃u : Token X.ι⦄, u.1 ∈ K → ∀ ⦃y : Loc⦄, (raw Γ).Adj (X.loc u) y →
    ∃ v, v.1 ∈ K ∧ X.C.Adj u v ∧ ¬ (raw Γ).Adj (X.loc v) y

/-- Skew lifting fails at an end of couple i among the couples of K. -/
def Fails (X : Linking Γ) (K : Set X.ι) (i : X.ι) : Prop :=
  ∃ b y, (raw Γ).Adj (X.loc (i,b)) y ∧
    ∀ v : Token X.ι, v.1 ∈ K → X.C.Adj (i,b) v → (raw Γ).Adj (X.loc v) y

/-- A nonempty subcoupling that is a combinatorial proof. -/
def Factor (X : Linking Γ) (K : Set X.ι) : Prop := K.Nonempty ∧ X.Lifts K

def hub (X : Linking Γ) : Set X.ι := {i | ∃ K, X.Lifts K ∧ i ∈ K}

/-- Definition 5.3. -/
def Lax (X : Linking Γ) : Prop := X.hub.Nonempty

lemma lifts_iff : X.Lifts K ↔ ∀ i ∈ K, ¬ X.Fails K i := by
  constructor
  · rintro h i m ⟨b,y,a,f⟩
    obtain ⟨v,k,e,n⟩ := h (u:=(i,b)) m a
    exact n (f v k e)
  · intro h u m y a
    by_contra n
    push Not at n
    exact h u.1 m ⟨u.2,y,a,n⟩

lemma Fails.mono (h : X.Fails K i) (s : J ⊆ K) : X.Fails J i := by
  obtain ⟨b,y,a,f⟩ := h
  exact ⟨b,y,a,fun v m => f v (s m)⟩

lemma lifts_sUnion {U : Set (Set X.ι)} (h : ∀ K ∈ U, X.Lifts K) : X.Lifts (⋃₀ U) := by
  rintro u ⟨K,k,m⟩ y a
  obtain ⟨v,n,e⟩ := h K k m a
  exact ⟨v,⟨K,k,n⟩,e⟩

lemma lifts_empty : X.Lifts ∅ := fun _ m => m.elim

theorem lifts_hub (X : Linking Γ) : X.Lifts X.hub :=
  lifts_sUnion (U:={K | X.Lifts K}) (fun _ h => h)

lemma Lifts.sub_hub (h : X.Lifts K) : K ⊆ X.hub := fun _ m => ⟨K,h,m⟩

/-- The hub is the greatest set of couples that lifts. -/
theorem hub_greatest (X : Linking Γ) : IsGreatest {K | X.Lifts K} X.hub :=
  ⟨X.lifts_hub,fun _ h => h.sub_hub⟩

lemma lax_iff : X.Lax ↔ ∃ K, X.Factor K :=
  ⟨fun h => ⟨_,h,X.lifts_hub⟩,fun ⟨_,⟨_,m⟩,h⟩ => ⟨_,h.sub_hub m⟩⟩

lemma hub_univ : X.hub = Set.univ ↔ X.Lifts Set.univ :=
  ⟨fun h => h ▸ X.lifts_hub,fun h => Set.univ_subset_iff.mp h.sub_hub⟩

/-- Lemma 5.4: the hub is the union of the factors. -/
theorem hub_eq_factors (X : Linking Γ) : X.hub = ⋃₀ {K | X.Factor K} := by
  ext i
  exact ⟨fun ⟨K,h,m⟩ => ⟨K,⟨⟨i,m⟩,h⟩,m⟩,fun ⟨K,h,m⟩ => ⟨K,h.2,m⟩⟩

/-! ## Lemma 5.2 -/

/-- One garbage collection step deletes a couple at which lifting fails. -/
def Collect (X : Linking Γ) (K J : Set X.ι) : Prop := ∃ i ∈ K, X.Fails K i ∧ J = K \ {i}

lemma Collect.keeps (h : X.Collect K J) (s : X.hub ⊆ K) : X.hub ⊆ J := by
  obtain ⟨i,_,f,rfl⟩ := h
  intro j m
  refine ⟨s m,?_⟩
  rintro rfl
  exact lifts_iff.mp X.lifts_hub j m (f.mono s)

lemma collects_keep (h : Relation.ReflTransGen X.Collect Set.univ K) : X.hub ⊆ K := by
  induction h with
  | refl => exact Set.subset_univ _
  | tail _ s ih => exact s.keeps ih

/-- Every maximal sequence of deletions ends at the hub. -/
theorem collects_unique (h : Relation.ReflTransGen X.Collect Set.univ K)
    (stop : ∀ J, ¬ X.Collect K J) : K = X.hub :=
  Set.Subset.antisymm (Lifts.sub_hub (lifts_iff.mpr fun i m f => stop _ ⟨i,m,f,rfl⟩))
    (collects_keep h)

/-- Deletions terminate. -/
theorem collect_wf (X : Linking Γ) : WellFounded fun J K => X.Collect K J := by
  refine Subrelation.wf (r:=InvImage (· < ·) Set.ncard) ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
  rintro _ K ⟨i,m,_,rfl⟩
  exact Set.ncard_sdiff_singleton_lt_of_mem m

/-- From any set above the hub, deletions reach it. -/
theorem collects_from (s : X.hub ⊆ K) : Relation.ReflTransGen X.Collect K X.hub := by
  induction K using X.collect_wf.induction with
  | _ K ih =>
  by_cases e : K = X.hub
  · subst e; exact .refl
  have : ¬ X.Lifts K := fun h => e (Set.Subset.antisymm h.sub_hub s)
  rw [lifts_iff] at this
  push Not at this
  obtain ⟨i,m,f⟩ := this
  have c : X.Collect K (K \ {i}) := ⟨i,m,f,rfl⟩
  exact .head c (ih _ c (c.keeps s))

/-- Lemma 5.2: deleting failing couples reaches the hub, and only the hub. -/
theorem hub_well_defined (X : Linking Γ) (K : Set X.ι) :
    Relation.ReflTransGen X.Collect Set.univ K ∧ (∀ J, ¬ X.Collect K J) ↔ K = X.hub := by
  refine ⟨fun h => collects_unique h.1 h.2,?_⟩
  rintro rfl
  refine ⟨collects_from (Set.subset_univ _),?_⟩
  rintro J ⟨i,m,f,_⟩
  exact lifts_iff.mp X.lifts_hub i m f

/-! ## Subcouplings -/

/-- The couples named by an injective map, with all their edges. -/
def pull [Fintype κ] (X : Linking Γ) (f : κ → X.ι) (inj : Function.Injective f) :
    Linking Γ where
  ι := κ
  C := along X.C fun u => (f u.1,u.2)
  loc := fun u => X.loc (f u.1,u.2)
  name := X.name ∘ f
  leaf := fun u => X.leaf (f u.1,u.2)
  hom := fun e => X.hom e
  p4 := along_p4 X.p4 _
  col := fun _ _ h => X.col (congrArg f h)
  nice := nice_along X.nice
    (fun _ _ e => Prod.ext (inj (congrArg Prod.fst e)) (congrArg Prod.snd e :))
    (fun _ _ => inj.eq_iff) (fun u w h => ⟨(u.1,w.2),Prod.ext h rfl⟩)

def keep (X : Linking Γ) (K : Set X.ι) : Linking Γ :=
  X.pull (κ:=K) Subtype.val Subtype.val_injective

/-- The coupling with exactly the couples of the hub. -/
def core (X : Linking Γ) : Linking Γ := X.keep X.hub

lemma pull_lifts [Fintype κ] {f : κ → X.ι} {inj : Function.Injective f} {L : Set κ} :
    (X.pull f inj).Lifts L ↔ X.Lifts (f '' L) := by
  constructor
  · rintro h ⟨_,b⟩ ⟨j,m,rfl⟩ y a
    obtain ⟨v,n,e⟩ := h (u:=(j,b)) m a
    exact ⟨(f v.1,v.2),⟨v.1,n,rfl⟩,e⟩
  · rintro h ⟨j,b⟩ m y a
    obtain ⟨⟨_,c⟩,⟨k,n,rfl⟩,e⟩ := h (u:=(f j,b)) ⟨j,m,rfl⟩ a
    exact ⟨(k,c),n,e⟩

lemma keep_lifts : (X.keep K).Lifts Set.univ ↔ X.Lifts K := by
  refine pull_lifts.trans ?_
  have e : (Subtype.val : K → X.ι) '' Set.univ = K := by rw [Set.image_univ,Subtype.range_val]
  exact iff_of_eq (congrArg X.Lifts e)

lemma keep_hub (s : X.hub ⊆ K) : Subtype.val '' (X.keep K).hub = X.hub := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,⟨L,h,m⟩,rfl⟩
    exact (pull_lifts.mp h).sub_hub ⟨i,m,rfl⟩
  · intro i m
    refine ⟨⟨i,s m⟩,⟨{j | j.val ∈ X.hub},pull_lifts.mpr ?_,m⟩,rfl⟩
    convert X.lifts_hub using 1
    ext j
    exact ⟨fun ⟨k,n,e⟩ => e ▸ n,fun n => ⟨⟨j,s n⟩,n,rfl⟩⟩

lemma core_lifts (X : Linking Γ) : X.core.Lifts Set.univ := keep_lifts.mpr X.lifts_hub

/-- An isomorphism over one target matches the sets that lift. -/
lemma lifts_equiv {e : X.ι ≃ Y.ι}
    (a : ∀ u v, X.C.Adj u v ↔ Y.C.Adj (e u.1,u.2) (e v.1,v.2))
    (b : ∀ u, Y.loc (e u.1,u.2) = X.loc u) : X.Lifts K ↔ Y.Lifts (e '' K) := by
  constructor
  · rintro h ⟨_,s⟩ ⟨j,m,rfl⟩ y r
    rw [b (j,s)] at r
    obtain ⟨v,n,c,d⟩ := h (u:=(j,s)) m r
    exact ⟨(e v.1,v.2),⟨v.1,n,rfl⟩,(a _ _).mp c,by rwa [b]⟩
  · rintro h ⟨j,s⟩ m y r
    rw [← b] at r
    obtain ⟨⟨_,t⟩,⟨k,n,rfl⟩,c,d⟩ := h (u:=(e j,s)) ⟨j,m,rfl⟩ r
    exact ⟨(k,t),n,(a (j,s) (k,t)).mpr c,by rwa [← b (k,t)]⟩

lemma hub_equiv {e : X.ι ≃ Y.ι}
    (a : ∀ u v, X.C.Adj u v ↔ Y.C.Adj (e u.1,u.2) (e v.1,v.2))
    (b : ∀ u, Y.loc (e u.1,u.2) = X.loc u) (i : X.ι) : i ∈ X.hub ↔ e i ∈ Y.hub := by
  constructor
  · rintro ⟨K,h,m⟩
    exact ⟨_,(lifts_equiv a b).mp h,i,m,rfl⟩
  · rintro ⟨K,h,m⟩
    refine ⟨e ⁻¹' K,(lifts_equiv a b).mpr ?_,m⟩
    rwa [Set.image_preimage_eq _ e.surjective]

theorem Iso.core (h : X.Iso Y) : X.core.Iso Y.core := by
  obtain ⟨e,a,b⟩ := h
  exact ⟨e.subtypeEquiv (hub_equiv a b),fun u v => a (u.1.val,u.2) (v.1.val,v.2),
    fun u => b (u.1.val,u.2)⟩

theorem Iso.lax (h : X.Iso Y) : X.Lax ↔ Y.Lax := by
  obtain ⟨e,a,b⟩ := h
  constructor
  · rintro ⟨i,m⟩; exact ⟨_,(hub_equiv a b i).mp m⟩
  · rintro ⟨i,m⟩; exact ⟨e.symm i,(hub_equiv a b _).mpr (by rwa [e.apply_symm_apply])⟩

theorem Iso.lifts (h : X.Iso Y) : X.Lifts Set.univ ↔ Y.Lifts Set.univ := by
  obtain ⟨e,a,b⟩ := h
  rw [lifts_equiv a b,Set.image_univ,e.surjective.range_eq]

/-- Deleting couples outside the hub does not change it. -/
theorem keep_core (s : X.hub ⊆ K) : (X.keep K).core.Iso X.core := by
  have key (i : K) : i ∈ (X.keep K).hub ↔ i.val ∈ X.hub := by
    rw [← keep_hub s]
    exact ⟨fun m => ⟨i,m,rfl⟩,fun ⟨j,m,e⟩ => Subtype.ext e ▸ m⟩
  refine ⟨⟨fun i => ⟨i.val.val,(key _).mp i.property⟩,
    fun i => ⟨⟨i.val,s i.property⟩,(key _).mpr i.property⟩,fun _ => rfl,fun _ => rfl⟩,
    fun _ _ => Iff.rfl,fun _ => rfl⟩

/-- A coupling that lifts is its own hub. -/
theorem core_self (h : X.Lifts Set.univ) : X.core.Iso X :=
  ⟨⟨Subtype.val,fun i => ⟨i,hub_univ.mpr h ▸ Set.mem_univ i⟩,fun _ => rfl,fun _ => rfl⟩,
    fun _ _ => Iff.rfl,fun _ => rfl⟩

/-! ## Annals proofs -/

lemma lifts_skew : X.Lifts Set.univ ↔ IsSkewFibration X.C (target Γ) X.site := by
  constructor
  · refine fun h => ⟨X.site_hom,fun u s a => ?_⟩
    rw [← loc_adj,X.site_loc] at a
    obtain ⟨v,_,e,n⟩ := h (Set.mem_univ _) a
    exact ⟨v,e,by rwa [← loc_adj,X.site_loc]⟩
  · rintro ⟨_,h⟩ u _ y a
    rw [← X.site_loc] at a
    obtain ⟨s,rfl,k⟩ := loc_neighbour a
    obtain ⟨v,e,n⟩ := h u s k
    exact ⟨v,Set.mem_univ _,e,by rwa [← X.site_loc,loc_adj]⟩

/-- A nonempty linking with skew lifting, as an Annals proof. -/
def proof (X : Linking Γ) (n : Nonempty X.ι) (h : X.Lifts Set.univ) : Annals Γ :=
  X.coupling.toProof ⟨(n.some,false)⟩ (lifts_skew.mp h)

/-- The hub of a lax combinatorial proof is a combinatorial proof. -/
def result (X : Linking Γ) (h : X.Lax) : Annals Γ := X.core.proof h.to_subtype X.core_lifts

end Linking

open Linking

/-- Number the couples of an Annals proof. -/
def ofAnnals (X : Annals Γ) : Linking Γ := (Coupling.ofProof X).linking

variable {X Y : Annals Γ}

lemma ofAnnals_data (X : Annals Γ) : (ofAnnals X).coupling.toData.Iso X.toData :=
  (Coupling.ofProof X).linking_iso

theorem ofAnnals_iso : (ofAnnals X).Iso (ofAnnals Y) ↔ X.toData.Iso Y.toData := by
  rw [← coupling_iso]
  exact ⟨fun h => iso_trans (iso_symm (ofAnnals_data X)) (iso_trans h (ofAnnals_data Y)),
    fun h => iso_trans (ofAnnals_data X) (iso_trans h (iso_symm (ofAnnals_data Y)))⟩

lemma ofAnnals_live (X : Annals Γ) : Nonempty (ofAnnals X).ι := by
  obtain ⟨φ,_⟩ := ofAnnals_data X
  exact ⟨(φ.symm X.isCograph.1.some : Token (ofAnnals X).ι).1⟩

theorem ofAnnals_lifts (X : Annals Γ) : (ofAnnals X).Lifts Set.univ := by
  rw [lifts_skew]
  refine ⟨site_hom _,fun u s a => ?_⟩
  obtain ⟨φ,adj,_,over⟩ := ofAnnals_data X
  have k (v : Token (ofAnnals X).ι) : (ofAnnals X).site v = X.h (φ v) := (over v).symm
  rw [k u] at a
  obtain ⟨w,e,n⟩ := X.isSkewFibration.2 _ _ a
  obtain ⟨v,rfl⟩ := φ.surjective w
  exact ⟨v,(adj _ _).mpr e,by rwa [k v]⟩

lemma ofAnnals_lax (X : Annals Γ) : (ofAnnals X).Lax :=
  let ⟨i⟩ := ofAnnals_live X
  ⟨i,(ofAnnals_lifts X).sub_hub (Set.mem_univ i)⟩

theorem ofAnnals_proof (X : Linking Γ) (n : Nonempty X.ι) (h : X.Lifts Set.univ) :
    (ofAnnals (X.proof n h)).Iso X := X.linking_iso

theorem ofAnnals_result (X : Linking Γ) (h : X.Lax) : (ofAnnals (X.result h)).Iso X.core :=
  ofAnnals_proof _ _ _

end PWS.LKStar.Hughes
