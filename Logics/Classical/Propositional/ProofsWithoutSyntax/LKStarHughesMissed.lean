import ProofsWithoutSyntax.LKStarHughesAgree
import ProofsWithoutSyntax.LKStarHughesTiming

/-!
# A literal cut with an unused port

If at most one input uses the cut literal, every result of Hughes's reduction
is a number of copies of one coupling, and that number depends on when
garbage is collected. G8a returns the input that misses the cut.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Atomic (Port Allowed compose)
open Image (Annals rootsOf)

variable {Γ Δ Ω Θ : ASeq} {i j c : Addr} {x : ℕ} {s : Bool} {κ : Type}

namespace Linking

variable {X : Linking Γ} {Y : Linking Δ} {A B C D : Linking Ω}

/-- No couple of X touches the root i. -/
def Misses (X : Linking Γ) (i : Addr) : Prop := ∀ u, (X.loc u).1 ≠ i

lemma misses_iff : X.Misses i ↔ ¬ X.Reaches Set.univ i :=
  ⟨fun h ⟨u,_,e⟩ => h u e,fun h u e => h ⟨u,trivial,e⟩⟩

lemma Misses.hits (h : X.Misses i) : IsEmpty (X.hits i s) := ⟨fun k => h _ k.property⟩

lemma Misses.keep (h : X.Misses i) (K : Set X.ι) : (X.keep K).Misses i :=
  fun u => h (u.1.val,u.2)

lemma Misses.through (h : X.Misses i) : X.through i s = 0 :=
  Fintype.card_eq_zero_iff.mpr h.hits

lemma mix_exchange (A B C D : Linking Ω) :
    ((A.mix B).mix (C.mix D)).Iso ((A.mix D).mix (C.mix B)) := by
  refine (mix_assoc _ _ _).trans (.trans (mix_congr (.refl _) ?_) (mix_assoc _ _ _).symm)
  refine (mix_comm _ _).trans (.trans ?_ (mix_assoc _ _ _))
  exact mix_congr (mix_comm _ _) (.refl _)

/-- An insertion without copies leaves the loose couples of X. -/
lemma insert_empty (g : Facing Γ Δ Ω i j x s) (h : IsEmpty (X.hits i s × Y.ι)) :
    (X.insert Y g).Iso (X.rest i g.left) := by
  let e : Slots X Y (X.hits i s) ≃ {k | ∀ b, (X.loc (k,b)).1 ≠ i} :=
    (Equiv.sumEmpty _ _).trans (Equiv.subtypeEquivRight fun k => loose_iff g.first k)
  refine ⟨e,?_,?_⟩
  · rintro ⟨k|k,a⟩ ⟨l|l,b⟩
    · exact Iff.rfl
    · exact (h.false l).elim
    · exact (h.false k).elim
    · exact (h.false k).elim
  · rintro ⟨k|k,a⟩
    · rfl
    · exact (h.false k).elim

/-- A coupling that misses j is all second half. -/
def Halves.missing (h : Y.Misses j) (w : Within Δ Ω j) :
    Halves Y j (void Δ) j (Y.rest j w) where
  e := (Equiv.emptySum _ _).trans (Equiv.subtypeUnivEquiv fun k b => h (k,b))
  left := fun u => u.1.elim
  right := fun _ _ => Iff.rfl
  cross := fun u => u.1.elim
  port := fun u => u.1.elim
  over := fun u => u.1.elim
  free := fun _ => h _
  keeps := fun _ => rfl

/-- If Y misses the cut, f1[f2] has one copy of the leftovers more than X has
cut couples. -/
theorem missed_first (g : Facing Γ Δ Ω i j x s) (h : Y.Misses j) : (X.reduct Y g).core.Iso
    (copies (Option (X.hits i s)) ((extras X i g.left).mix (extras Y j g.right))) := by
  have none : IsEmpty (X.hits i s × (void Δ).ι) := ⟨fun k => (inferInstance :
    IsEmpty (void Δ).ι).false k.2⟩
  have ev : IsEmpty (void Ω).ι := inferInstance
  have a : (X.insert Y g).Iso ((X.rest i g.left).mix (copies (X.hits i s) (Y.rest j g.right))) :=
    (insert_halves (Halves.whole X i) (Halves.missing h g.right) g g).trans
      (mix_congr (insert_empty g none) (mix_empty _ ev))
  have b := a.core.trans ((mix_core _ _).trans (mix_congr (.refl _) (copies_core _)))
  refine (reduct_core g).trans ((mix_congr b (.refl _)).trans ?_)
  refine (mix_exchange _ _ _ _).trans (.trans ?_ (copies_option _).symm)
  exact mix_congr (.refl _) (copies_mix _ _).symm

/-- If X misses the cut, f1[f2] has the leftovers once. -/
theorem missed_second (g : Facing Γ Δ Ω i j x s) (h : X.Misses i) : (X.reduct Y g).core.Iso
    ((extras X i g.left).mix (extras Y j g.right)) := by
  have none : IsEmpty (X.hits i s) := h.hits
  refine (reduct_core g).trans (mix_congr (insert_empty g ⟨fun k => none.false k.1⟩).core ?_)
  exact empty_mix _ ⟨fun k => none.false k.1⟩

/-! ## Collecting before the reduction -/

lemma rest_keep (w : Within Γ Ω i) (K : Set X.ι) :
    ((X.keep K).rest i w).Iso ((X.rest i w).keep {k | k.val ∈ K}) :=
  ⟨⟨fun k => ⟨⟨k.val.val,k.property⟩,k.val.property⟩,
    fun k => ⟨⟨k.val.val,k.property⟩,k.val.property⟩,fun _ => rfl,fun _ => rfl⟩,
    fun _ _ => Iff.rfl,fun _ => rfl⟩

/-- Garbage collection on the encoding keeps the leftovers of both inputs. -/
lemma extras_keep (w : Within Γ Ω i) {K : Set X.ι}
    (h : Subtype.val '' (X.rest i w).hub ⊆ K) : (extras (X.keep K) i w).Iso (extras X i w) :=
  (rest_keep w K).core.trans (keep_core fun k m => h ⟨k,m,rfl⟩)

lemma leftovers_hub (f : Compound.Frame Γ Δ Ω i j (lit x s)) (h : Clear Ω c) :
    both (Subtype.val '' (X.rest i (frame_facing f).left).hub)
      (Subtype.val '' (Y.rest j (frame_facing f).right).hub) ⊆ (X.encode Y f h).hub := by
  refine Lifts.sub_hub (encode_lifts.mpr ⟨rest_lifts.mp (lifts_hub _),
    rest_lifts.mp (lifts_hub _),iff_of_false ?_ ?_⟩)
  · rintro ⟨u,⟨k,_,e⟩,r⟩; exact k.property u.2 (by rw [e]; exact r)
  · rintro ⟨u,⟨k,_,e⟩,r⟩; exact k.property u.2 (by rw [e]; exact r)

/-- A set of couples that always fail can be deleted. -/
lemma kept_without {S : Linking Θ} (D : Finset S.ι) (h : ∀ d ∈ D, ∀ K, S.Fails K d) :
    Kept S {k | k ∉ D} := by
  induction D using Finset.induction_on with
  | empty => convert Relation.ReflTransGen.refl; simp
  | insert d D n ih =>
    refine (ih fun e m => h e (Finset.mem_insert_of_mem m)).tail
      ⟨d,n,h d (Finset.mem_insert_self d D) _,?_⟩
    ext k
    simp only [Set.mem_ofPred_eq,Finset.mem_insert,Set.mem_sdiff,Set.mem_singleton_iff,not_or]
    exact and_comm

lemma through_keep (X : Linking Γ) (K : Set X.ι) : (X.keep K).through i s =
    (Finset.univ.filter fun k => k ∈ X.hits i s ∧ k ∈ K).card := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr ⟨fun k => ⟨k.val.val,k.property,k.val.property⟩,
    fun k => ⟨⟨k.val,k.property.2⟩,k.property.1⟩,fun _ => rfl,fun _ => rfl⟩

lemma through_filter (X : Linking Γ) (i : Addr) (s : Bool) :
    X.through i s = (Finset.univ.filter fun k => k ∈ X.hits i s).card :=
  Fintype.card_subtype _

lemma keep_le (X : Linking Γ) (K : Set X.ι) : (X.keep K).through i s ≤ X.through i s := by
  rw [through_keep,through_filter]
  exact Finset.card_le_card fun k m => by
    rw [Finset.mem_filter] at m ⊢
    exact ⟨m.1,m.2.1⟩

/-- Any number of cut couples can be left. -/
lemma leave (X : Linking Γ) {k : ℕ} (h : k ≤ X.through i s) : ∃ D : Finset X.ι,
    (∀ d ∈ D, d ∈ X.hits i s) ∧ (X.keep {k | k ∉ D}).through i s = k := by
  obtain ⟨D,sub,card⟩ := Finset.exists_subset_card_eq
    (s:=Finset.univ.filter fun k => k ∈ X.hits i s) (n:=X.through i s - k)
    (by rw [← through_filter]; omega)
  refine ⟨D,fun d m => (Finset.mem_filter.mp (sub m)).2,?_⟩
  have e : (X.keep {k | k ∉ D}).through i s =
      ((Finset.univ.filter fun k => k ∈ X.hits i s) \ D).card :=
    (through_keep X _).trans (congrArg Finset.card (by ext k; simp))
  rw [e,Finset.card_sdiff_of_subset sub,card,← through_filter]
  omega

lemma copies_fin (U : Linking Ω) {k : ℕ} (h : X.through i s = k) :
    (copies (Option (X.hits i s)) U).Iso (copies (Fin (k + 1)) U) := by
  have e : Fintype.card (Option (X.hits i s)) = Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact congrArg (· + 1) h
  exact copies_congr (Fintype.equivOfCardEq e) (.refl _)

lemma copies_single (U : Linking Ω) {k : ℕ} (h : k = 0) : (copies (Fin (k + 1)) U).Iso U := by
  subst h
  exact copies_one (κ:=Fin 1) U

lemma copies_card [Fintype κ] (U : Linking Ω) :
    Fintype.card (copies κ U).ι = Fintype.card κ * Fintype.card U.ι := Fintype.card_prod _ _

lemma extras_missing (l : Y.Lifts Set.univ) (h : Y.Misses j) (w : Within Δ Ω j) :
    (extras Y j w).Iso (Y.rest j w) := by
  refine core_self (rest_lifts.mpr ?_)
  convert l using 1
  exact Set.eq_univ_iff_forall.mpr fun k => ⟨⟨k,fun b => h (k,b)⟩,trivial,rfl⟩

end Linking

open Linking

/-! ## All results -/

variable {f : Compound.Frame Γ Δ Ω i j (lit x s)} {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}

/-- The parts of P and Q that avoid the cut literal and lift alone. -/
def leftovers (f : Compound.Frame Γ Δ Ω i j (lit x s)) (P : Annals Γ) (Q : Annals Δ) :
    Linking Ω := (extras (ofAnnals P) i (frame_facing f).left).mix
      (extras (ofAnnals Q) j (frame_facing f).right)

lemma misses (P : Annals Γ) (h : ¬ Meets P i) : (ofAnnals P).Misses i :=
  misses_iff.mpr (mt (ofAnnals_reaches P i).mp h)

lemma kept_leftovers {h : Clear Ω c} {K : Set ((ofAnnals P).encode (ofAnnals Q) f h).ι}
    (k : ((ofAnnals P).encode (ofAnnals Q) f h).hub ⊆ K) :
    (extras ((ofAnnals P).keep (Sum.inl ⁻¹' K)) i (frame_facing f).left).Iso
        (extras (ofAnnals P) i (frame_facing f).left) ∧
      (extras ((ofAnnals Q).keep (Sum.inr ⁻¹' K)) j (frame_facing f).right).Iso
        (extras (ofAnnals Q) j (frame_facing f).right) := by
  have a := (leftovers_hub (X:=ofAnnals P) (Y:=ofAnnals Q) f h).trans k
  exact ⟨extras_keep _ fun l m => a (show Sum.inl l ∈ both _ _ from m),
    extras_keep _ fun l m => a (show Sum.inr l ∈ both _ _ from m)⟩

/-- Every result if Q misses the cut literal. -/
theorem missed_right (hQ : ¬ Meets Q j) (h : Clear Ω c) : Eliminate f P Q Z ↔
    ∃ k ≤ (ofAnnals P).through i s, (copies (Fin (k + 1)) (leftovers f P Q)).Iso (ofAnnals Z) := by
  have mQ := misses Q hQ
  rw [eliminate_literal f h]
  constructor
  · rintro ⟨K,k,e⟩
    obtain ⟨a,b⟩ := kept_leftovers (collects_keep k)
    rcases e with e|e
    · refine ⟨((ofAnnals P).keep (Sum.inl ⁻¹' K)).through i s,keep_le _ _,?_⟩
      refine .trans ?_ ((missed_first (frame_facing f) (mQ.keep _)).symm.trans e)
      exact (copies_congr (Equiv.refl _) (mix_congr a b).symm).trans (copies_fin _ rfl).symm
    · refine ⟨0,Nat.zero_le _,(copies_single _ rfl).trans ?_⟩
      refine .trans ?_ ((missed_second (frame_facing f).swap (mQ.keep _)).symm.trans e)
      exact (mix_congr a b).symm.trans (mix_comm _ _)
  · rintro ⟨k,le,e⟩
    obtain ⟨D,hits,card⟩ := leave (ofAnnals P) le
    let E : Finset ((ofAnnals P).encode (ofAnnals Q) f h).ι := D.map ⟨Sum.inl,Sum.inl_injective⟩
    have r : Kept ((ofAnnals P).encode (ofAnnals Q) f h) {k | k ∉ E} := by
      refine kept_without E fun d m K => ?_
      obtain ⟨a,n,rfl⟩ := Finset.mem_map.mp m
      exact encode_fails (misses_iff.mp mQ) (u:=(a,s)) (hits a n)
    obtain ⟨a,b⟩ := kept_leftovers (collects_keep r)
    refine ⟨_,r,.inl ?_⟩
    have pre : (Sum.inl ⁻¹' {k | k ∉ E} : Set (ofAnnals P).ι) = {k | k ∉ D} := by
      ext k
      refine not_congr (Finset.mem_map.trans ⟨?_,fun m => ⟨k,m,rfl⟩⟩)
      rintro ⟨l,m,e⟩
      exact Sum.inl_injective e ▸ m
    refine (missed_first (frame_facing f) (mQ.keep _)).trans (.trans ?_ e)
    refine (copies_fin _ ?_).trans (copies_congr (Equiv.refl _) (mix_congr a b))
    exact (congrArg (fun K => ((ofAnnals P).keep K).through i s) pre).trans card

/-- Every result if P misses the cut literal. -/
theorem missed_left (hP : ¬ Meets P i) (h : Clear Ω c) : Eliminate f P Q Z ↔
    ∃ k ≤ (ofAnnals Q).through j (!s),
      (copies (Fin (k + 1)) (leftovers f P Q)).Iso (ofAnnals Z) := by
  have mP := misses P hP
  rw [eliminate_literal f h]
  constructor
  · rintro ⟨K,k,e⟩
    obtain ⟨a,b⟩ := kept_leftovers (collects_keep k)
    rcases e with e|e
    · refine ⟨0,Nat.zero_le _,(copies_single _ rfl).trans ?_⟩
      exact (mix_congr a b).symm.trans
        ((missed_second (frame_facing f) (mP.keep _)).symm.trans e)
    · refine ⟨((ofAnnals Q).keep (Sum.inr ⁻¹' K)).through j (!s),keep_le _ _,?_⟩
      refine .trans ?_ ((missed_first (frame_facing f).swap (mP.keep _)).symm.trans e)
      exact (copies_congr (Equiv.refl _) ((mix_congr a b).symm.trans (mix_comm _ _))).trans
        (copies_fin _ rfl).symm
  · rintro ⟨k,le,e⟩
    obtain ⟨D,hits,card⟩ := leave (ofAnnals Q) le
    let E : Finset ((ofAnnals P).encode (ofAnnals Q) f h).ι := D.map ⟨Sum.inr,Sum.inr_injective⟩
    have r : Kept ((ofAnnals P).encode (ofAnnals Q) f h) {k | k ∉ E} := by
      refine kept_without E fun d m K => ?_
      obtain ⟨a,n,rfl⟩ := Finset.mem_map.mp m
      exact encode_fails_right (misses_iff.mp mP) (u:=(a,!s)) (hits a n)
    obtain ⟨a,b⟩ := kept_leftovers (collects_keep r)
    refine ⟨_,r,.inr ?_⟩
    have pre : (Sum.inr ⁻¹' {k | k ∉ E} : Set (ofAnnals Q).ι) = {k | k ∉ D} := by
      ext k
      refine not_congr (Finset.mem_map.trans ⟨?_,fun m => ⟨k,m,rfl⟩⟩)
      rintro ⟨l,m,e⟩
      exact Sum.inr_injective e ▸ m
    refine (missed_first (frame_facing f).swap (mP.keep _)).trans (.trans ?_ e)
    refine (copies_fin _ ?_).trans
      (copies_congr (Equiv.refl _) ((mix_comm _ _).trans (mix_congr a b)))
    exact (congrArg (fun K => ((ofAnnals Q).keep K).through j (!s)) pre).trans card

end PWS.LKStar.Hughes
