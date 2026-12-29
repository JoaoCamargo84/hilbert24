import ProofsWithoutSyntax.LKStarHughesState

/-!
# Runs up to isomorphism and renaming

A run can be repeated on every isomorphic state, and on every state that
uses other addresses for its cuts.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)

variable {Γ Γ' Ω : ASeq} {ρ : Addr → Addr} {s s' t : State} {c z : Addr} {A B : Formula}

namespace Linking

variable {X : Linking Γ} {X' : Linking Γ'}

/-- Skew lifting only looks at the formulas of the roots in use. -/
lemma fails_renames (m : Match X X') (d : ∀ u, X'.loc (m.tok u) = ren ρ (X.loc u))
    (root : ∀ z, Γ z ≠ none → Γ' (ρ z) = Γ z) (K : Set X.ι) (i : X.ι) :
    X.Fails K i ↔ X'.Fails (m.e '' K) (m.e i) := by
  have key (u : Token X.ι) (q) : (raw Γ').Adj (X'.loc (m.tok u)) (ρ (X.loc u).1,q) ↔
      (raw Γ).Adj (X.loc u) ((X.loc u).1,q) := by
    obtain ⟨A,h,_⟩ := X.leaf u
    rw [d,raw_at (l:=ren ρ (X.loc u)) ((root _ (by rw [h]; simp)).trans h),raw_at h]
    exact and_congr (iff_of_true rfl rfl) Iff.rfl
  constructor
  · rintro ⟨b,⟨w,q⟩,a,f⟩
    obtain rfl : (X.loc (i,b)).1 = w := a.1
    refine ⟨b,(ρ (X.loc (i,b)).1,q),(key (i,b) q).mpr a,?_⟩
    rintro ⟨_,t⟩ ⟨k,n,rfl⟩ e
    have e : X.C.Adj (i,b) (k,t) := (m.adj (i,b) (k,t)).mpr e
    have r := f (k,t) n e
    have o : (X.loc (i,b)).1 = (X.loc (k,t)).1 := (X.hom e).1
    rw [o] at r ⊢
    exact (key (k,t) q).mpr r
  · rintro ⟨b,⟨w,q⟩,a,f⟩
    have o : ρ (X.loc (i,b)).1 = w := (congrArg Prod.fst (d (i,b))).symm.trans a.1
    subst o
    refine ⟨b,((X.loc (i,b)).1,q),(key (i,b) q).mp a,?_⟩
    rintro ⟨k,t⟩ n e
    have r := f (m.e k,t) ⟨k,n,rfl⟩ ((m.adj (i,b) (k,t)).mp e)
    have o : (X.loc (i,b)).1 = (X.loc (k,t)).1 := (X.hom e).1
    rw [o] at r ⊢
    exact (key (k,t) q).mp r

lemma lifts_renames (m : Match X X') (d : ∀ u, X'.loc (m.tok u) = ren ρ (X.loc u))
    (root : ∀ z, Γ z ≠ none → Γ' (ρ z) = Γ z) (K : Set X.ι) :
    X.Lifts K ↔ X'.Lifts (m.e '' K) := by
  rw [lifts_iff,lifts_iff,Set.forall_mem_image]
  exact forall_congr' fun i => imp_congr_right fun _ => not_congr (fails_renames m d root K i)

theorem core_renames (r : X.Renames ρ X') (root : ∀ z, Γ z ≠ none → Γ' (ρ z) = Γ z) :
    X.core.Renames ρ X'.core := by
  obtain ⟨m,d⟩ := r
  refine keep_renames m d fun i => ⟨?_,?_⟩
  · rintro ⟨K,h,n⟩
    exact ⟨_,(lifts_renames m d root K).mp h,i,n,rfl⟩
  · rintro ⟨K,h,n⟩
    refine ⟨m.e ⁻¹' K,(lifts_renames m d root _).mpr ?_,n⟩
    rwa [Set.image_preimage_eq _ m.e.surjective]

end Linking

/-- s' is s with its roots renamed by ρ. -/
structure Alike (ρ : Addr → Addr) (s s' : State) : Prop where
  root : ∀ z, s.Γ z ≠ none → s'.Γ (ρ z) = s.Γ z
  inj : ∀ z w, s.Γ z ≠ none → s.Γ w ≠ none → ρ z = ρ w → z = w
  down : ∀ c ∈ s.cuts, ∀ p, ρ (p ++ c) = p ++ ρ c
  cuts : ∀ d, d ∈ s'.cuts ↔ ∃ c ∈ s.cuts, ρ c = d
  iso : s.X.Renames ρ s'.X

namespace Alike

lemma of_iso {X X' : Linking Γ} {K : Finset Addr} (h : X.Iso X') :
    Alike id ⟨Γ,K,X⟩ ⟨Γ,K,X'⟩ :=
  ⟨fun _ _ => rfl,fun _ _ _ _ e => e,fun _ _ _ => rfl,fun d => ⟨fun m => ⟨d,m,rfl⟩,
    fun ⟨_,m,e⟩ => e ▸ m⟩,Linking.renames_id.mpr h⟩

variable (a : Alike ρ s s')
include a

lemma follows (o : s.Ok) (o' : s'.Ok) (m : c ∈ s.cuts) : Linking.Follows ρ s.Γ c (ρ c) := by
  have f' := o'.fresh ((a.cuts _).mpr ⟨c,m,rfl⟩)
  refine ⟨fun z n => ⟨a.inj z c n (o.live m),fun e => e ▸ rfl⟩,a.down c m [0],a.down c m [1],
    fun z n e => ?_,fun z n e => ?_⟩
  · exact n ((a.root z n).symm.trans (e ▸ f'.low))
  · exact n ((a.root z n).symm.trans (e ▸ f'.high))

lemma compound {t' : State} (o : s.Ok) (o' : s'.Ok) (m : c ∈ s.cuts)
    (out : t.Γ = split s.Γ c (conj A A.dual) (conj B B.dual))
    (cuts : t.cuts = insert (0 :: c) (insert (1 :: c) (s.cuts.erase c)))
    (out' : t'.Γ = split s'.Γ (ρ c) (conj A A.dual) (conj B B.dual))
    (cuts' : t'.cuts = insert (0 :: ρ c) (insert (1 :: ρ c) (s'.cuts.erase (ρ c))))
    (iso : t.X.Renames ρ t'.X) : Alike ρ t t' := by
  have w := a.follows o o' m
  have off {z} (n : z ≠ c) (l : s.Γ z ≠ none) :
      split s'.Γ (ρ c) (conj A A.dual) (conj B B.dual) (ρ z) = s.Γ z := by
    rw [split_off (mt (w.only z l).mp n) ⟨w.notLow z l,w.notHigh z l⟩]
    exact a.root z l
  refine ⟨?_,?_,?_,?_,iso⟩
  · intro z n
    rw [out] at n ⊢
    rw [out']
    rcases Linking.split_live n with rfl|rfl|⟨p,q⟩
    · rw [w.low,split_low,split_low]
    · rw [w.high,split_high,split_high]
    · rw [off p q,split_off p ((o.fresh m).off q)]
  · intro z y n k e
    rw [out] at n k
    rcases Linking.split_live n with rfl|rfl|⟨p,q⟩ <;>
      rcases Linking.split_live k with rfl|rfl|⟨p',q'⟩
    · rfl
    · rw [w.low,w.high] at e; simp at e
    · exact (w.notLow _ q' (e.symm.trans w.low)).elim
    · rw [w.low,w.high] at e; simp at e
    · rfl
    · exact (w.notHigh _ q' (e.symm.trans w.high)).elim
    · exact (w.notLow _ q (e.trans w.low)).elim
    · exact (w.notHigh _ q (e.trans w.high)).elim
    · exact a.inj z y q q' e
  · intro d k p
    rw [cuts,Finset.mem_insert,Finset.mem_insert] at k
    rcases k with rfl|rfl|k
    · rw [w.low,List.append_cons,a.down c m,List.append_cons p 0 (ρ c)]
    · rw [w.high,List.append_cons,a.down c m,List.append_cons p 1 (ρ c)]
    · exact a.down d (Finset.mem_of_mem_erase k) p
  · intro d
    rw [cuts',cuts]
    simp only [Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro (rfl|rfl|⟨n,k⟩)
      · exact ⟨_,.inl rfl,w.low⟩
      · exact ⟨_,.inr (.inl rfl),w.high⟩
      · obtain ⟨e,k',rfl⟩ := (a.cuts d).mp k
        exact ⟨e,.inr (.inr ⟨fun q => n (q ▸ rfl),k'⟩),rfl⟩
    · rintro ⟨e,rfl|rfl|⟨n,k⟩,rfl⟩
      · exact .inl w.low
      · exact .inr (.inl w.high)
      · exact .inr (.inr ⟨mt (w.only e (o.live k)).mp n,(a.cuts _).mpr ⟨e,k,rfl⟩⟩)

theorem cut (o : s.Ok) (o' : s'.Ok) (m : c ∈ s.cuts) (h : Cut s c t) :
    ∃ t', Cut s' (ρ c) t' ∧ Alike ρ t t' := by
  have m' := (a.cuts _).mpr ⟨c,m,rfl⟩
  have w := a.follows o o' m
  have same := a.root c (o.live m)
  cases h with
  | orAnd A B f h out cuts iso =>
    refine ⟨⟨_,_,s'.X.reduceOr (o'.fresh m') (same.trans h)⟩,
      .orAnd A B (o'.fresh m') (same.trans h) rfl rfl (Linking.Iso.refl _),
      a.compound o o' m out cuts rfl rfl ?_⟩
    exact (Linking.reduceOr_renames a.iso f _ h _ w).iso_left (Linking.Iso.symm iso)
  | andOr A B f h out cuts iso =>
    refine ⟨⟨_,_,s'.X.reduceAnd (o'.fresh m') (same.trans h)⟩,
      .andOr A B (o'.fresh m') (same.trans h) rfl rfl (Linking.Iso.refl _),
      a.compound o o' m out cuts rfl rfl ?_⟩
    exact (Linking.reduceAnd_renames a.iso f _ h _ w).iso_left (Linking.Iso.symm iso)
  | literal x b side h out cuts iso =>
    refine ⟨⟨_,_,s'.X.literal (same.trans h) side⟩,
      .literal x b side (same.trans h) rfl rfl (Linking.Iso.refl _),?_,?_,?_,?_,
      (Linking.literal_renames a.iso h _ w.only side).iso_left (Linking.Iso.symm iso)⟩
    · intro z n
      rw [out] at n ⊢
      have k : z ≠ c := by rintro rfl; simp at n
      rw [Function.update_of_ne k] at n ⊢
      dsimp only
      rw [Function.update_of_ne (mt (w.only z n).mp k)]
      exact a.root z n
    · intro z y n k
      rw [out] at n k
      refine a.inj z y ?_ ?_
      · by_cases e : z = c
        · subst e; exact o.live m
        · rwa [Function.update_of_ne e] at n
      · by_cases e : y = c
        · subst e; exact o.live m
        · rwa [Function.update_of_ne e] at k
    · intro d k
      rw [cuts] at k
      exact a.down d (Finset.mem_of_mem_erase k)
    · intro d
      change d ∈ s'.cuts.erase (ρ c) ↔ _
      rw [cuts]
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨n,k⟩
        obtain ⟨e,k',rfl⟩ := (a.cuts d).mp k
        exact ⟨e,⟨fun q => n (q ▸ rfl),k'⟩,rfl⟩
      · rintro ⟨e,⟨n,k⟩,rfl⟩
        exact ⟨mt (w.only e (o.live k)).mp n,(a.cuts _).mpr ⟨e,k,rfl⟩⟩

theorem reduce (o : s.Ok) (o' : s'.Ok) (h : Reduce s t) : ∃ t', Reduce s' t' ∧ Alike ρ t t' := by
  obtain ⟨c,m,h⟩ := h
  obtain ⟨t',h',b⟩ := a.cut o o' m h
  exact ⟨t',⟨_,(a.cuts _).mpr ⟨c,m,rfl⟩,h'⟩,b⟩

theorem collect (h : Collects s t) : ∃ t', Collects s' t' ∧ Alike ρ t t' := by
  obtain ⟨Θ,K,Y⟩ := t
  obtain ⟨out,cuts,i,f,iso⟩ := h
  cases out
  cases cuts
  obtain ⟨m,d⟩ := a.iso
  refine ⟨⟨s'.Γ,s'.cuts,s'.X.keep {m.e i}ᶜ⟩,⟨rfl,rfl,m.e i,?_,Linking.Iso.refl _⟩,
    a.root,a.inj,a.down,a.cuts,?_⟩
  · have := (Linking.fails_renames m d a.root _ i).mp f
    rwa [Set.image_univ,m.e.surjective.range_eq] at this
  · refine Linking.Renames.iso_left (Linking.Iso.symm iso) (Linking.keep_renames m d fun k => ?_)
    exact not_congr m.e.injective.eq_iff.symm

theorem step (o : s.Ok) (o' : s'.Ok) (h : Step s t) : ∃ t', Step s' t' ∧ Alike ρ t t' := by
  rcases h with h|h
  · obtain ⟨t',k,b⟩ := a.reduce o o' h
    exact ⟨t',.inl k,b⟩
  · obtain ⟨t',k,b⟩ := a.collect h
    exact ⟨t',.inr k,b⟩

theorem run (o : s.Ok) (o' : s'.Ok) (h : Run s t) :
    ∃ t', Run s' t' ∧ Alike ρ t t' ∧ t.Ok ∧ t'.Ok ∧ t.rest = s.rest := by
  induction h with
  | refl => exact ⟨s',.refl,a,o,o',rfl⟩
  | tail _ h ih =>
    obtain ⟨u,r,b,p,p',e⟩ := ih
    obtain ⟨v,k,d⟩ := b.step p p' h
    exact ⟨v,r.tail k,d,(h.ok p).1,(k.ok p').1,(h.ok p).2.trans e⟩

theorem reduces (o : s.Ok) (o' : s'.Ok) (h : Relation.ReflTransGen Reduce s t) :
    ∃ t', Relation.ReflTransGen Reduce s' t' ∧ Alike ρ t t' ∧ t.Ok ∧ t'.Ok ∧ t.rest = s.rest := by
  induction h with
  | refl => exact ⟨s',.refl,a,o,o',rfl⟩
  | tail _ h ih =>
    obtain ⟨u,r,b,p,p',e⟩ := ih
    obtain ⟨v,k,d⟩ := b.reduce p p' h
    exact ⟨v,r.tail k,d,(Step.ok (.inl h) p).1,(Step.ok (.inl k) p').1,
      (Step.ok (.inl h) p).2.trans e⟩

omit a in
lemma no_cuts (b : Alike ρ s s') (h : s.cuts = ∅) : s'.cuts = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun d m => ?_
  obtain ⟨c,k,_⟩ := (b.cuts d).mp m
  rw [h] at k
  exact Finset.notMem_empty c k

/-- Normal forms do not depend on the addresses of the cuts, and only on
the isomorphism class of the coupling. -/
theorem outcome (o : s.Ok) (o' : s'.Ok) (fix : ∀ z, s.rest z ≠ none → ρ z = z) {Z : Annals Ω}
    (h : Outcome s Z) : Outcome s' Z := by
  obtain ⟨t,r,⟨n,l⟩,i⟩ := h
  obtain ⟨t',r',b,_,_,e⟩ := a.run o o' r
  refine ⟨t',r',⟨b.no_cuts n,?_⟩,?_⟩
  · obtain ⟨m,d⟩ := b.iso
    have := (Linking.lifts_renames m d b.root _).mp l
    rwa [Set.image_univ,m.e.surjective.range_eq] at this
  · refine Linking.Iso.trans (Linking.Iso.symm (b.iso.iso fun z k => fix z ?_)) i
    rwa [← e,State.rest_empty n]

theorem late (o : s.Ok) (o' : s'.Ok) (fix : ∀ z, s.rest z ≠ none → ρ z = z) {Z : Annals Ω}
    (h : Late s Z) : Late s' Z := by
  obtain ⟨t,r,n,i⟩ := h
  obtain ⟨t',r',b,_,_,e⟩ := a.reduces o o' r
  refine ⟨t',r',b.no_cuts n,?_⟩
  refine Linking.Iso.trans (Linking.Iso.symm ((Linking.core_renames b.iso b.root).iso
    fun z k => fix z ?_)) i
  rwa [← e,State.rest_empty n]

end Alike

end PWS.LKStar.Hughes
