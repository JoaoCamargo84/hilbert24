import ProofsWithoutSyntax.LKStarUnweakened
import ProofsWithoutSyntax.LKStarHughesMixFree
import ProofsWithoutSyntax.LKStarHughesFew

/-!
# Derivations without weakening

LK* weakens only by its two default rules for disjunction. The Annals proofs of the derivations
without these rules are exactly those with `JoinOK` and `Unweakened`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT URule unOp andOp mixOp)
open Weak (WPT WProves)
open Hughes (Holds un_holds and_holds mix_holds and_premises net_live)

variable {ι : Type} {Γ : ASeq} {A B : Formula} {x z : Addr} {t : PT} {N : NetAt ι} {p : WPT}
  {X Y : Annals Γ}

/-! ## Trees of a derivation -/

def WholeV (v : Val ι) : Prop := Whole v.1 v.2

/-- No default rule occurs. -/
def NoDefault : PT → Prop
  | .ax _ _ _ => True
  | .un (.or₀ _) _ _ => False
  | .un (.or₁ _) _ _ => False
  | .un .or₂ _ t => NoDefault t
  | .un .ctr _ t => NoDefault t
  | .and _ l r => NoDefault l ∧ NoDefault r
  | .mix l r => NoDefault l ∧ NoDefault r

/-- Whole trees, where the two default rules are ignored. It agrees with `Whole` on the
conclusions of the other two unary rules. -/
lemma whole_sum {v w u : Val ι} (h : Perm.ctrVal v w = some u) :
    WholeV u ↔ WholeV v ∧ WholeV w := by
  obtain ⟨A,s⟩ := v
  obtain ⟨B,t⟩ := w
  by_cases e : B = A
  · subst B
    cases A with
    | lit a b =>
      simp only [Perm.ctrVal,↓reduceDIte,Perm.plusTree] at h
      obtain rfl := Option.some.inj h
      exact iff_of_true trivial ⟨trivial,trivial⟩
    | disj => simp [Perm.ctrVal,Perm.plusTree] at h
    | conj A B =>
      simp only [Perm.ctrVal,↓reduceDIte,Perm.plusTree] at h
      obtain rfl := Option.some.inj h
      change (∀ w ∈ Expansion.terms s + Expansion.terms t,_) ↔ _
      simp only [Multiset.mem_add]
      exact ⟨fun h => ⟨fun w m => h w (.inl m),fun w m => h w (.inr m)⟩,
        fun h w m => m.elim (h.1 w) (h.2 w)⟩
  · simp [Perm.ctrVal,e] at h

/-- The value of a rule is whole iff the values that it uses are. -/
lemma whole_net {r : URule} (n : ∀ C, r ≠ .or₀ C ∧ r ≠ .or₁ C) {u : Val ι}
    (e : r.net x N = some u) :
    WholeV u ↔ ∀ z ∈ r.digits.map (· :: x), ∀ v, N z = some v → WholeV v := by
  cases r with
  | or₀ B => exact ((n B).1 rfl).elim
  | or₁ A => exact ((n A).2 rfl).elim
  | or₂ =>
    cases k : N (0 :: x) with
    | none => simp [URule.net,k] at e
    | some v =>
      cases l : N (1 :: x) with
      | none => simp [URule.net,k,l] at e
      | some w =>
        simp only [URule.net,k,l,Option.some.injEq] at e
        subst e
        simp only [URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
          or_false,forall_eq_or_imp,forall_eq,k,l,Option.some.injEq,forall_eq']
        exact Iff.rfl
  | ctr =>
    cases k : N (2 :: x) with
    | none => simp [URule.net,k] at e
    | some v =>
      cases l : N (3 :: x) with
      | none => simp [URule.net,k,l] at e
      | some w =>
        simp only [URule.net,k,l] at e
        simp only [URule.digits,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
          or_false,forall_eq_or_imp,forall_eq,k,l,Option.some.injEq,forall_eq']
        exact whole_sum e

lemma whole_un {r : URule} (n : ∀ C, r ≠ .or₀ C ∧ r ≠ .or₁ C) (b : r.net x N ≠ none)
    (o : N x = none) : Holds WholeV (unOp r x (r.net x N) N) ↔ Holds WholeV N := by
  obtain ⟨u,e⟩ := Option.ne_none_iff_exists'.mp b
  have key := whole_net n e
  constructor
  · intro h z v m
    by_cases a : z ∈ r.digits.map (· :: x)
    · exact key.mp (h x u (Hughes.unOp_at.trans e)) z a v m
    · have c : z ≠ x := fun c => by rw [c,o] at m; cases m
      exact h z v ((Hughes.unOp_off c a).trans m)
  · intro h z v m
    by_cases c : z = x
    · subst c
      obtain rfl := Option.some.inj (e.symm.trans (Hughes.unOp_at.symm.trans m))
      exact key.mpr fun z _ v => h z v
    · by_cases a : z ∈ r.digits.map (· :: x)
      · rw [Hughes.unOp_used c a] at m; cases m
      · exact h z v ((Hughes.unOp_off c a).symm.trans m)

/-- The trees of a derivation have both parts at every disjunction iff no default rule
occurs. A contraction never repairs a default, because it does not apply to disjunctions. -/
theorem whole_annotate (h : t.WF) (f : t.Wire → ι) :
    Holds WholeV (Perm.annotate t f) ↔ NoDefault t := by
  induction t with
  | ax p q a =>
    refine iff_of_true (fun z v e => ?_) trivial
    change Perm.axOp p q _ _ z = _ at e
    unfold Perm.axOp at e
    split_ifs at e <;> obtain rfl := Option.some.inj e <;> trivial
  | un r x t ih =>
    change t.Wire → ι at f
    have b := net_live (f:=f) h.2.1
    have o : Perm.annotate t f x = none := Perm.ann_none h.2.2
    cases r with
    | or₀ B =>
      refine iff_of_false (fun k => ?_) id
      obtain ⟨u,e⟩ := Option.ne_none_iff_exists'.mp b
      have w := k x u (Hughes.unOp_at.trans e)
      obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp e
      exact w
    | or₁ A =>
      refine iff_of_false (fun k => ?_) id
      obtain ⟨u,e⟩ := Option.ne_none_iff_exists'.mp b
      have w := k x u (Hughes.unOp_at.trans e)
      obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp e
      exact w
    | or₂ => exact (whole_un (fun C => ⟨by simp,by simp⟩) b o).trans (ih h.1 f)
    | ctr => exact (whole_un (fun C => ⟨by simp,by simp⟩) b o).trans (ih h.1 f)
  | and x p q i j =>
    obtain ⟨v,w,a,b,c,d,e⟩ := and_premises (f:=f) h
    refine (and_holds a b c d e).trans
      (.trans ?_ (and_congr (i h.1 (f ∘ Sum.inl)) (j h.2.1 (f ∘ Sum.inr))))
    constructor
    · rintro ⟨n,l,r⟩
      obtain ⟨n₁,n₂⟩ := n (v.2,w.2) (Multiset.mem_singleton_self _)
      refine ⟨fun z u e => ?_,fun z u e => ?_⟩
      · by_cases o : z = 0 :: x
        · subst o; obtain rfl := Option.some.inj (a.symm.trans e); exact n₁
        · exact l z u o e
      · by_cases o : z = 1 :: x
        · subst o; obtain rfl := Option.some.inj (b.symm.trans e); exact n₂
        · exact r z u o e
    · rintro ⟨l,r⟩
      refine ⟨fun y n => ?_,fun z u _ => l z u,fun z u _ => r z u⟩
      obtain rfl := Multiset.mem_singleton.mp n
      exact ⟨l _ _ a,r _ _ b⟩
  | mix p q i j =>
    exact (mix_holds fun z => (h.2.2 z).imp Perm.ann_none Perm.ann_none).trans
      (and_congr (i h.1 (f ∘ Sum.inl)) (j h.2.1 (f ∘ Sum.inr)))

/-! ## The image -/

theorem unweakened_weak (hp : WProves p Γ) : Unweakened (Weak.toCombinatorialProof hp) ↔
    ∀ z, Γ z ≠ none → ∃ v, coreNet p z = some v ∧ WholeV v := by
  constructor
  · intro h z m
    obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp m
    have k := h z A e
    cases c : coreNet p z with
    | none =>
      obtain ⟨u,n⟩ := k.nonempty
      exact (((core_decode hp).live z).mpr ⟨u,hit_row.mp n⟩ c).elim
    | some a =>
      have r := piece_at_core hp c
      obtain rfl : A = a.1 := Option.some.inj (e.symm.trans (core_types hp c))
      change Plain (Weak.source hp.gc.good) a.1 (row (Weak.tip hp.gc) z) at k
      rw [← r.eq] at k
      exact ⟨a,rfl,(plain_extract r.piece).mp k⟩
  · intro h z A e
    obtain ⟨a,c,w⟩ := h z (by rw [e]; exact Option.some_ne_none _)
    have r := piece_at_core hp c
    obtain rfl : A = a.1 := Option.some.inj (e.symm.trans (core_types hp c))
    change Plain (Weak.source hp.gc.good) a.1 (row (Weak.tip hp.gc) z)
    rw [← r.eq]
    exact (plain_extract r.piece).mpr w

theorem unweakened_strong (h : Perm.Proves t Γ) : Unweakened (strongProof h) ↔ NoDefault t := by
  refine (unweakened_weak (strong_proves h)).trans ?_
  have w := h.1
  have e := core_strong w
  have c : (Weak.core (Weak.strong t)).WF := by rw [e]; exact w
  have n := whole_annotate c (Weak.gcWire (Weak.strong t)).symm
  rw [show NoDefault (Weak.core (Weak.strong t)) ↔ NoDefault t by rw [e]] at n
  refine Iff.trans ?_ n
  have live (z) : coreNet (Weak.strong t) z ≠ none ↔ Γ z ≠ none := by
    rw [coreNet,ne_eq,Perm.annotate_eq_none,e,h.2.1]
  constructor
  · intro k z v m
    obtain ⟨u,a,b⟩ := k z ((live z).mp (by rw [show coreNet _ z = _ from m]; simp))
    obtain rfl := Option.some.inj (a.symm.trans m)
    exact b
  · intro k z m
    obtain ⟨v,a⟩ := Option.ne_none_iff_exists'.mp ((live z).mpr m)
    exact ⟨v,a,k z v a⟩

/-- The graph test is exactly the image of LK* without weakening. -/
theorem unweakened_iff (hi : Perm.Incomp Γ) (X : Annals Γ) : JoinOK X ∧ Unweakened X ↔
    ∃ (t : PT) (h : Perm.Proves t Γ), NoDefault t ∧ X.toData.Iso (strongProof h).toData := by
  constructor
  · rintro ⟨j,u⟩
    obtain ⟨t,h,i⟩ := (strong_image_iff hi X).mpr ⟨u.covers,j⟩
    exact ⟨t,h,(unweakened_strong h).mp (unweakened_of_iso i u),i⟩
  · rintro ⟨t,h,n,i⟩
    exact ⟨((strong_image_iff hi X).mp ⟨t,h,i⟩).2,
      unweakened_of_iso (iso_symm i) ((unweakened_strong h).mpr n)⟩

/-- Every derivation of an unweakened proof is without default rules. -/
theorem unweakened_every (u : Unweakened X) (h : Perm.Proves t Γ)
    (i : X.toData.Iso (strongProof h).toData) : NoDefault t :=
  (unweakened_strong h).mp (unweakened_of_iso i u)

/-- The same with a given number of Mix rules. -/
theorem unweakened_mixes_iff (_hi : Perm.Incomp Γ) (X : Annals Γ) (k : ℕ) :
    Atomic.StrongAt X k ∧ Unweakened X ↔ ∃ (t : PT) (h : Perm.Proves t Γ),
      NoDefault t ∧ MixFree.mixes t = k ∧ X.toData.Iso (strongProof h).toData :=
  ⟨fun ⟨⟨t,h,m,i⟩,u⟩ => ⟨t,h,unweakened_every u h i,m,i⟩,
    fun ⟨t,h,n,m,i⟩ => ⟨⟨t,h,m,i⟩,unweakened_of_iso (iso_symm i) ((unweakened_strong h).mpr n)⟩⟩

/-! ## Rows -/

open Compound (View Sound)

/-- On a presentation by trees the test asks that every root has a tree without default. -/
theorem view_unweakened {zs : List Addr} {l : Compound.Rows} (v : View X zs l) (hi : Perm.Incomp Γ)
    (e : Enumerates Γ zs) (s : Sound l) : Unweakened X ↔ ∀ c ∈ l, Hughes.Filled c := by
  obtain ⟨t,N,d,pic⟩ := v
  obtain ⟨_,r⟩ := d.ready e.1 (d.incomp t hi) s
  obtain ⟨u,f,h,i,b,_⟩ := sequentialize_at r
  have sub (z) : u.concl z = none ∨ u.concl z = Γ z := by
    rw [h.2.1,targetOf]
    cases m : N z with
    | none => exact .inl rfl
    | some v => exact .inr (d.sub t m).symm
  obtain ⟨p,hp,k⟩ := restore_core hi (Compound.finite_of_enum e) h.1 sub
  rw [unweakened_iff_of_iso (pic.iso (b ▸ Compound.picture_core hp k i)),unweakened_weak hp]
  have eq (z) : (∃ v, coreNet p z = some v ∧ WholeV v) ↔ ∃ v, N z = some v ∧ WholeV v := by
    subst u
    let g : (Weak.gc p).Wire → ℕ := f ∘ Weak.gcWire p
    have m : N z = (coreNet p z).map (Perm.Val.rename g) := by
      rw [← b,coreNet,← Perm.annotate_comp]
      refine congrArg (fun f => Perm.annotate _ f z) (funext fun a => ?_)
      simp [g]
    rw [m]
    constructor
    · rintro ⟨v,a,w⟩
      exact ⟨v.rename g,Option.map_eq_some_iff.mpr ⟨v,a,rfl⟩,(whole_rename g v.2).mpr w⟩
    · rintro ⟨v,a,w⟩
      obtain ⟨u,b,rfl⟩ := Option.map_eq_some_iff.mp a
      exact ⟨u,b,(whole_rename g u.2).mp w⟩
  have all : (∀ z, Γ z ≠ none → ∃ v, coreNet p z = some v ∧ WholeV v) ↔
      ∀ c ∈ zs.map N, ∃ v, c = some v ∧ WholeV v := by
    rw [List.forall_mem_map]
    exact forall_congr' fun z => (imp_congr (e.2 z).symm (eq z))
  rw [all,d.slots,List.forall_mem_map]
  refine forall₂_congr fun c _ => ?_
  cases c with
  | gap A => exact iff_of_false (fun ⟨_,a,_⟩ => nomatch a) id
  | hit v =>
    refine Iff.trans ⟨fun ⟨w,a,b⟩ => ?_,fun b => ⟨v,rfl,b⟩⟩ (whole_full v.2)
    obtain rfl := Option.some.inj a
    exact b

end PWS.LKStar.Image
