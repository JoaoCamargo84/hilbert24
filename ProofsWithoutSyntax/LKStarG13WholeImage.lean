import ProofsWithoutSyntax.LKStarG13WholeTest
import ProofsWithoutSyntax.LKStarUnitDBridge
import ProofsWithoutSyntax.LKStarUnitDEliminate

/-!
# G13 I2: the derivations behind the graph test

`Proper H t` says that a default rule of t omits only a formula with the property H. `image_iff`
holds for both contraction policies: the proofs that pass the image test and the test `Unused H` are
those of a proper derivation whose missing roots have the property H as well. For the property that
never holds this is the unit version of `Image.unweakened_iff` (`strict_iff`): no root and no
disjunct comes from weakening.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Whole

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt PT URule unOp andOp mixOp andNet andV
  ann_none)
open PWS.LKStar.Units.Image (Annals Signing Matches JoinOK UnitOK Covers pairs singles joins)
open PWS.LKStar.Units.Structural.Image (Criterion trim trimmed)

variable [pol : Policy] {ι : Type} {H : Formula → Prop} {Γ : ASeq} {X : Annals Γ} {A B : Formula}
  {x z : Addr} {t : PT} {N L R : NetAt ι} {r : URule}

/-! ## Values of a net -/

def WholeV (H : Formula → Prop) (v : Val ι) : Prop := WholeTree H v.1 v.2
def Holds (F : Val ι → Prop) (N : NetAt ι) : Prop := ∀ z v, N z = some v → F v

/-- A default rule omits only formulas with the property H. -/
def Proper (H : Formula → Prop) : PT → Prop
  | .one _ => True
  | .ax _ _ _ => True
  | .un (.or₀ B) _ t => H B ∧ Proper H t
  | .un (.or₁ A) _ t => H A ∧ Proper H t
  | .un .or₂ _ t => Proper H t
  | .un .ctr _ t => Proper H t
  | .and _ l r => Proper H l ∧ Proper H r
  | .mix l r => Proper H l ∧ Proper H r

lemma unOp_at {v : Option (Val ι)} : unOp r x v N x = v := ite_eq_left rfl

lemma unOp_off {v : Option (Val ι)} (a : z ≠ x) (b : z ∉ r.digits.map (· :: x)) :
    unOp r x v N z = N z := (ite_eq_right a).trans (ite_eq_right b)

lemma unOp_used {v : Option (Val ι)} (a : z ≠ x) (b : z ∈ r.digits.map (· :: x)) :
    unOp r x v N z = none := (ite_eq_right a).trans (ite_eq_left b)

lemma whole_sum {v w u : Val ι} (h : Perm.ctrVal v w = some u) :
    WholeV H u ↔ WholeV H v ∧ WholeV H w := by
  obtain ⟨A,s⟩ := v
  obtain ⟨B,t⟩ := w
  by_cases e : B = A
  · subst B
    cases A with
    | bot => exact Empty.elim s
    | disj => simp [Perm.ctrVal,Perm.plusTree] at h
    | lit a b =>
      simp only [Perm.ctrVal,↓reduceDIte,Perm.plusTree] at h
      obtain rfl := Option.some.inj h
      exact iff_of_true trivial ⟨trivial,trivial⟩
    | top =>
      simp only [Perm.ctrVal,↓reduceDIte,Perm.plusTree] at h
      split_ifs at h
      · obtain rfl := Option.some.inj h
        exact iff_of_true trivial ⟨trivial,trivial⟩
      · cases h
    | conj A B =>
      simp only [Perm.ctrVal,↓reduceDIte,Perm.plusTree] at h
      obtain rfl := Option.some.inj h
      change (∀ w ∈ Expansion.terms s + Expansion.terms t,_) ↔ _
      simp only [Multiset.mem_add]
      exact ⟨fun h => ⟨fun w m => h w (.inl m),fun w m => h w (.inr m)⟩,
        fun h w m => m.elim (h.1 w) (h.2 w)⟩
  · simp [Perm.ctrVal,e] at h

/-- What a unary rule adds to the condition. -/
def Extra (H : Formula → Prop) : URule → Prop
  | .or₀ B => H B
  | .or₁ A => H A
  | .or₂ => True
  | .ctr => True

lemma whole_net {u : Val ι} (e : r.net x N = some u) :
    WholeV H u ↔ Extra H r ∧ ∀ z ∈ r.digits.map (· :: x), ∀ v, N z = some v → WholeV H v := by
  cases r with
  | or₀ B =>
    obtain ⟨v,k,rfl⟩ := Option.map_eq_some_iff.mp e
    simp only [URule.digits,List.map_cons,List.map_nil,List.mem_singleton,forall_eq,k,
      Option.some.injEq,forall_eq']
    exact and_comm
  | or₁ A =>
    obtain ⟨v,k,rfl⟩ := Option.map_eq_some_iff.mp e
    simp only [URule.digits,List.map_cons,List.map_nil,List.mem_singleton,forall_eq,k,
      Option.some.injEq,forall_eq']
    exact Iff.rfl
  | or₂ =>
    rw [Extra,true_and]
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
    rw [Extra,true_and]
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

lemma whole_un (b : r.net x N ≠ none) (o : N x = none) :
    Holds (WholeV H) (unOp r x (r.net x N) N) ↔ Extra H r ∧ Holds (WholeV H) N := by
  obtain ⟨u,e⟩ := Option.ne_none_iff_exists'.mp b
  have key := whole_net (H:=H) e
  constructor
  · intro h
    have k := key.mp (h x u (unOp_at.trans e))
    refine ⟨k.1,fun z v m => ?_⟩
    by_cases a : z ∈ r.digits.map (· :: x)
    · exact k.2 z a v m
    · have c : z ≠ x := fun c => by rw [c,o] at m; cases m
      exact h z v ((unOp_off c a).trans m)
  · rintro ⟨g,h⟩ z v m
    by_cases c : z = x
    · subst c
      obtain rfl := Option.some.inj (e.symm.trans (unOp_at.symm.trans m))
      exact key.mpr ⟨g,fun z _ v => h z v⟩
    · by_cases a : z ∈ r.digits.map (· :: x)
      · rw [unOp_used c a] at m; cases m
      · exact h z v ((unOp_off c a).symm.trans m)

lemma net_live {f : t.Wire → ι} (h : r.seq x t.concl ≠ none) :
    r.net x (Perm.annotate t f) ≠ none := by
  intro e
  have k := Perm.fst_net r x (Perm.annotate t f)
  rw [e] at k
  apply h
  rw [show t.concl = fun z => (Perm.annotate t f z).map Sigma.fst from
    funext fun z => (Perm.fst_annotate t f z).symm]
  exact k.symm

lemma whole_mix (d : ∀ z, L z = none ∨ R z = none) :
    Holds (WholeV H) (mixOp L R) ↔ Holds (WholeV H) L ∧ Holds (WholeV H) R := by
  constructor
  · intro h
    refine ⟨fun z v e => h z v ?_,fun z v e => h z v ?_⟩
    · simp [mixOp,e]
    · have := (d z).resolve_right (by rw [e]; simp)
      simp [mixOp,e,this]
  · rintro ⟨h,k⟩ z v e
    simp only [mixOp] at e
    rcases Option.or_eq_some_iff.mp e with e|⟨_,e⟩
    · exact h z v e
    · exact k z v e

/-- The trees of a derivation have every part, up to parts with the property H, iff its default
rules omit only such parts. -/
theorem whole_annotate (h : t.WF) (f : t.Wire → ι) :
    Holds (WholeV H) (Perm.annotate t f) ↔ Proper H t := by
  induction t with
  | one p =>
    refine iff_of_true (fun z v e => ?_) trivial
    change Perm.oneOp p _ z = _ at e
    unfold Perm.oneOp at e
    split_ifs at e
    obtain rfl := Option.some.inj e
    trivial
  | ax p q a =>
    refine iff_of_true (fun z v e => ?_) trivial
    change Perm.axOp p q _ _ z = _ at e
    unfold Perm.axOp at e
    split_ifs at e <;> obtain rfl := Option.some.inj e <;> trivial
  | un r x t ih =>
    change t.Wire → ι at f
    have b := net_live (f:=f) h.2.1
    have o : Perm.annotate t f x = none := ann_none h.2.2
    refine (whole_un b o).trans ((and_congr Iff.rfl (ih h.1 f)).trans ?_)
    cases r <;> simp [Extra,Proper]
  | and x p q i j =>
    obtain ⟨a,b,c,d,e,g,k⟩ := h
    have ea := Perm.fst_annotate p (f ∘ Sum.inl) (0 :: x)
    have eb := Perm.fst_annotate q (f ∘ Sum.inr) (1 :: x)
    obtain ⟨v,hv⟩ : ∃ v, Perm.annotate p (f ∘ Sum.inl) (0 :: x) = some v := by
      refine Option.ne_none_iff_exists'.mp fun n => c ?_
      rw [← ea,n]; rfl
    obtain ⟨w,hw⟩ : ∃ w, Perm.annotate q (f ∘ Sum.inr) (1 :: x) = some w := by
      refine Option.ne_none_iff_exists'.mp fun n => d ?_
      rw [← eb,n]; rfl
    have nx : Perm.annotate p (f ∘ Sum.inl) x = none := ann_none e
    have ny : Perm.annotate q (f ∘ Sum.inr) x = none := ann_none g
    have dis (z) : Perm.annotate p (f ∘ Sum.inl) z = none ∨
        Perm.annotate q (f ∘ Sum.inr) z = none := (k z).imp ann_none ann_none
    have p₁ : Perm.annotate q (f ∘ Sum.inr) (0 :: x) = none :=
      (dis _).resolve_left (by rw [hv]; simp)
    have p₀ : Perm.annotate p (f ∘ Sum.inl) (1 :: x) = none :=
      (dis _).resolve_right (by rw [hw]; simp)
    rw [Proper,← i a (f ∘ Sum.inl),← j b (f ∘ Sum.inr)]
    have val : andNet x (Perm.annotate p (f ∘ Sum.inl)) (Perm.annotate q (f ∘ Sum.inr)) =
        some (Perm.andVal v w) := by simp [andNet,andV,hv,hw]
    change Holds (WholeV H) (andOp x (andNet x _ _) _ _) ↔ _
    rw [val]
    have at_x : andOp x (some (Perm.andVal v w)) (Perm.annotate p (f ∘ Sum.inl))
        (Perm.annotate q (f ∘ Sum.inr)) x = some (Perm.andVal v w) := ite_eq_left rfl
    have off {z} (a₀ : z ≠ x) (a₁ : z ≠ 0 :: x) (a₂ : z ≠ 1 :: x) :
        andOp x (some (Perm.andVal v w)) (Perm.annotate p (f ∘ Sum.inl))
          (Perm.annotate q (f ∘ Sum.inr)) z =
        (Perm.annotate p (f ∘ Sum.inl) z).or (Perm.annotate q (f ∘ Sum.inr) z) := by
      simp [andOp,a₀,a₁,a₂]
    have vals : WholeV H (Perm.andVal v w) ↔ WholeV H v ∧ WholeV H w := by
      change (∀ u ∈ ({(v.2,w.2)} : Multiset _),_) ↔ _
      simp only [Multiset.mem_singleton,forall_eq]
      exact Iff.rfl
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := vals.mp (h x _ at_x)
      constructor
      · intro z u m
        by_cases a₁ : z = 0 :: x
        · subst a₁
          obtain rfl := Option.some.inj (hv.symm.trans m)
          exact h₁
        have a₀ : z ≠ x := fun c => by rw [c,nx] at m; cases m
        have a₂ : z ≠ 1 :: x := fun c => by rw [c,p₀] at m; cases m
        exact h z u ((off a₀ a₁ a₂).trans (by rw [m]; rfl))
      · intro z u m
        by_cases a₂ : z = 1 :: x
        · subst a₂
          obtain rfl := Option.some.inj (hw.symm.trans m)
          exact h₂
        have a₀ : z ≠ x := fun c => by rw [c,ny] at m; cases m
        have a₁ : z ≠ 0 :: x := fun c => by rw [c,p₁] at m; cases m
        have n := (dis z).resolve_right (by rw [m]; simp)
        exact h z u ((off a₀ a₁ a₂).trans (by rw [m,n]; rfl))
    · rintro ⟨h₁,h₂⟩ z u m
      by_cases a₀ : z = x
      · subst a₀
        obtain rfl := Option.some.inj (at_x.symm.trans m)
        exact vals.mpr ⟨h₁ _ _ hv,h₂ _ _ hw⟩
      by_cases a₁ : z = 0 :: x
      · subst a₁; simp [andOp] at m
      by_cases a₂ : z = 1 :: x
      · subst a₂; simp [andOp] at m
      rw [off a₀ a₁ a₂] at m
      rcases Option.or_eq_some_iff.mp m with m|⟨_,m⟩
      · exact h₁ z u m
      · exact h₂ z u m
  | mix p q i j =>
    exact (whole_mix fun z => (h.2.2 z).imp ann_none ann_none).trans
      (and_congr (i h.1 (f ∘ Sum.inl)) (j h.2.1 (f ∘ Sum.inr)))

/-! ## The image -/

/-- The test on the graph of a derivation, possibly followed by weakenings. -/
theorem unused_realized (w : t.WF) (sub : ∀ z, t.concl z = none ∨ t.concl z = Γ z)
    (r : Wide.Realizes t X) :
    Unused H X ↔ Proper H t ∧ ∀ z A, Γ z = some A → t.concl z = none → H A := by
  obtain ⟨ι,d,f,m⟩ := r
  rw [Perm.direct_eq_E w] at m
  have ty (z a) (e : Perm.annotate t f z = some a) : Γ z = some a.1 := by
    have k := Perm.fst_annotate t f z
    rw [e] at k
    exact ((sub z).resolve_left (by rw [← k]; simp)).symm.trans k.symm
  have e := Perm.distinct_annotate w f.injective
  have D := Compound.decodes_of_matches m ⟨e.nodup,e.disj,fun _ _ _ => trivial⟩ ty
  rw [unused_decoded D,← whole_annotate w f]
  constructor
  · intro h
    refine ⟨fun z v e => ?_,fun z A k n => ?_⟩
    · rcases h z v.1 (ty z v e) with ⟨a,_⟩|⟨u,a,b⟩
      · rw [e] at a; cases a
      · obtain rfl := Option.some.inj (e.symm.trans a); exact b
    · rcases h z A k with ⟨_,b⟩|⟨u,a,_⟩
      · exact b
      · rw [ann_none n] at a; cases a
  · rintro ⟨h,g⟩ z A k
    cases e : Perm.annotate t f z with
    | none => exact .inl ⟨rfl,g z A k (Perm.annotate_eq_none.mp e)⟩
    | some v => exact .inr ⟨v,rfl,h z v e⟩

/-- The graph test is exactly the image of the derivations that omit only formulas with the
property H, at the default rules and at the roots. This holds for LK* and LK*W with units and for
full LK. -/
theorem image_iff (hi : Perm.Incomp Γ) (X : Annals Γ) : Criterion X ∧ Unused H X ↔
    ∃ t : PT, t.WF ∧ Proper H t ∧ Wide.Realizes t X ∧
      ∀ z, t.concl z = Γ z ∨ (t.concl z = none ∧ ∀ A, Γ z = some A → H A) := by
  constructor
  · rintro ⟨c,u⟩
    obtain ⟨t,h,r⟩ := (Structural.Image.strong_image_iff (Structural.Image.trim_incomp X hi)
      (trim X)).mpr ⟨Structural.Image.trim_covers X,(Structural.Image.trim_criterion X).mpr c⟩
    have sub (z) : t.concl z = none ∨ t.concl z = Γ z := by
      rw [h.2.1]; exact Structural.Image.trimmed_sub X z
    have k := (Structural.Image.realizes_trim _ _).mp r
    obtain ⟨p,g⟩ := (unused_realized h.1 sub k).mp u
    exact ⟨t,h.1,p,k,fun z => (sub z).symm.imp id fun n => ⟨n,fun A e => g z A e n⟩⟩
  · rintro ⟨t,w,p,r,s⟩
    have sub (z) : t.concl z = none ∨ t.concl z = Γ z := (s z).symm.imp And.left id
    refine ⟨?_,(unused_realized w sub r).mpr ⟨p,fun z A e n => ?_⟩⟩
    · refine (Structural.Image.trim_criterion X).mp ((Structural.Image.strong_image_iff
        (Structural.Image.trim_incomp X hi) (trim X)).mp ⟨t,⟨w,?_,
          Structural.Image.trim_incomp X hi⟩,(Structural.Image.realizes_trim _ _).mpr r⟩).2
      funext z
      simp only [trimmed,Structural.Image.hit_iff w r z]
      rcases sub z with e|e
      · simp [e]
      · rw [e]
        split_ifs with n
        · rfl
        · exact not_not.mp n
    · rcases s z with a|a
      · rw [n,e] at a; cases a
      · exact a.2 A e

/-- **The strict reading.** No default rule occurs and no root is weakened. -/
theorem strict_iff (hi : Perm.Incomp Γ) (X : Annals Γ) : Criterion X ∧ Unused Never X ↔
    ∃ t, Perm.Proves t Γ ∧ Proper Never t ∧ Wide.Realizes t X := by
  rw [image_iff hi X]
  constructor
  · rintro ⟨t,w,p,r,s⟩
    refine ⟨t,⟨w,funext fun z => ?_,hi⟩,p,r⟩
    rcases s z with e|⟨e,f⟩
    · exact e
    · cases k : Γ z with
      | none => exact e
      | some A => exact (f A k).elim
  · rintro ⟨t,h,p,r⟩
    exact ⟨t,h.1,p,r,fun z => .inl (congrFun h.2.1 z)⟩

/-- Every derivation of a proof that passes the strict test is without default rules. -/
theorem strict_every (u : Unused Never X) (h : Perm.Proves t Γ) (r : Wide.Realizes t X) :
    Proper Never t :=
  ((unused_realized h.1 (fun z => .inr (congrFun h.2.1 z)) r).mp u).1

omit pol in
/-- The same for the derivations of LK* with units as they were first defined in G7c. -/
theorem strict_narrow (hi : Perm.Incomp Γ) (X : Annals Γ) :
    (JoinOK X ∧ UnitOK X) ∧ Unused Never X ↔ ∃ t, Units.Perm.Proves t Γ ∧
      Proper Never (Structural.Image.Narrow.includePT t) ∧ Units.Image.Realizes t X := by
  let _ : Policy := narrow
  have c : Criterion X ↔ JoinOK X ∧ UnitOK X :=
    ⟨fun h => ⟨h.1,h.2 rfl⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩
  rw [← c,strict_iff hi X]
  constructor
  · rintro ⟨t,h,p,r⟩
    obtain ⟨t,rfl⟩ := Structural.Image.Narrow.onto t
    exact ⟨t,(Structural.Image.Narrow.include_proves t).mp h,p,
      (Structural.Image.Narrow.include_realizes t).mp r⟩
  · rintro ⟨t,h,p,r⟩
    exact ⟨_,(Structural.Image.Narrow.include_proves t).mpr h,p,
      (Structural.Image.Narrow.include_realizes t).mpr r⟩

end PWS.LKStar.Units.Structural.G13.Whole
