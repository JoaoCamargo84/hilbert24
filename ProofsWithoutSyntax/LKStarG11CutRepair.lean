import ProofsWithoutSyntax.LKStarG11CutRebuild

/-!
# Repairs in different orders

After a repair at a conjunction all ends in one conjunct are adjacent to all ends in the other.
A later repair at another root copies this part twice, and then this is no longer so. Hence two
roots that fail in parts without common edges give different results in the two orders. For the
same reason a repair at a root that passes would change the proof if some part avoids the root.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)
open Image (Annals JoinOK iso_refl)

variable {Γ Δ Λ : ASeq} {A B A' B' : Formula} {c z z' z₁ z₂ : Addr} {X Y : Linking Γ} {b : Bool}
  {P P' Q Q' : Annals Γ}

/-! ## A repair at a root that passes -/

/-- The links in parts that avoid the root c and are not joined to other links. -/
def spare (X : Linking Γ) (c : Addr) : Set X.ι := {k | ∃ K : Set X.ι, k ∈ K ∧
  ∀ u : Token X.ι, u.1 ∈ K → (X.loc u).1 ≠ c ∧ ∀ v, X.C.Adj u v → v.1 ∈ K}

lemma spare_closed {u : Token X.ι} (h : u.1 ∈ spare X c) :
    (X.loc u).1 ≠ c ∧ ∀ v, X.C.Adj u v → v.1 ∈ spare X c := by
  obtain ⟨K,m,k⟩ := h
  exact ⟨(k u m).1,fun v a => ⟨K,(k u m).2 v a,k⟩⟩

lemma spare_island (X : Linking Γ) (c : Addr) :
    Island (X.keep (spare X c)) X Subtype.val :=
  ⟨Subtype.val_injective,fun _ => rfl,fun _ _ => Iff.rfl,
    fun u v a => ⟨⟨v.1,(spare_closed (u:=(u.1.val,u.2)) u.1.property).2 v a⟩,rfl⟩,fun _ => rfl⟩

lemma island_spare {T : Linking Λ} {f : T.ι → X.ι} (h : Island T X f)
    (n : ∀ u, (T.loc u).1 ≠ c) (k : T.ι) : f k ∈ spare X c := by
  refine ⟨Set.range f,⟨k,rfl⟩,?_⟩
  rintro ⟨_,s⟩ ⟨k,rfl⟩
  refine ⟨?_,fun v a => ?_⟩
  · have e : X.loc (f k,s) = T.loc (k,s) := h.loc (k,s)
    rw [e]; exact n _
  · obtain ⟨l,q⟩ := h.out (k,s) v a
    exact ⟨l,q.symm⟩

lemma island_lifts {T : Linking Λ} {f : T.ι → X.ι} (h : Island T X f) (l : X.Lifts Set.univ) :
    T.Lifts Set.univ := by
  rintro ⟨k,s⟩ _ y a
  have e : X.loc (f k,s) = T.loc (k,s) := h.loc (k,s)
  obtain ⟨⟨v,t⟩,_,b,c⟩ := l (u:=(f k,s)) trivial
    (y:=y) (by rw [e]; exact (raw_congr (h.form (k,s))).mpr a)
  obtain ⟨w,rfl⟩ := h.out (k,s) (v,t) b
  refine ⟨(w,t),trivial,(h.adj (k,s) (w,t)).mp b,fun r => c ?_⟩
  have e : X.loc (f w,t) = T.loc (w,t) := h.loc (w,t)
  change (raw Γ).Adj (X.loc (f w,t)) y
  rw [e]
  exact (raw_congr (h.form (w,t))).mpr r

lemma spare_card (i : X.Iso Y) : Fintype.card (spare X c) ≤ Fintype.card (spare Y c) := by
  obtain ⟨g,k⟩ := (spare_island X c).iso i
  refine Fintype.card_le_of_injective (fun x => ⟨g x,island_spare k (fun u => ?_) x⟩)
    fun a b e => k.inj (congrArg Subtype.val e)
  exact (spare_closed (u:=(u.1.val,u.2)) u.1.property).1

/-- Rebuilding a conjunction changes every proof in which some part avoids its root, whether
or not the root passes the test. -/
theorem repair_changes (e : Γ c = some (conj A B)) (r : Room Γ c)
    (n : (spare (ofAnnals P) c).Nonempty)
    (i : (ofAnnals P').Iso (invert (conj A B) c e r (ofAnnals P)).core) :
    ¬ P.toData.Iso P'.toData := by
  intro j
  have j := (ofAnnals_iso.mpr j).trans i
  have h := spare_island (ofAnnals P) c
  have off (u : Token ((ofAnnals P).keep (spare (ofAnnals P) c)).ι) :
      (((ofAnnals P).keep (spare (ofAnnals P) c)).loc u).1 ≠ c :=
    (spare_closed (u:=(u.1.val,u.2)) u.1.property).1
  have l := island_lifts h (ofAnnals_lifts P)
  obtain ⟨g,g',k,k',ne,-⟩ := island_twice h e r off
  have a := k.core l
  have a' := k'.core l
  have up := spare_card (c:=c) j.symm
  have two : Fintype.card (spare (ofAnnals P) c ⊕ spare (ofAnnals P) c) ≤
      Fintype.card (spare (invert (conj A B) c e r (ofAnnals P)).core c) := by
    refine Fintype.card_le_of_injective (Sum.elim (fun x => ⟨_,island_spare a off x⟩)
      fun x => ⟨_,island_spare a' off x⟩) ?_
    refine Function.Injective.sumElim (fun x y q => a.inj (congrArg Subtype.val q))
      (fun x y q => a'.inj (congrArg Subtype.val q)) fun x y q => ?_
    exact ne x y (congrArg Subtype.val (congrArg Subtype.val q))
  rw [Fintype.card_sum] at two
  have : 0 < Fintype.card (spare (ofAnnals P) c) := Fintype.card_pos_iff.mpr n.to_subtype
  omega

/-! ## The order of repairs -/

/-- Every end in the first conjunct at z is adjacent to every end in the second. -/
def Filled (X : Linking Γ) (z : Addr) : Prop := ∀ u v p q, X.loc u = (z,false :: p) →
  X.loc v = (z,true :: q) → X.C.Adj u v

lemma Filled.iso (h : Filled X z) (i : X.Iso Y) : Filled Y z := by
  obtain ⟨e,a,b⟩ := i.symm
  exact fun u v p q x y => (a u v).mpr (h _ _ p q ((b u).trans x) ((b v).trans y))

lemma invert_filled (e : Γ c = some (conj A B)) (r : Room Γ c) :
    Filled (invert (conj A B) c e r X).core c := by
  have side {b d : Bool} {l : Loc} {p : Path} (h : plant c c b l = (c,d :: p)) :
      b = d ∧ l.1 = c := by
    by_cases n : l.1 = c
    · obtain ⟨z,q⟩ := l
      obtain rfl : z = c := n
      rw [plant_at] at h
      exact ⟨(List.cons.inj (Prod.mk.inj h).2).1,rfl⟩
    · rw [plant_off n] at h
      exact (n (congrArg Prod.fst h)).elim
  rintro ⟨⟨u|u,m⟩,s⟩ ⟨⟨v|v,m'⟩,t⟩ p q x y
  · cases (side y).1
  · exact ⟨(side x).2,(side y).2⟩
  · cases (side x).1
  · cases (side x).1

theorem Repair.full (h : Repair P z P') (e : Γ z = some (conj A B)) : Filled (ofAnnals P') z := by
  obtain ⟨F,m,r,_,i⟩ := h
  cases Option.some.inj (e.symm.trans m)
  exact (invert_filled m r).iso i.symm

/-- The part T holds all links at the root z and avoids z'. -/
structure Private (P : Annals Γ) (z z' : Addr) : Prop where
  part : ∃ (T : Linking Γ) (f : T.ι → (ofAnnals P).ι), Island T (ofAnnals P) f ∧
    Owns (ofAnnals P) f z ∧ (∀ u, (T.loc u).1 ≠ z') ∧ (∀ k, ∃ s, (T.loc (k,s)).1 = z) ∧
      Nonempty T.ι

/-- If a private part is repaired first, then a repair elsewhere leaves two copies. -/
theorem Repair.parted (h : Repair P z P') (k : Repair P' z' Q) (n : Private P z z')
    (e : Γ z = some (conj A B)) (e' : Γ z' = some (conj A' B')) : ¬ Filled (ofAnnals Q) z := by
  obtain ⟨T,f,i,own,off,ends,ne⟩ := n.part
  obtain ⟨F,m,r,_,j⟩ := h
  obtain ⟨F',m',r',_,j'⟩ := k
  cases Option.some.inj (e'.symm.trans m')
  obtain ⟨g,a,-⟩ := island_owns i m r own
  obtain ⟨g,a⟩ := island_core a
  obtain ⟨g,a⟩ := a.iso j.symm
  obtain ⟨o,root⟩ := invert_roots (X:=T) m r
  let U := (invert F z m r T).core
  have lifts : U.Lifts Set.univ := core_lifts _
  have away (u : Token U.ι) : (U.loc u).1 ≠ z' := by
    have := root (u.1.val,u.2)
    exact fun q => off _ (this.symm.trans q)
  have lax : (invert F z m r T).Lax := by
    refine invert_lax m r ?_
    exact ⟨Classical.choice ne,
      (island_lifts i (ofAnnals_lifts P)).sub_hub (Set.mem_univ _)⟩
  obtain ⟨k₀,hk⟩ := lax
  obtain ⟨s,hs⟩ := ends (o k₀)
  have at_ : (U.loc (⟨k₀,hk⟩,s)).1 = z := (root (k₀,s)).trans hs
  have both : (∃ u p, U.loc u = (z,false :: p)) ∧ ∃ u p, U.loc u = (z,true :: p) := by
    have one (u : Token U.ι) (d : Bool) (p) (q : U.loc u = (z,d :: p)) :
        ∃ v p, U.loc v = (z,(!d) :: p) := by
      obtain ⟨p',x,t⟩ := spot_exists (cond (!d) B A)
      obtain ⟨w,w',t'⟩ := (U.leaf u).at_root e (by rw [q])
      rw [q] at w'
      obtain rfl := (Prod.mk.inj w').2
      have cr : Cross (conj A B) (d :: p) ((!d) :: p') := by
        obtain ⟨d',p'',q',t'⟩ := spot_conj.mp t'
        obtain ⟨rfl,rfl⟩ := List.cons.inj q'
        exact cross_between t' t
      obtain ⟨v,_,b,c⟩ := lifts (u:=u) trivial (y:=(z,(!d) :: p'))
        (by rw [q]; exact (raw_at (l:=(z,d :: p)) e).mpr ⟨rfl,cr⟩)
      have hv : (U.loc v).1 = z := by
        have := (U.hom b).1; rw [q] at this; exact this.symm
      obtain ⟨w₂,hw,t''⟩ := (U.leaf v).at_root e hv
      obtain ⟨d',p'',rfl,t₃⟩ := spot_conj.mp t''
      by_cases s : d' = d
      · subst s
        refine (c ?_).elim
        rw [hw]
        exact (raw_at (l:=(z,d' :: p'')) e).mpr ⟨rfl,cross_between t₃ t⟩
      · have : d' = !d := by cases d <;> cases d' <;> simp_all
        exact ⟨v,p'',this ▸ hw⟩
    obtain ⟨w,w',t⟩ := (U.leaf (⟨k₀,hk⟩,s)).at_root e at_
    obtain ⟨d,p,rfl,_⟩ := spot_conj.mp t
    cases d
    · exact ⟨⟨_,_,w'⟩,one _ _ _ w'⟩
    · exact ⟨one _ _ _ w',⟨_,_,w'⟩⟩
  obtain ⟨⟨u,p,hu⟩,v,q,hv⟩ := both
  intro full
  obtain ⟨g,g',a,a',-,apart⟩ := island_twice a m' r' away
  have full := full.iso j'
  have k := a.core lifts
  have k' := a'.core lifts
  exact apart u v (full (⟨g u.1,(a.lifts lifts).sub_hub ⟨u.1,rfl⟩⟩,u.2)
    (⟨g' v.1,(a'.lifts lifts).sub_hub ⟨v.1,rfl⟩⟩,v.2) p q ((k.loc u).trans hu) ((k'.loc v).trans hv))

/-- Two orders of the repairs at z₁ and z₂ give different proofs. -/
theorem repairs_differ {Q₁ Q₂ R₁ R₂ : Annals Γ} (a : Repair P z₁ Q₁) (a' : Repair Q₁ z₂ R₁)
    (b : Repair P z₂ Q₂) (b' : Repair Q₂ z₁ R₂) (n : Private P z₁ z₂)
    (e : Γ z₁ = some (conj A B)) (e' : Γ z₂ = some (conj A' B')) :
    ¬ R₁.toData.Iso R₂.toData := by
  intro i
  exact a.parted a' n e e' ((b'.full e).iso (ofAnnals_iso.mpr i).symm)

end PWS.LKStar.Mend
