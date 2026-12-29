import ProofsWithoutSyntax.LKStarAgreementCriterion
import ProofsWithoutSyntax.LKStarOpaque

/-!
# Contexts that are not inspected, for cut formulas used once

`Opaque.Shallow` runs the reduction of G8b over refined contexts. If both inputs pass the test
of G6 and use every leaf of the cut formula once, it has the same results as the reduction over
the given contexts. The reason is that `Joined` describes these results without the context
formulas.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Opaque

open PWS.LKStar.Formula Hughes Hughes.Linking Mend
open Image (Annals JoinOK iso_refl iso_symm iso_trans)
open Compound (Frame Target Reduce)
open Perm (Addr ASeq)
open Weak (Site)

variable {Γ Γ' Δ Δ' Ω Ω' Θ Θ' : ASeq} {A : Formula} {c i j z : Addr} {X : Annals Γ}
  {Y : Annals Δ} {Z : Annals Ω}

/-- The same links over the original sequent. -/
def reread (r : Refine Γ' Γ) (X : Linking Γ') : Linking Γ where
  ι := X.ι
  C := X.C
  loc := fun u => loc (r.map (X.site u))
  name := X.name
  leaf := fun u => by
    have := loc_leaf (r.map (X.site u))
    rwa [r.label,X.site_label] at this
  hom := fun e => (loc_adj _ _).mpr (r.skew.1 (X.site_hom e))
  p4 := X.p4
  col := X.col
  nice := X.nice

lemma reread_push (r : Refine Γ' Γ) (a : Target Γ') {X' : Annals Γ'}
    (p : (r.push a X').toData.Iso X.toData) : (reread r (ofAnnals X')).Iso (ofAnnals X) := by
  refine coupling_iso.mp (iso_trans ?_ (iso_symm (ofAnnals_data X)))
  refine iso_trans ?_ p
  obtain ⟨φ,adj,col,over⟩ := ofAnnals_data X'
  refine ⟨φ,adj,col,fun u => ?_⟩
  change r.map (X'.h (φ u)) = (reread r (ofAnnals X')).site u
  exact loc_injective ((congrArg (fun s => loc (r.map s)) (over u)).trans
    ((reread r (ofAnnals X')).site_loc u).symm)

/-- The links of X' are those of X, over refined locations. -/
lemma reading (r : Refine Γ' Γ) (a : Target Γ') {X' : Annals Γ'}
    (p : (r.push a X').toData.Iso X.toData) :
    ∃ e : (ofAnnals X').ι ≃ (ofAnnals X).ι,
      (∀ u v, (ofAnnals X').C.Adj u v ↔ (ofAnnals X).C.Adj (e u.1,u.2) (e v.1,v.2)) ∧
        ∀ u, (ofAnnals X).loc (e u.1,u.2) = loc (r.map ((ofAnnals X').site u)) :=
  reread_push r a p

lemma refine_live (r : Refine Γ' Γ) (h : Γ' z ≠ none) : Γ z ≠ none := by
  obtain ⟨F,e⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨p,a,t⟩ := spot_exists F
  obtain ⟨s,k,_⟩ := leaf_site (l:=(z,p)) ⟨F,e,t⟩
  have q := (r.map s).live
  rw [r.root,show s.z = z from congrArg Prod.fst k] at q
  rw [q]; simp

/-- A description by `Joined` only needs the locations at the cut and which ends of Z come from
which ends of E. -/
lemma joined_transfer {E' : Linking Θ'} {E : Linking Θ} {Z' : Linking Ω'} {Z : Linking Ω}
    {ν g} (e : E'.ι ≃ E.ι) (d : Z'.ι ≃ Z.ι)
    (ea : ∀ u v, E'.C.Adj u v ↔ E.C.Adj (e u.1,u.2) (e v.1,v.2))
    (da : ∀ u v, Z'.C.Adj u v ↔ Z.C.Adj (d u.1,u.2) (d v.1,v.2))
    (root : ∀ u, (E.loc (e u.1,u.2)).1 = c ↔ (E'.loc u).1 = c)
    (path : ∀ u, (E'.loc u).1 = c → E.loc (e u.1,u.2) = E'.loc u)
    (over : ∀ u w, (E'.loc u).1 ≠ c → Z'.loc w = E'.loc u →
      Z.loc (d w.1,w.2) = E.loc (e u.1,u.2))
    (J : Joined E' c Z' ν g) :
    Joined E c Z (ν ∘ e.symm) fun u => (d (g (e.symm u.1,u.2)).1,(g (e.symm u.1,u.2)).2) := by
  have back (u : Token E.ι) : ((e (e.symm u.1),u.2) : Token E.ι) = u :=
    Prod.ext (e.apply_symm_apply _) rfl
  have root' (u : Token E.ι) : (E'.loc (e.symm u.1,u.2)).1 = c ↔ (E.loc u).1 = c := by
    rw [← root,back]
  have off {u : Token E.ι} (h : (E.loc u).1 ≠ c) : (E'.loc (e.symm u.1,u.2)).1 ≠ c :=
    fun k => h ((root' u).mp k)
  have path' {u : Token E.ι} {l : Loc} (h : l.1 = c) (k : E.loc u = l) :
      E'.loc (e.symm u.1,u.2) = l := by
    have := path (e.symm u.1,u.2) ((root' u).mpr (by rw [k]; exact h))
    rw [back] at this
    exact this.symm.trans k
  refine ⟨fun h k => J.meet (path' rfl h) (path' rfl k),fun u h => ?_,fun u v h k => ?_,
    fun u v h k => ?_,fun u v h k q => ?_,fun w => ?_⟩
  · have := over _ _ (off h) (J.loc _ (off h))
    rwa [back] at this
  · exact d.injective.eq_iff.trans (J.link _ _ (off h) (off k))
  · refine (da _ _).symm.trans ((J.adj _ _ (off h) (off k)).trans ((ea _ _).trans ?_))
    rw [back,back]
  · have := J.inj _ _ (off h) (off k)
      (Prod.ext (d.injective (congrArg Prod.fst q)) (congrArg Prod.snd q :))
    exact Prod.ext (e.symm.injective (congrArg Prod.fst this)) (congrArg Prod.snd this :)
  · obtain ⟨u,h,k⟩ := J.all (d.symm w.1,w.2)
    refine ⟨(e u.1,u.2),fun q => h ((root u).mp q),?_⟩
    simp only [e.symm_apply_apply]
    rw [show (u.1,u.2) = u from rfl,k]
    exact Prod.ext (d.apply_symm_apply _) rfl

/-- For compound cut formulas used once on both sides, `Shallow` has exactly the results
of G8b. -/
theorem shallow_once (ne : ∀ a s, A ≠ lit a s) (f : Frame Γ Δ Ω i j A) (a : Target Γ)
    (b : Target Δ) (inc : Perm.Incomp Ω) (hX : JoinOK X) (hY : JoinOK Y)
    (o : OnceEach X Y i j A) : Shallow f X Y Z ↔ Reduce f X Y Z := by
  refine ⟨?_,shallow_of_reduce f a b inc⟩
  rintro ⟨Γ',Δ',Ω',r,s,t,a',b',c',f',X',Y',Z',x,y,⟨P,Q⟩,p,q,k,m⟩
  have large {Γ Δ Ω : ASeq} {f : Frame Γ Δ Ω i j A} {X Y Z} (h : Reduce f X Y Z) :
      Compound.Large Compound.graphs i j X Y Z := by
    cases A with
    | lit a s => exact (ne a s rfl).elim
    | conj | disj => exact h
  obtain ⟨c,h⟩ := exists_clear (f.finite a b)
  have h' : Clear Ω' c := fun z n => h z (refine_live t n)
  obtain ⟨e₁,a₁,l₁⟩ := reading r a' p
  obtain ⟨e₂,a₂,l₂⟩ := reading s b' q
  obtain ⟨e₃,a₃,l₃⟩ := reading t c' m
  -- a refinement keeps the roots, and the paths at the cut
  have at_ {Γ Γ' : ASeq} {r : Refine Γ' Γ} {R : Linking Γ'} (u : Token R.ι) :
      (loc (r.map (R.site u))).1 = (R.loc u).1 :=
    (r.root _).trans (congrArg Prod.fst (R.site_loc u))
  have fix {Γ Γ' : ASeq} {r : Refine Γ' Γ} {i} (x : r.Fixes i) {R : Linking Γ'} (u : Token R.ι)
      (n : (R.loc u).1 = i) : loc (r.map (R.site u)) = R.loc u := by
    have z : (R.site u).z = i := (congrArg Prod.fst (R.site_loc u)).trans n
    exact Prod.ext (at_ u) ((x.2 _ z).trans (congrArg Prod.snd (R.site_loc u)))
  have lone₁ : (ofAnnals X').Lone i A := by
    obtain ⟨u,v,w⟩ := o.1
    have key {u : Token (ofAnnals X').ι} {p} (n : (ofAnnals X').loc u = (i,p)) :
        (ofAnnals X).loc (e₁ u.1,u.2) = (i,p) := by
      rw [l₁,fix x u (by rw [n]),n]
    refine ⟨fun t => ?_,fun m n => ?_,fun m n t => (a₁ _ _).mpr (w (key m) (key n) t)⟩
    · obtain ⟨u,g⟩ := u t
      have back : ((e₁ (e₁.symm u.1),u.2) : Token _) = u :=
        Prod.ext (e₁.apply_symm_apply _) rfl
      have g' := l₁ (e₁.symm u.1,u.2)
      rw [back,g] at g'
      exact ⟨_,(fix x _ ((at_ _).symm.trans (congrArg Prod.fst g'.symm))).symm.trans g'.symm⟩
    · have := v (key m) (key n)
      exact Prod.ext (e₁.injective (congrArg Prod.fst this)) (congrArg Prod.snd this :)
  have lone₂ : (ofAnnals Y').Lone j A.dual := by
    obtain ⟨u,v,w⟩ := o.2
    have key {u : Token (ofAnnals Y').ι} {p} (n : (ofAnnals Y').loc u = (j,p)) :
        (ofAnnals Y).loc (e₂ u.1,u.2) = (j,p) := by
      rw [l₂,fix y u (by rw [n]),n]
    refine ⟨fun t => ?_,fun m n => ?_,fun m n t => (a₂ _ _).mpr (w (key m) (key n) t)⟩
    · obtain ⟨u,g⟩ := u t
      have back : ((e₂ (e₂.symm u.1),u.2) : Token _) = u :=
        Prod.ext (e₂.apply_symm_apply _) rfl
      have g' := l₂ (e₂.symm u.1,u.2)
      rw [back,g] at g'
      exact ⟨_,(fix y _ ((at_ _).symm.trans (congrArg Prod.fst g'.symm))).symm.trans g'.symm⟩
    · have := v (key m) (key n)
      exact Prod.ext (e₂.injective (congrArg Prod.fst this)) (congrArg Prod.snd this :)
  obtain ⟨ν,g,J⟩ := large_joined f' h' (single_of_lone f'.first lone₁)
    (single_of_lone f'.second lone₂) (large k)
  obtain ⟨W,w⟩ := Compound.reduce_total f a b inc hX hY
  obtain ⟨ν',g',J'⟩ := large_joined f h (single_of_lone f.first o.1)
    (single_of_lone f.second o.2) (large w)
  -- the ends of one input inside the encoded cut
  have side {Γ Γ' : ASeq} {r : Refine Γ' Γ} {i} {R : Linking Γ'} (x : r.Fixes i) (d : Bool)
      (off : ∀ u, (R.loc u).1 ≠ i → (R.loc u).1 ≠ c) (u : Token R.ι) :
      ((plant i c d (loc (r.map (R.site u)))).1 = c ↔ (plant i c d (R.loc u)).1 = c) ∧
        ((plant i c d (R.loc u)).1 = c →
          plant i c d (loc (r.map (R.site u))) = plant i c d (R.loc u)) := by
    by_cases n : (R.loc u).1 = i
    · rw [fix x u n]; exact ⟨Iff.rfl,fun _ => rfl⟩
    · have n' : (loc (r.map (R.site u))).1 ≠ i := by rw [at_]; exact n
      rw [plant_off n,plant_off n',at_]
      exact ⟨Iff.rfl,fun m => (off u n m).elim⟩
  have off₁ (u) (n : ((ofAnnals X').loc u).1 ≠ i) : ((ofAnnals X').loc u).1 ≠ c :=
    (plant_first f' h').off n ((ofAnnals X').leaf u).live
  have off₂ (u) (n : ((ofAnnals Y').loc u).1 ≠ j) : ((ofAnnals Y').loc u).1 ≠ c :=
    (plant_second f' h').off n ((ofAnnals Y').leaf u).live
  have context {Γ Γ' : ASeq} {r : Refine Γ' Γ} {i} {R : Linking Γ'} {d : Bool} {u : Token R.ι}
      {v : Token (ofAnnals Z').ι} (P : Part r t.map fun z => z ≠ i ∧ Γ z ≠ none)
      (n : (plant i c d (R.loc u)).1 ≠ c) (m : (ofAnnals Z').loc v = plant i c d (R.loc u)) :
      loc (t.map ((ofAnnals Z').site v)) = plant i c d (loc (r.map (R.site u))) := by
    have n₁ : (R.loc u).1 ≠ i := fun e => n (by rw [plant,ite_eq_left e])
    rw [plant_off n₁] at m
    rw [plant_off (by rw [at_]; exact n₁)]
    have z : ((ofAnnals Z').site v).z = (R.loc u).1 :=
      (congrArg Prod.fst ((ofAnnals Z').site_loc v)).trans (congrArg Prod.fst m)
    refine P.at' (by rw [z]; exact ⟨n₁,refine_live r (R.leaf u).live⟩) ?_
    rw [R.site_loc,(ofAnnals Z').site_loc,m]
  obtain ⟨ν₂,g₂,J₂⟩ : ∃ ν g, Joined ((ofAnnals X).encode (ofAnnals Y) f h) c (ofAnnals Z) ν g := by
    refine ⟨_,_,joined_transfer (E:=(ofAnnals X).encode (ofAnnals Y) f h)
      (E':=(ofAnnals X').encode (ofAnnals Y') f' h') (Equiv.sumCongr e₁ e₂) e₃ ?_ a₃ ?_ ?_ ?_ J⟩
    · have r₁ (u) : ((ofAnnals X).loc (e₁ u.1,u.2)).1 = i ↔ ((ofAnnals X').loc u).1 = i := by
        rw [l₁,at_]
      have r₂ (u) : ((ofAnnals Y).loc (e₂ u.1,u.2)).1 = j ↔ ((ofAnnals Y').loc u).1 = j := by
        rw [l₂,at_]
      rintro ⟨u|u,s⟩ ⟨v|v,s'⟩
      · exact a₁ (u,s) (v,s')
      · exact and_congr (r₁ (u,s)).symm (r₂ (v,s')).symm
      · exact and_congr (r₁ (v,s')).symm (r₂ (u,s)).symm
      · exact a₂ (u,s) (v,s')
    · rintro ⟨u|u,d⟩
      · have := (side x false off₁ (u,d)).1
        rw [← l₁] at this; exact this
      · have := (side y true off₂ (u,d)).1
        rw [← l₂] at this; exact this
    · rintro ⟨u|u,d⟩
      · have := (side x false off₁ (u,d)).2
        rw [← l₁] at this; exact this
      · have := (side y true off₂ (u,d)).2
        rw [← l₂] at this; exact this
    · rintro ⟨u|u,d⟩ v n m
      · have := context (R:=ofAnnals X') (u:=(u,d)) (d:=false) P n m
        rw [← l₁,← l₃] at this; exact this
      · have := context (R:=ofAnnals Y') (u:=(u,d)) (d:=true) Q n m
        rw [← l₂,← l₃] at this; exact this
  have same := J'.unique (encode_lone f h o) cut_at J₂
  exact (Compound.reduce_congr (iso_refl _) (iso_refl _) (ofAnnals_iso.mp same)).mp w

end PWS.LKStar.Opaque
