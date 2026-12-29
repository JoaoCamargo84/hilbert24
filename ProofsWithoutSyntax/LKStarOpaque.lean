import ProofsWithoutSyntax.LKStarRefine

/-!
# Cuts with residual roots that are not inspected

`Shallow` runs `Compound.Reduce` over refined contexts and reads the result over the given one. A
residual root is then only a list of the vertices that lie over it, and a refinement can list any
graph. At a compound formula a result exists iff each input passes the test of G6 at its cut
root. So for this reading the test at the two cut roots suffices, and it is necessary.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Opaque

open PWS.LKStar.Formula Hughes Mend
open Image (Annals JoinOK iso_refl iso_symm iso_trans rootsOf)
open Compound (Frame Target Reduce)
open Perm (Addr ASeq)
open Weak (Site FG)

variable {Γ Γ' Δ Δ' Ω Ω' : ASeq} {A : Formula} {i j z : Addr} {X X' : Annals Γ} {Y Y' : Annals Δ}
  {Z Z' : Annals Ω}

/-! ## Joining two refinements -/

/-- On the roots in S the map t is the refinement r. -/
structure Part (r : Refine Γ' Γ) (t : Site Ω' → Site Ω) (S : Addr → Prop) : Prop where
  low : ∀ {z}, S z → Ω' z = Γ' z
  high : ∀ {z}, S z → Ω z = Γ z
  map : ∀ u : Site Ω', S u.z → ∃ u' : Site Γ', loc u' = loc u ∧ loc (t u) = loc (r.map u')

namespace Part

variable {r : Refine Γ' Γ} {t : Site Ω' → Site Ω} {S : Addr → Prop}

lemma at' (p : Part r t S) {u : Site Ω'} (m : S u.z) {u' : Site Γ'} (e : loc u' = loc u) :
    loc (t u) = loc (r.map u') := by
  obtain ⟨v,a,b⟩ := p.map u m
  rw [b,loc_injective (a.trans e.symm)]

lemma hom (p : Part r t S) {u v : Site Ω'} (m : S u.z) (a : (Weak.target Ω').Adj u v) :
    (Weak.target Ω).Adj (t u) (t v) := by
  have a' := (loc_adj u v).mpr a
  have n : S v.z := (show u.z = v.z from a'.1) ▸ m
  obtain ⟨u',e,_⟩ := p.map u m
  obtain ⟨v',d,_⟩ := p.map v n
  rw [← loc_adj,p.at' m e,p.at' n d]
  refine (raw_congr (p.high ?_)).mpr ((loc_adj _ _).mpr (r.skew.1 ((loc_adj u' v').mp ?_)))
  · change S (r.map u').z
    rw [r.root]
    exact (show u'.z = u.z from congrArg Prod.fst e) ▸ m
  · rw [e,d]
    exact (raw_congr (p.low m)).mp a'

lemma lift (p : Part r t S) {u : Site Ω'} (m : S u.z) {w : Site Ω}
    (a : (Weak.target Ω).Adj (t u) w) :
    ∃ v, (Weak.target Ω').Adj u v ∧ ¬ (Weak.target Ω).Adj (t v) w := by
  obtain ⟨u',e,d⟩ := p.map u m
  have root : (r.map u').z = u.z := (r.root u').trans (congrArg Prod.fst e)
  have a' := (loc_adj _ _).mpr a
  rw [d] at a'
  have a'' := (raw_congr (p.high (z:=(r.map u').z) (root ▸ m))).mp a'
  obtain ⟨w',k,b⟩ := loc_neighbour a''
  obtain ⟨v',c,n⟩ := r.skew.2 u' w' b
  have c' := (loc_adj _ _).mpr c
  rw [e] at c'
  obtain ⟨v,f,g⟩ := loc_neighbour ((raw_congr (p.low m)).mpr c')
  have o : S v.z := (show u.z = v.z from ((loc_adj _ _).mpr g).1) ▸ m
  refine ⟨v,g,fun h => n ?_⟩
  have h' := (loc_adj _ _).mpr h
  rw [p.at' o f.symm,← k] at h'
  refine (loc_adj _ _).mp ((raw_congr (p.high ?_)).mp h')
  change S (r.map v').z
  rw [r.root]
  exact (show v.z = v'.z from congrArg Prod.fst f) ▸ o

end Part

/-- The refinement of the conclusion agrees with those of the premises. -/
def Glued (r : Refine Γ' Γ) (s : Refine Δ' Δ) (t : Refine Ω' Ω) (i j : Addr) : Prop :=
  Part r t.map (fun z => z ≠ i ∧ Γ z ≠ none) ∧ Part s t.map (fun z => z ≠ j ∧ Δ z ≠ none)

theorem glue (f : Frame Γ Δ Ω i j A) (r : Refine Γ' Γ) (s : Refine Δ' Δ)
    (p : ∀ z, Γ' z = none ↔ Γ z = none) (q : ∀ z, Δ' z = none ↔ Δ z = none)
    (hr : r.Fixes i) (hs : s.Fixes j) :
    ∃ (Ω' : ASeq) (t : Refine Ω' Ω), (∀ z, Ω' z = none ↔ Ω z = none) ∧
      Frame Γ' Δ' Ω' i j A ∧ Glued r s t i j := by
  let S (z : Addr) : Prop := z ≠ i ∧ Γ z ≠ none
  let T (z : Addr) : Prop := z ≠ j ∧ Δ z ≠ none
  let Ω' : ASeq := fun z => if S z then Γ' z else if T z then Δ' z else none
  have apart {z} (a : S z) (b : T z) : False := f.apart a.1 a.2 b.1 b.2
  have low {z} (a : S z) : Ω' z = Γ' z := ite_eq_left a
  have low' {z} (a : T z) : Ω' z = Δ' z :=
    (ite_eq_right fun b => apart b a).trans (ite_eq_left a)
  have high {z} (a : S z) : Ω z = Γ z := f.left a.1 a.2
  have high' {z} (a : T z) : Ω z = Δ z := f.right a.1 a.2
  have side {z} (a : Ω' z ≠ none) : S z ∨ T z := by
    by_contra n
    push Not at n
    exact a ((ite_eq_right n.1).trans (ite_eq_right n.2))
  have move {Λ Λ' : ASeq} (k : Refine Λ' Λ) (u : Site Ω') (a : Ω' u.z = Λ' u.z)
      (b : Ω u.z = Λ u.z) : ∃ w : Site Ω, w.label = u.label ∧ w.z = u.z ∧
        ∃ u' : Site Λ', loc u' = loc u ∧ loc w = loc (k.map u') := by
    have l := (leaf_congr (l:=loc u) a).mp (loc_leaf u)
    obtain ⟨u',e,h⟩ := leaf_site l
    have root : (k.map u').z = u.z := (k.root u').trans (congrArg Prod.fst e)
    obtain ⟨w,c,g⟩ := leaf_site ((leaf_congr (Γ:=Λ) (Δ:=Ω) (l:=loc (k.map u'))
      (by change Ω (k.map u').z = Λ (k.map u').z; rw [root]; exact b)).mpr (loc_leaf (k.map u')))
    exact ⟨w,g.trans ((k.label u').trans h),(congrArg Prod.fst c).trans root,u',e,c⟩
  have ex (u : Site Ω') : ∃ w : Site Ω, w.label = u.label ∧ w.z = u.z ∧
      (S u.z → ∃ u' : Site Γ', loc u' = loc u ∧ loc w = loc (r.map u')) ∧
      (T u.z → ∃ u' : Site Δ', loc u' = loc u ∧ loc w = loc (s.map u')) := by
    rcases side (z:=u.z) (by rw [u.live]; simp) with a|a
    · obtain ⟨w,x,y,h⟩ := move r u (low a) (high a)
      exact ⟨w,x,y,fun _ => h,fun b => (apart a b).elim⟩
    · obtain ⟨w,x,y,h⟩ := move s u (low' a) (high' a)
      exact ⟨w,x,y,fun b => (apart b a).elim,fun _ => h⟩
  choose m label root left right using ex
  have P : Part r m S := ⟨low,high,left⟩
  have Q : Part s m T := ⟨low',high',right⟩
  refine ⟨Ω',⟨m,⟨?_,?_⟩,label,root⟩,?_,?_,P,Q⟩
  · intro u v a
    rcases side (z:=u.z) (by rw [u.live]; simp) with b|b
    · exact P.hom b a
    · exact Q.hom b a
  · intro u w a
    rcases side (z:=u.z) (by rw [u.live]; simp) with b|b
    · exact P.lift b a
    · exact Q.lift b a
  · intro z
    by_cases a : S z
    · rw [low a,high a,p]
    by_cases b : T z
    · rw [low' b,high' b,q]
    · refine iff_of_true ((ite_eq_right a).trans (ite_eq_right b)) ?_
      by_contra n
      exact (f.cover n).elim a b
  · refine ⟨hr.1.trans f.first,hs.1.trans f.second,?_,?_,?_,?_⟩
    · exact fun a b => low ⟨a,mt (p _).mpr b⟩
    · exact fun a b => low' ⟨a,mt (q _).mpr b⟩
    · exact fun a b c d => f.apart a (mt (p _).mpr b) c (mt (q _).mpr d)
    · intro z a
      exact (side a).imp (fun b => ⟨b.1,mt (p z).mp b.2⟩) fun b => ⟨b.1,mt (q z).mp b.2⟩

lemma glued_refl (f : Frame Γ Δ Ω i j A) : Glued (.refl Γ) (.refl Δ) (.refl Ω) i j := by
  have key {Λ : ASeq} {S : Addr → Prop} (h : ∀ {z}, S z → Ω z = Λ z) :
      Part (.refl Λ) (Refine.refl Ω).map S := by
    refine ⟨h,h,fun u m => ?_⟩
    obtain ⟨u',e,_⟩ := leaf_site ((leaf_congr (l:=loc u) (h m)).mp (loc_leaf u))
    exact ⟨u',e,e.symm⟩
  exact ⟨key fun a => f.left a.1 a.2,key fun a => f.right a.1 a.2⟩

/-! ## The relation -/

/-- Reduce over refined contexts, and read the result over the given ones. -/
def Shallow (_f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) : Prop :=
  ∃ (Γ' Δ' Ω' : ASeq) (r : Refine Γ' Γ) (s : Refine Δ' Δ) (t : Refine Ω' Ω) (a : Target Γ')
    (b : Target Δ') (c : Target Ω') (f' : Frame Γ' Δ' Ω' i j A) (X' : Annals Γ') (Y' : Annals Δ')
    (Z' : Annals Ω'), r.Fixes i ∧ s.Fixes j ∧ Glued r s t i j ∧
      (r.push a X').toData.Iso X.toData ∧ (s.push b Y').toData.Iso Y.toData ∧
        Reduce f' X' Y' Z' ∧ (t.push c Z').toData.Iso Z.toData

/-- It contains the reduction of G8b. -/
theorem shallow_of_reduce (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ)
    (c : Perm.Incomp Ω) (r : Reduce f X Y Z) : Shallow f X Y Z := by
  have d : Target Ω := ⟨c,f.finite a b⟩
  exact ⟨Γ,Δ,Ω,.refl Γ,.refl Δ,.refl Ω,a,b,d,f,X,Y,Z,⟨rfl,fun _ _ => rfl⟩,⟨rfl,fun _ _ => rfl⟩,
    glued_refl f,Refine.refl_push a X,Refine.refl_push b Y,r,Refine.refl_push d Z⟩

theorem shallow_congr {f : Frame Γ Δ Ω i j A} (a : X.toData.Iso X'.toData)
    (b : Y.toData.Iso Y'.toData) (c : Z.toData.Iso Z'.toData) :
    Shallow f X Y Z ↔ Shallow f X' Y' Z' := by
  have go {X X' : Annals Γ} {Y Y' : Annals Δ} {Z Z' : Annals Ω} (a : X.toData.Iso X'.toData)
      (b : Y.toData.Iso Y'.toData) (c : Z.toData.Iso Z'.toData) (h : Shallow f X Y Z) :
      Shallow f X' Y' Z' := by
    obtain ⟨Γ',Δ',Ω',r,s,t,a',b',c',f',P,Q,R,x,y,g,p,q,k,o⟩ := h
    exact ⟨Γ',Δ',Ω',r,s,t,a',b',c',f',P,Q,R,x,y,g,iso_trans p a,iso_trans q b,k,iso_trans o c⟩
  exact ⟨go a b c,go (iso_symm a) (iso_symm b) (iso_symm c)⟩

/-- At a compound formula the test at the two cut roots is exactly the domain. -/
theorem shallow_defined (h : ∀ a s, A ≠ lit a s) (f : Frame Γ Δ Ω i j A) (a : Target Γ)
    (b : Target Δ) (c : Perm.Incomp Ω) (X : Annals Γ) (Y : Annals Δ) :
    (∃ Z, Shallow f X Y Z) ↔ Passes X i ∧ Passes Y j := by
  constructor
  · rintro ⟨Z,Γ',Δ',Ω',r,s,t,a',b',c',f',P,Q,R,x,y,_,p,q,k,_⟩
    obtain ⟨u,v⟩ := reduce_domain h f' a' b' k
    exact ⟨(passes_iso p).mp ((Refine.push_passes a' x).mpr (u i)),
      (passes_iso q).mp ((Refine.push_passes b' y).mpr (v j))⟩
  · rintro ⟨u,v⟩
    obtain ⟨Γ',r,a',P,l,x,p,m⟩ := linearize a X i
    obtain ⟨Δ',s,b',Q,l',y,q,m'⟩ := linearize b Y j
    obtain ⟨Ω',t,o,f',g⟩ := glue f r s l l' x y
    have d : Perm.Incomp Ω' := fun y z p q => c y z (mt (o y).mpr p) (mt (o z).mpr q)
    have c' : Target Ω' := ⟨d,f'.finite a' b'⟩
    have hx : JoinOK P := fun z => by
      by_cases e : z = i
      · subst e
        exact (Refine.push_passes a' x).mp ((passes_iso p).mpr u)
      · exact m z e
    have hy : JoinOK Q := fun z => by
      by_cases e : z = j
      · subst e
        exact (Refine.push_passes b' y).mp ((passes_iso q).mpr v)
      · exact m' z e
    obtain ⟨R,k⟩ := Compound.reduce_total f' a' b' d hx hy
    exact ⟨t.push c' R,Γ',Δ',Ω',r,s,t,a',b',c',f',P,Q,R,x,y,g,p,q,k,iso_refl _⟩

end PWS.LKStar.Opaque
