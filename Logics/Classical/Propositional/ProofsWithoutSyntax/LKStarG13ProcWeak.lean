import ProofsWithoutSyntax.LKStarG13ProcTwins
import ProofsWithoutSyntax.LKStarUnitETwinTest

/-!
# G13 I3: early collection with merging, against G7e for LK* and LK*W

G7e reduces a cut of LK* or LK*W and then keeps one vertex of each class of twins (`WeakReduce`).
`thin_iff`: for inputs without Mix the early procedure with merging does the same with its results
without merging. `early_weak`: the two relations agree iff an input uses its cut formula.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Proc

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals target JoinOK UnitOK Plain Collapse Thin Thins unitOK_plain
  collapse_exists)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound (Frame Blank Keeps Erases Reduce WeakReduce)
open PWS.LKStar.Units.Structural.G13.Dress
open PWS.LKStar.Units.Structural.G13.Whole (Fair)
open PWS.LKStar.Hughes (Linking Clear Plant start start_ok start_rest State Loc plant plant_at plant_off
  plant_first plant_second exists_clear cut_at cutTarget frame_facing)
open PWS.LKStar.Hughes.Linking
open PWS.LKStar.G13.Proc hiding Ends joins
open PWS.LKStar.Graph (litLabel)

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ} {Z U : Annals Ω}
  {E : Set ℕ} {r : Rule} {x : ℕ} {s : Bool}

/-- Twins of a linking are twins of its proof. -/
lemma Worn.twin_back {N : Linking (dressSeq E Γ)} (w : Wear N X) {k l : N.ι} (t : Twin N k l) :
    Image.Twin X (w.e ⟨(k,false),kept_false N k⟩) (w.e ⟨(l,false),kept_false N l⟩) := by
  have lk := w.loc ⟨(k,false),kept_false N k⟩
  have ll := w.loc ⟨(l,false),kept_false N l⟩
  refine ⟨?_,?_,fun v => ?_⟩
  · have a := N.leaf (k,false)
    rw [lk] at a
    have b := Hughes.leaf_unique a (leaf_spot (X.h (w.e ⟨(k,false),kept_false N k⟩)))
    have n := t.name
    refine tint_inj (b.symm.trans ?_)
    simp [litLabel,n,tint]
  · exact spot_inj (lk.symm.trans (t.loc.trans ll))
  · obtain ⟨u,rfl⟩ := w.e.surjective v
    rw [← w.adj,← w.adj]
    exact t.adj u.1

lemma plain_links {N : Linking (dressSeq E Γ)} (w : Worn N X) (p : Plain X) {k l : N.ι}
    (t : Twin N k l) : k = l := by
  obtain ⟨w⟩ := w
  have := w.e.injective (p _ _ (Worn.twin_back w t))
  exact congrArg (fun u : Body N => u.1.1) this

/-! ## The start has no twins -/

section Start

variable {f : Frame Γ Δ Ω i j A} {L : Linking (dressSeq {0} Γ)} {M : Linking (dressSeq {1} Δ)}

lemma plant_inj {Γ Δ : LKStar.Perm.ASeq} {i c : LKStar.Perm.Addr} {b : Bool} {A B : LKStar.Formula}
    (h : Plant Γ Δ i c b A B) {l m : Loc} (k : Γ l.1 ≠ none) (n : Γ m.1 ≠ none)
    (e : plant i c b l = plant i c b m) : l = m := by
  by_cases a : l.1 = i <;> by_cases o : m.1 = i
  · obtain ⟨z,p⟩ := l
    obtain ⟨w,q⟩ := m
    obtain rfl : z = i := a
    obtain rfl : w = z := o
    rw [plant_at,plant_at] at e
    simpa using e
  · rw [plant_off o] at e
    refine (h.off o n ?_).elim
    rw [← e]; simp [plant,a]
  · rw [plant_off a] at e
    refine (h.off a k ?_).elim
    rw [e]; simp [plant,o]
  · rwa [plant_off a,plant_off o] at e

/-- The links of the two inputs are not at the same leaf. -/
lemma plants_apart (f : Frame Γ Δ Ω i j A) (k : Clear (dressSeq {0,1} Ω) c) {l m : Loc} (a : dressSeq {0} Γ l.1 ≠ none)
    (b : dressSeq {1} Δ m.1 ≠ none) :
    plant (home i) c false l ≠ plant (home j) c true m := by
  have p := plant_first (frame f) k
  have q := plant_second (frame f) k
  intro e
  by_cases o : l.1 = home i <;> by_cases o' : m.1 = home j
  · obtain ⟨z,t⟩ := l
    obtain ⟨w,t'⟩ := m
    obtain rfl : z = home i := o
    obtain rfl : w = home j := o'
    rw [plant_at,plant_at] at e
    simp at e
  · rw [plant_off o'] at e
    refine (q.off o' b ?_).elim
    rw [← e]; simp [plant,o]
  · rw [plant_off o] at e
    refine (p.off o a ?_).elim
    rw [e]; simp [plant,o']
  · rw [plant_off o,plant_off o'] at e
    subst e
    exact (frame f).apart o a o' b

/-- For inputs without Mix no twins arise when the garbage of the start is collected. -/
lemma start_fine (k : Clear (dressSeq {0,1} Ω) c) (p : Worn L X) (q : Worn M Y)
    (tx : Perm.Incomp Γ) (ty : Perm.Incomp Δ) (jx : JoinOK X) (jy : JoinOK Y) (mx : Fair X)
    (my : Fair Y) (ux : Plain X) (uy : Plain Y) : Fine (start (frame f) k L M).X := by
  let S := L.encode M (frame f) k
  have l : S.Lifts (Hughes.Linking.both (X:=L) (Y:=M) (Sum.inl ⁻¹' S.hub) (Sum.inr ⁻¹' S.hub)) :=
    (iff_of_eq (congrArg S.Lifts (both_split (X:=L) (Y:=M) S.hub))).mpr S.lifts_hub
  obtain ⟨a,b,_⟩ := encode_lifts.mp l
  rintro (n|n) hn (m|m) hm t
  · have all := part_whole tx p jx mx a ⟨n,hn⟩
    refine congrArg Sum.inl (plain_links p ux ⟨t.name,plant_inj (plant_first (frame f) k)
      (L.leaf (n,false)).live (L.leaf (m,false)).live t.loc,fun u => ?_⟩)
    exact t.adj (.inl u.1,u.2) (show u.1 ∈ Sum.inl ⁻¹' S.hub from all ▸ trivial)
  · exact (plants_apart f k (L.leaf (n,false)).live (M.leaf (m,false)).live t.loc).elim
  · exact (plants_apart f k (L.leaf (m,false)).live (M.leaf (n,false)).live t.loc.symm).elim
  · have all := part_whole ty q jy my b ⟨n,hn⟩
    refine congrArg Sum.inr (plain_links q uy ⟨t.name,plant_inj (plant_second (frame f) k)
      (M.leaf (n,false)).live (M.leaf (m,false)).live t.loc,fun u => ?_⟩)
    exact t.adj (.inr u.1,u.2) (show u.1 ∈ Sum.inr ⁻¹' S.hub from all ▸ trivial)

end Start

/-! ## Representatives are the collapse of G7e -/

theorem collapse_worn {N : Linking (dressSeq E Ω)} (o : ∀ k, N.name k = 0 → ¬ Kept N (k,true))
    {K : Set N.ι} (h : Chosen true N K) (u : Worn N.core U) (z : Worn (N.keep K) Z) :
    Collapse U Z := by
  obtain ⟨u⟩ := u
  obtain ⟨z⟩ := z
  let e (v : Z.W) : U.W := u.e ⟨(⟨(z.e.symm v).1.1.val,h.sub (z.e.symm v).1.1.property⟩,
    (z.e.symm v).1.2),(z.e.symm v).2⟩
  have back (v : Z.W) : u.e.symm (e v) = ⟨(⟨(z.e.symm v).1.1.val,h.sub (z.e.symm v).1.1.property⟩,
    (z.e.symm v).1.2),(z.e.symm v).2⟩ := u.e.symm_apply_apply _
  have thins : Thins U Z e := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro v w q
      have q := (back v).symm.trans ((congrArg u.e.symm q).trans (back w))
      have q₁ := congrArg (fun t : Body N.core => t.1.1.val) q
      have q₂ := congrArg (fun t : Body N.core => t.1.2) q
      exact z.e.symm.injective (Subtype.ext (Prod.ext (Subtype.ext q₁) q₂))
    · intro v
      refine spot_inj ?_
      have a := z.loc (z.e.symm v)
      have b := u.loc ⟨(⟨(z.e.symm v).1.1.val,h.sub (z.e.symm v).1.1.property⟩,
        (z.e.symm v).1.2),(z.e.symm v).2⟩
      rw [z.e.apply_symm_apply] at a
      exact a.symm.trans b
    · intro v w
      have a := z.adj (z.e.symm v) (z.e.symm w)
      rw [z.e.apply_symm_apply,z.e.apply_symm_apply] at a
      exact a.symm.trans (u.adj ⟨(⟨(z.e.symm v).1.1.val,h.sub (z.e.symm v).1.1.property⟩,
        (z.e.symm v).1.2),(z.e.symm v).2⟩ ⟨(⟨(z.e.symm w).1.1.val,
          h.sub (z.e.symm w).1.1.property⟩,(z.e.symm w).1.2),(z.e.symm w).2⟩)
    · intro v w
      have a := z.col (z.e.symm v) (z.e.symm w)
      rw [z.e.apply_symm_apply,z.e.apply_symm_apply] at a
      refine a.symm.trans (Iff.trans ?_ (u.col _ _))
      exact ⟨fun q => Subtype.ext (congrArg (fun t : K => t.val) q),
        fun q => Subtype.ext (congrArg (fun t : N.hub => t.val) q)⟩
    · intro v
      obtain ⟨⟨⟨⟨k,m⟩,b⟩,kp⟩,rfl⟩ := u.e.surjective v
      obtain ⟨l,ml,hl,t⟩ := h.reps k m
      have kp' : Kept (N.keep K) (⟨l,ml⟩,b) := by
        rcases t with rfl|⟨_,t⟩
        · exact kp
        · cases b with
          | false => exact kept_false _ _
          | true => exact (o k t.name kp).elim
      refine ⟨z.e ⟨(⟨l,ml⟩,b),kp'⟩,?_⟩
      have there : e (z.e ⟨(⟨l,ml⟩,b),kp'⟩) = u.e ⟨(⟨l,hl⟩,b),kp'⟩ := by
        refine congrArg u.e (Subtype.ext ?_)
        have := z.e.symm_apply_apply ⟨(⟨l,ml⟩,b),kp'⟩
        rw [this]
      rw [there]
      rcases t with rfl|⟨_,t⟩
      · exact .inl rfl
      · cases b with
        | true => exact (o k t.name kp).elim
        | false =>
          exact .inr (Worn.twin_back u ⟨t.name,t.loc,fun v => t.adj (v.1.val,v.2) v.1.property⟩)
  refine ⟨⟨e,thins⟩,fun v w t => ?_⟩
  obtain ⟨a,b,t⟩ := Worn.twin z t
  exact z.e.symm.injective (Subtype.ext (Prod.ext (h.plain rfl _ _ t) (a.trans b.symm)))

/-! ## The relation with merging -/

section Weak

variable {f : Frame Γ Δ Ω i j A} {L : Linking (dressSeq {0} Γ)} {M : Linking (dressSeq {1} Δ)}
  {early thin : Bool} {N : Linking (dressSeq {0,1} Ω)}

/-- Every result of the start is a dressed proof. -/
lemma ends_worn (h : Clear (dressSeq {0,1} Ω) c) (l : Worn L X) (m : Worn M Y)
    (e : LKStar.G13.Proc.Ends early r thin (start (frame f) h L M) N) :
    ∃ Z, Worn N Z ∧ Eliminate early r thin f X Y Z := by
  obtain ⟨t,g,k,i⟩ := id e
  obtain ⟨Z,_,N',w,i'⟩ := sound (f:=f) h l m g k
  have w := w.onto (i'.symm.trans i)
  exact ⟨Z,w,L,M,N,c,h,l,m,w,e⟩

/-- **To merge during the early procedure is to merge at its end**, for inputs without Mix. -/
theorem thin_iff (f : Frame Γ Δ Ω i j A) (e : ∃ x s, dress A = .lit x s) (tx : Perm.Incomp Γ)
    (ty : Perm.Incomp Δ) (jx : JoinOK X) (jy : JoinOK Y) (mx : Fair X) (my : Fair Y)
    (ux : Plain X) (uy : Plain Y) :
    Eliminate true r true f X Y Z ↔ ∃ U, Eliminate true r false f X Y U ∧ Collapse U Z := by
  obtain ⟨x,s,e⟩ := e
  have at_ {c : Addr} (h : Clear (dressSeq {0,1} Ω) c) (L : Linking (dressSeq {0} Γ))
      (M : Linking (dressSeq {1} Δ)) : (start (frame f) h L M).Γ c =
        some (.conj (.lit x s) (.lit x (!s))) := by
    refine (cut_at (Ω:=dressSeq {0,1} Ω) (c:=c) (A:=dress A)).trans ?_
    rw [e]; rfl
  have off {V : Linking (dressSeq {0,1} Ω)} (g : Open spares V) (k : V.ι) (z : V.name k = 0) :
      ¬ Kept V (k,true) := by
    rintro ⟨y,o⟩
    exact home_off y (o ▸ g k z)
  constructor
  · rintro ⟨L,M,N,c,h,l,m,n,E⟩
    obtain ⟨T,K,K',g,cuts,rest,a,b,i₁,E'⟩ := runs_change (start_good (f:=f) h l m) (at_ h L M) rfl
      (start_fine (f:=f) h l m tx ty jx jy mx my ux uy) false E
    have rest := rest.trans (start_rest h)
    obtain ⟨Θ,C,V⟩ := T
    obtain rfl : Θ = dressSeq {0,1} Ω := (State.rest_empty cuts).symm.trans rest
    obtain rfl := chosen_hub b nofun
    obtain ⟨U,w,E'⟩ := ends_worn (f:=f) (N:=V.core) h l m E'
    exact ⟨U,E',collapse_worn (off g.opened) a w (n.onto i₁.symm)⟩
  · rintro ⟨U,⟨L,M,N,c,h,l,m,n,E⟩,k⟩
    obtain ⟨T,K,K',g,cuts,rest,a,b,i₁,E'⟩ := runs_change (start_good (f:=f) h l m) (at_ h L M) rfl
      (start_fine (f:=f) h l m tx ty jx jy mx my ux uy) true E
    have rest := rest.trans (start_rest h)
    obtain ⟨Θ,C,V⟩ := T
    obtain rfl : Θ = dressSeq {0,1} Ω := (State.rest_empty cuts).symm.trans rest
    obtain rfl := chosen_hub a nofun
    obtain ⟨Z',w,_⟩ := ends_worn (f:=f) (N:=V.keep K') h l m E'
    have col := collapse_worn (off g.opened) b (n.onto i₁.symm) w
    exact ⟨L,M,V.keep K',c,h,l,m,w.map (col.unique k),E'⟩

/-- If no input uses the cut formula, an early result has vertices of both inputs. -/
lemma both_sides (f : Frame Γ Δ Ω i j A) (e : dress A = .lit x s) (nx : ¬ Uses X i)
    (ny : ¬ Uses Y j) (h : Eliminate true r false f X Y U) :
    (∃ v, (U.h v).z ≠ i ∧ Γ (U.h v).z ≠ none) ∧ ∃ v, (U.h v).z ≠ j ∧ Δ (U.h v).z ≠ none := by
  obtain ⟨P,p⟩ := flat (E:={0}) X rfl
  obtain ⟨Q,q⟩ := flat (E:={1}) Y rfl
  have g := frame f
  rw [e] at g
  obtain ⟨W,w,k⟩ := (eliminate_flat p q f e g).mp h
  obtain ⟨c,h,_⟩ := id k
  have hP : ¬ Hughes.Meets P (home i) := fun k => nx (by
    have := (meets_iff p).mp k
    unfold Blank at this
    push Not at this
    exact this)
  have hQ : ¬ Hughes.Meets Q (home j) := fun k => ny (by
    have := (meets_iff q).mp k
    unfold Blank at this
    push Not at this
    exact this)
  obtain ⟨ψ,_,l⟩ := (Hughes.missed_early (fun k => hP k.1) h).mp k
  obtain ⟨w⟩ := w
  have key {E : Set ℕ} {Θ : ASeq} {i : Addr} (k : (Hughes.leftovers g P Q).ι)
      (o : Hughes.Linking.Own (dressSeq E Θ) (home i) ((Hughes.leftovers g P Q).loc (k,false)).1) :
      ∃ v, (U.h v).z ≠ i ∧ Θ (U.h v).z ≠ none := by
    have a := w.loc ⟨(ψ k,false),kept_false _ _⟩
    rw [show (Hughes.ofAnnals W).loc (ψ k,false) = _ from l (k,false)] at a
    refine ⟨w.e ⟨(ψ k,false),kept_false _ _⟩,?_,?_⟩
    · rw [a] at o
      exact fun q => o.1 (congrArg home q)
    · rw [a] at o
      exact fun q => o.2 (by
        change dressSeq E Θ (home _) = none
        rw [dress_home,q]; rfl)
  constructor
  · obtain ⟨k⟩ := Fintype.card_pos_iff.mp
      ((Hughes.spare_card (frame_facing g).left).mp (Hughes.spare_missed hP))
    exact key (.inl k) (Hughes.Linking.extras_own _ (k,false))
  · obtain ⟨k⟩ := Fintype.card_pos_iff.mp
      ((Hughes.spare_card (frame_facing g).right).mp (Hughes.spare_missed hQ))
    exact key (.inr k) (Hughes.Linking.extras_own _ (k,false))

/-- A collapse has a vertex at each site of the proof. -/
lemma collapse_sites (k : Collapse U Z) (v : U.W) : ∃ w, Z.h w = U.h v := by
  obtain ⟨⟨e,t⟩,_⟩ := k
  obtain ⟨w,a⟩ := t.reps v
  exact ⟨w,(t.site w).trans a.site.symm⟩

/-- **I3 for LK* and LK*W with units, without Mix.** At a cut on a literal, ⊤ or ⊥ the early
procedure with merging and G7e have the same results iff an input uses its cut formula. -/
theorem early_weak (f : Frame Γ Δ Ω i j A) (e : ∃ x s, dress A = .lit x s)
    (fin : Structural.Image.FiniteRoots Ω) (tx : Perm.Incomp Γ) (ty : Perm.Incomp Δ)
    (jx : JoinOK X) (jy : JoinOK Y) (mx : Fair X) (my : Fair Y) (ux : UnitOK X) (uy : UnitOK Y) :
    (∀ Z, Eliminate true r true f X Y Z ↔ WeakReduce f X Y Z) ↔ Uses X i ∨ Uses Y j := by
  have px := (unitOK_plain jx).mp ux
  have py := (unitOK_plain jy).mp uy
  constructor
  · intro same
    by_contra n
    push Not at n
    obtain ⟨Z,z⟩ := total true r true f fin X Y
    obtain ⟨V,red,k⟩ := (same Z).mp z
    obtain ⟨U,h,k'⟩ := (thin_iff f e tx ty jx jy mx my px py).mp z
    obtain ⟨x,s,e⟩ := e
    obtain ⟨⟨u,a,a'⟩,v,b,b'⟩ := both_sides f e n.1 n.2 h
    -- the sites of U are those of V
    have move (u : U.W) : ∃ w, V.h w = U.h u := by
      obtain ⟨w,q⟩ := collapse_sites k' u
      obtain ⟨⟨e,t⟩,_⟩ := k
      exact ⟨e w,(t.site w).symm.trans q⟩
    have nx : Blank X i := fun v m => n.1 ⟨v,m⟩
    have ny : Blank Y j := fun v m => n.2 ⟨v,m⟩
    rcases (blank_reduce f e (.inl nx)).mp red with ⟨_,φ,_,_,c⟩|⟨_,φ,_,_,c⟩
    · obtain ⟨w,q⟩ := move v
      obtain ⟨y,rfl⟩ := φ.surjective w
      have q := (c y).1.symm.trans (congrArg Site.z q)
      rw [← q] at b b'
      exact f.apart (nx y) (by rw [(X.h y).live]; simp) b b'
    · obtain ⟨w,q⟩ := move u
      obtain ⟨y,rfl⟩ := φ.surjective w
      have q := (c y).1.symm.trans (congrArg Site.z q)
      rw [← q] at a a'
      exact f.apart a a' (ny y) (by rw [(Y.h y).live]; simp)
  · intro h Z
    rw [thin_iff f e tx ty jx jy mx my px py]
    exact exists_congr fun U =>
      and_congr_left fun _ => (early_fair f e fin tx ty jx jy mx my).mpr h U

end Weak

end PWS.LKStar.Units.Structural.G13.Proc
