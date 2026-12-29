import ProofsWithoutSyntax.LKStarG13Worn

/-!
# G13 I: dressing an Annals proof, isomorphisms and the join test
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Dress

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals target target_here row shape FG JoinOK Signing signing Transfer)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Hughes (Loc Leaf raw raw_at raw_leaf leaf_unique Linking along along_p4 ofAnnals)
open PWS.LKStar.Hughes.Linking (Lifts)
open PWS.LKStar.Mend (TightAt)
open PWS.LKStar.Image (Test hit down)

variable {z w i j c : Addr} {d d' : ℕ} {E E' : Set ℕ} {Γ Δ Ω : ASeq} {A : Formula} {p q : Path}
  {a : Atom ℕ} {L : Linking (dressSeq E Γ)} {L' : Linking (dressSeq E' Γ)} {X X' : Annals Γ}

/-! ## Dressing -/

/-- The same data, given by a map from the vertices to the tokens. -/
def Wear.of (g : X.W → Token L.ι) (inj : Function.Injective g) (all : ∀ u, Kept L u ↔ ∃ x, g x = u)
    (adj : ∀ x y, L.C.Adj (g x) (g y) ↔ X.C.Adj x y)
    (col : ∀ x y, (g x).1 = (g y).1 ↔ X.colouring.r x y) (loc : ∀ x, L.loc (g x) = spot (X.h x)) :
    Wear L X :=
  let f : X.W → Body L := fun x => ⟨g x,(all _).mpr ⟨x,rfl⟩⟩
  have bij : Function.Bijective f := ⟨fun x y e => inj (congrArg Subtype.val e),fun u =>
    let ⟨x,e⟩ := (all u.1).mp u.2
    ⟨x,Subtype.ext e⟩⟩
  have back (x) : (Equiv.ofBijective f bij).symm (f x) = x := Equiv.ofBijective_symm_apply_apply f bij x
  { e := (Equiv.ofBijective f bij).symm
    adj := fun u v => by
      obtain ⟨x,rfl⟩ := bij.2 u
      obtain ⟨y,rfl⟩ := bij.2 v
      rw [back,back]; exact adj x y
    col := fun u v => by
      obtain ⟨x,rfl⟩ := bij.2 u
      obtain ⟨y,rfl⟩ := bij.2 v
      rw [back,back]; exact col x y
    loc := fun u => by
      obtain ⟨x,rfl⟩ := bij.2 u
      rw [back]; exact loc x }

section Make

variable {ι : Type} (σ : Signing X ι) (d)

/-- The place of a token: a vertex keeps its place, a missing end goes to the spare root. -/
def seatOf (u : Token ι) : Loc :=
  if h : ∃ x, σ.e x = u then spot (X.h h.choose) else (spare d,[])

lemma seat_at (x : X.W) : seatOf d σ (σ.e x) = spot (X.h x) := by
  have h : ∃ y, σ.e y = σ.e x := ⟨x,rfl⟩
  rw [seatOf,dite_eq_left h,σ.e.injective h.choose_spec]

lemma seat_away {u : Token ι} (h : ¬ ∃ x, σ.e x = u) : seatOf d σ u = (spare d,[]) := by
  rw [seatOf,dite_eq_right h]

/-- The names of the links, with 0 for the singletons. -/
def tag (k : ι) : ℕ := match σ.name k with
  | none => 0
  | some a => a+1

lemma tag_label (x : X.W) : litLabel (tag σ) (σ.e x) = tint (X.h x).label := by
  rw [σ.label]
  have live := (σ.live (σ.e x)).mp ⟨x,rfl⟩
  unfold litLabel unitLabel tag
  cases h : σ.name (σ.e x).1 with
  | none =>
    rw [h] at live
    have : (σ.e x).2 = false := by simpa [hasEnd] using live
    simp [this,tint]
  | some a => cases (σ.e x).2 <;> simp [tint]

/-- A missing end belongs to a singleton. -/
lemma tag_away {u : Token ι} (h : ¬ ∃ x, σ.e x = u) : u.2 = true ∧ σ.name u.1 = none := by
  have := mt (σ.live u).mpr h
  rcases hu : u.2 with _|_ <;> cases hn : σ.name u.1 <;> simp_all [hasEnd]

lemma edge_ends {u v : Token ι} (h : σ.C.Adj u v) : ∃ x y, σ.e x = u ∧ σ.e y = v ∧ X.C.Adj x y :=
  let ⟨x,y,a,b,c⟩ := h
  ⟨x,y,b,c,a⟩

/-- The linking of a signed Annals proof. -/
def make [Fintype ι] (m : d ∈ E) : Linking (dressSeq E Γ) where
  ι := ι
  C := σ.C
  loc := seatOf d σ
  name := tag σ
  leaf u := by
    by_cases h : ∃ x, σ.e x = u
    · obtain ⟨x,rfl⟩ := h
      rw [seat_at,tag_label]
      exact leaf_spot _
    · obtain ⟨a,b⟩ := tag_away σ h
      rw [seat_away d σ h]
      refine ⟨_,dress_spare m,?_⟩
      simp [litLabel,a,tag,b,Hughes.Spot]
  hom := by
    intro u v h
    obtain ⟨x,y,rfl,rfl,h'⟩ := edge_ends σ h
    rw [seat_at,seat_at]
    exact (adj_spot _ _).mpr (X.isSkewFibration.1 h')
  p4 := by
    rintro u v w x ⟨a,b,c,d',e,f⟩
    obtain ⟨u,v,rfl,rfl,a'⟩ := edge_ends σ a
    obtain ⟨w,x,rfl,rfl,c'⟩ := edge_ends σ c
    exact (isCograph_iff.mp X.isCograph).2 u v w x ⟨a',(σ.adj _ _).mp b,c',mt (σ.adj _ _).mpr d',
      mt (σ.adj _ _).mpr e,mt (σ.adj _ _).mpr f⟩
  col := by
    intro u v h k
    obtain ⟨x,y,rfl,rfl,k'⟩ := edge_ends σ k
    exact X.isColouring ((σ.colour x y).mpr h) k'
  nice := by
    refine ⟨fun u => ?_,fun U hU hM => ?_⟩
    · rw [wire_class]; exact (Set.ncard_insert_le _ _).trans (by simp)
    · obtain ⟨⟨u,m⟩,all⟩ := hM
      have inside {u} (m : u ∈ U) : ∃ x, σ.e x = u := by
        obtain ⟨v,⟨_,h⟩,_⟩ := all u m
        obtain ⟨x,_,e,_⟩ := edge_ends σ h
        exact ⟨x,e⟩
      refine X.isNice.2 (σ.e ⁻¹' U) ?_ ⟨?_,?_⟩
      · intro x mx
        have ends (s : Bool) : ((σ.e x).1,s) ∈ U := (hU _ mx).2 (rfl : (σ.e x).1 = (σ.e x).1)
        have cls : σ.e '' PWS.colourClass X.colouring x = {((σ.e x).1,false),((σ.e x).1,true)} := by
          ext ⟨k,s⟩
          rw [Set.mem_insert_iff,Set.mem_singleton_iff]
          constructor
          · rintro ⟨y,n,e⟩
            have := (σ.colour x y).mp n
            rw [e] at this
            cases s
            · exact .inl (Prod.ext this.symm rfl)
            · exact .inr (Prod.ext this.symm rfl)
          · rintro (e|e) <;> rw [e]
            · obtain ⟨y,n⟩ := inside (ends false)
              exact ⟨y,(σ.colour x y).mpr (by rw [n]),n⟩
            · obtain ⟨y,n⟩ := inside (ends true)
              exact ⟨y,(σ.colour x y).mpr (by rw [n]),n⟩
        constructor
        · rw [← Set.ncard_image_of_injective _ σ.e.injective,cls]
          exact Set.ncard_pair (by simp)
        · intro y n
          exact (hU _ mx).2 (show (σ.e x).1 = (σ.e y).1 from (σ.colour x y).mp n)
      · obtain ⟨x,rfl⟩ := inside m
        exact ⟨x,m⟩
      · intro x mx
        obtain ⟨v,⟨a,b⟩,q⟩ := all _ mx
        obtain ⟨y,rfl⟩ := inside a
        refine ⟨y,⟨a,(σ.adj _ _).mp b⟩,fun t ⟨k,l⟩ => ?_⟩
        exact σ.e.injective (q _ ⟨k,(σ.adj _ _).mpr l⟩)

variable [Fintype ι] {d} (m : d ∈ E)

lemma make_kept (u : Token ι) : Kept (make d σ m) u ↔ ∃ x, σ.e x = u := by
  constructor
  · rintro ⟨z,h⟩
    by_contra n
    change (seatOf d σ u).1 = _ at h
    rw [seat_away d σ n] at h
    exact home_spare h.symm
  · rintro ⟨x,rfl⟩
    exact ⟨(X.h x).z,congrArg Prod.fst (seat_at d σ x)⟩

def make_wear : Wear (make d σ m) X :=
  .of (L:=make d σ m) σ.e σ.e.injective (make_kept σ m) (fun x y => σ.adj x y)
    (fun x y => (σ.colour x y).symm) (seat_at d σ)

end Make

/-- A dressed proof lifts. -/
lemma Worn.lifts (h : Worn L X) : L.Lifts Set.univ := by
  obtain ⟨w⟩ := h
  intro u _ y r
  obtain ⟨z,hz,hy⟩ := adj_homes r
  let u' : Body L := ⟨u,z,hz⟩
  obtain ⟨b,l⟩ := (raw_leaf r).2
  obtain ⟨s,rfl,_⟩ := leaf_home l hy
  have r' : (target Γ).Adj (X.h (w.e u')) s := by
    rw [show L.loc u = spot (X.h (w.e u')) from w.loc u'] at r
    exact (adj_spot _ _).mp r
  obtain ⟨v,a,n⟩ := X.isSkewFibration.2 _ _ r'
  obtain ⟨v,rfl⟩ := w.e.surjective v
  refine ⟨v.1,Set.mem_univ _,(w.adj u' v).mpr a,?_⟩
  rw [w.loc v]
  exact mt (adj_spot _ _).mp n

/-- **Every Annals proof can be dressed**, with any spare root. -/
theorem dressed (X : Annals Γ) (m : d ∈ E) : ∃ L : Linking (dressSeq E Γ),
    Worn L X ∧ ∀ u, ¬ Kept L u → L.loc u = (spare d,[]) := by
  obtain ⟨σ⟩ := signing X
  let _ : Fintype (Quotient X.colouring) := Fintype.ofFinite _
  refine ⟨make d σ m,⟨make_wear σ m⟩,fun u n => seat_away d σ ?_⟩
  exact mt (make_kept σ m u).mpr n

/-! ## Isomorphisms -/

/-- Isomorphic linkings come from isomorphic proofs. -/
theorem Worn.iso (h : Worn L X) (h' : Worn L' X') (k : L.Iso L') : X.toData.Iso X'.toData := by
  obtain ⟨w⟩ := h
  obtain ⟨w'⟩ := h'
  obtain ⟨e,a,b⟩ := k
  have kept (u : Token L.ι) : Kept L u ↔ Kept L' (e u.1,u.2) := by
    unfold Kept
    rw [b u]
  let g : Body L ≃ Body L' :=
    { toFun := fun u => ⟨(e u.1.1,u.1.2),(kept u.1).mp u.2⟩
      invFun := fun v => ⟨(e.symm v.1.1,v.1.2),(kept _).mpr (by
        simp only [Equiv.apply_symm_apply]; exact v.2)⟩
      left_inv := fun u => Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl)
      right_inv := fun v => Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl) }
  refine ⟨(w.e.symm.trans g).trans w'.e,fun x y => ?_,fun x y => ?_,fun x => ?_⟩
  · obtain ⟨u,rfl⟩ := w.e.surjective x
    obtain ⟨v,rfl⟩ := w.e.surjective y
    change X.C.Adj (w.e u) (w.e v) ↔ X'.C.Adj (w'.e (g (w.e.symm (w.e u)))) (w'.e (g (w.e.symm (w.e v))))
    rw [w.e.symm_apply_apply,w.e.symm_apply_apply,← w.adj,← w'.adj]
    exact a u.1 v.1
  · obtain ⟨u,rfl⟩ := w.e.surjective x
    obtain ⟨v,rfl⟩ := w.e.surjective y
    change X.colouring.r (w.e u) (w.e v) ↔
      X'.colouring.r (w'.e (g (w.e.symm (w.e u)))) (w'.e (g (w.e.symm (w.e v))))
    rw [w.e.symm_apply_apply,w.e.symm_apply_apply,← w.col,← w'.col]
    exact e.injective.eq_iff.symm
  · obtain ⟨u,rfl⟩ := w.e.surjective x
    change X'.h (w'.e (g (w.e.symm (w.e u)))) = X.h (w.e u)
    rw [w.e.symm_apply_apply]
    apply spot_inj
    rw [← w'.loc,← w.loc]
    exact b u.1

lemma Worn.map (h : Worn L X) (k : X.toData.Iso X'.toData) : Worn L X' := by
  obtain ⟨w⟩ := h
  obtain ⟨f,a,b,c⟩ := k
  let f' : X.W ≃ X'.W := f
  refine ⟨⟨w.e.trans f',fun u v => (w.adj u v).trans (a _ _),fun u v => (w.col u v).trans (b _ _),
    fun u => (w.loc u).trans (congrArg spot (c _).symm)⟩⟩

lemma Worn.onto {L' : Linking (dressSeq E' Γ)} (h : Worn L X) (k : L.Iso L') : Worn L' X := by
  obtain ⟨w⟩ := h
  obtain ⟨e,a,b⟩ := k
  have kept (u : Token L.ι) : Kept L u ↔ Kept L' (e u.1,u.2) := by
    unfold Kept
    rw [b u]
  let g : Body L ≃ Body L' :=
    { toFun := fun u => ⟨(e u.1.1,u.1.2),(kept u.1).mp u.2⟩
      invFun := fun v => ⟨(e.symm v.1.1,v.1.2),(kept _).mpr (by
        simp only [Equiv.apply_symm_apply]; exact v.2)⟩
      left_inv := fun u => Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl)
      right_inv := fun v => Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl) }
  refine ⟨⟨g.symm.trans w.e,fun u v => ?_,fun u v => ?_,fun u => ?_⟩⟩
  · obtain ⟨u,rfl⟩ := g.surjective u
    obtain ⟨v,rfl⟩ := g.surjective v
    change _ ↔ X.C.Adj (w.e (g.symm (g u))) (w.e (g.symm (g v)))
    rw [g.symm_apply_apply,g.symm_apply_apply,← w.adj]
    exact (a u.1 v.1).symm
  · obtain ⟨u,rfl⟩ := g.surjective u
    obtain ⟨v,rfl⟩ := g.surjective v
    change _ ↔ X.colouring.r (w.e (g.symm (g u))) (w.e (g.symm (g v)))
    rw [g.symm_apply_apply,g.symm_apply_apply,← w.col]
    exact e.injective.eq_iff
  · obtain ⟨u,rfl⟩ := g.surjective u
    change _ = spot (X.h (w.e (g.symm (g u))))
    rw [g.symm_apply_apply,← w.loc]
    exact b u.1

/-- The missing ends all lie at one spare root. -/
def Single (L : Linking (dressSeq E Γ)) (d : ℕ) : Prop := ∀ u, ¬ Kept L u → L.loc u = (spare d,[])

lemma single_of (L : Linking (dressSeq {d} Γ)) : Single L d := by
  intro u n
  obtain ⟨⟨d',m,e⟩,_⟩ := leaf_away (L.leaf u) n
  rw [e,Set.mem_singleton_iff.mp m]

/-- F tells where the missing end of a singleton at a root lies. -/
def Marked (F : Addr → Loc) (L : Linking (dressSeq E Γ)) : Prop :=
  ∀ u, ¬ Kept L u → L.loc u = F (L.loc (u.1,false)).1

/-- **Isomorphic proofs have isomorphic linkings**, if the missing ends lie at the same places. -/
theorem Worn.back_by (h : Worn L X) (h' : Worn L' X') {F : Addr → Loc} (s : Marked F L)
    (s' : Marked F L') (k : X.toData.Iso X'.toData) : L.Iso L' := by
  have b := h.bare
  have b' := h'.bare
  obtain ⟨w⟩ := h
  obtain ⟨w'⟩ := h'
  obtain ⟨f,a,c,o⟩ := k
  let f' : X.W ≃ X'.W := f
  let g : Body L ≃ Body L' := (w.e.trans f').trans w'.e.symm
  have we (u) : w'.e (g u) = f' (w.e u) := w'.e.apply_symm_apply _
  have adj (u v : Body L) : L.C.Adj u.1 v.1 ↔ L'.C.Adj (g u).1 (g v).1 := by
    rw [w.adj,w'.adj,we,we]; exact a _ _
  have col (u v : Body L) : u.1.1 = v.1.1 ↔ (g u).1.1 = (g v).1.1 := by
    rw [w.col,w'.col,we,we]; exact c _ _
  have loc (u : Body L) : L'.loc (g u).1 = L.loc u.1 := by
    rw [w'.loc,w.loc,we]; exact congrArg spot (o _)
  -- the sign of a token is read off from its leaf
  have sign (u : Body L) : (g u).1.2 = u.1.2 := by
    have p := L.leaf u.1
    have q := L'.leaf (g u).1
    rw [loc u] at q
    have key : litLabel L.name u.1 = litLabel L'.name (g u).1 := by
      obtain ⟨s₁,e₁,t₁,_⟩ := leaf_home p u.2.choose_spec
      obtain ⟨s₂,e₂,t₂,_⟩ := leaf_home q u.2.choose_spec
      rw [← t₁,← t₂,spot_inj (e₁.trans e₂.symm)]
    unfold litLabel at key
    cases h₁ : (g u).1.2 <;> cases h₂ : u.1.2 <;> simp [h₁,h₂] at key ⊢
  let r (i : L.ι) : Body L := ⟨(i,false),kept_false L i⟩
  let m (i : L.ι) : L'.ι := (g (r i)).1.1
  have rep (u : Body L) : (g u).1 = (m u.1.1,u.1.2) :=
    Prod.ext ((col u (r u.1.1)).mp rfl) (sign u)
  have inj : Function.Injective m := fun i j e => (col (r i) (r j)).mpr e
  have sur : Function.Surjective m := by
    intro j
    obtain ⟨u,e⟩ := g.surjective ⟨(j,false),kept_false L' j⟩
    refine ⟨u.1.1,?_⟩
    have := rep u
    rw [e] at this
    exact (congrArg Prod.fst this).symm
  -- a missing end goes to a missing end
  have kept (u : Token L.ι) : Kept L u ↔ Kept L' (m u.1,u.2) := by
    constructor
    · intro h
      have := (g ⟨u,h⟩).2
      rwa [rep ⟨u,h⟩] at this
    · intro h
      obtain ⟨v,e⟩ := g.surjective ⟨_,h⟩
      have := (rep v).symm.trans (congrArg Subtype.val e)
      have q : m v.1.1 = m u.1 := (congrArg Prod.fst this :)
      have r : v.1 = u := Prod.ext (inj q) (congrArg Prod.snd this :)
      exact r ▸ v.2
  refine ⟨Equiv.ofBijective m ⟨inj,sur⟩,fun u v => ?_,fun u => ?_⟩
  · change _ ↔ L'.C.Adj (m u.1,u.2) (m v.1,v.2)
    constructor
    · intro e
      obtain ⟨hu,hv⟩ := kept_adj e
      have := (adj ⟨u,hu⟩ ⟨v,hv⟩).mp e
      rwa [rep ⟨u,hu⟩,rep ⟨v,hv⟩] at this
    · intro e
      obtain ⟨hu,hv⟩ := kept_adj e
      have hu := (kept u).mpr hu
      have hv := (kept v).mpr hv
      refine (adj ⟨u,hu⟩ ⟨v,hv⟩).mpr ?_
      rwa [rep ⟨u,hu⟩,rep ⟨v,hv⟩]
  · change L'.loc (m u.1,u.2) = L.loc u
    by_cases h : Kept L u
    · have := loc ⟨u,h⟩
      rwa [rep ⟨u,h⟩] at this
    · have o := loc (r u.1)
      rw [rep (r u.1)] at o
      have o : L'.loc (m u.1,false) = L.loc (u.1,false) := o
      rw [s u h,s' _ (mt (kept u).mpr h),o]

/-- The case of one spare root. -/
theorem Worn.back (h : Worn L X) (h' : Worn L' X') (s : Single L d) (s' : Single L' d)
    (k : X.toData.Iso X'.toData) : L.Iso L' :=
  h.back_by h' (F:=fun _ => (spare d,[])) s s' k

/-! ## The join test -/

lemma test_dress {V : Type} {G : SimpleGraph V} (A : Formula) (P : V → Path → Prop) :
    Test G (dress A) P ↔ Test G (shape A) P := by
  induction A generalizing P with
  | lit | top | bot => exact Iff.rfl
  | conj A B i j => exact and_congr Iff.rfl (and_congr (i _) (j _))
  | disj A B i j => exact and_congr (i _) (j _)

/-- The rows of the linking at an old root are the rows of the proof. -/
lemma Wear.transfer (w : Wear L X) (z : Addr) :
    Transfer X.C (row X.h z) L.C (L.rows (home z)) ((w.e.symm.toEmbedding).trans ⟨Subtype.val,Subtype.val_injective⟩) := by
  have e (x : X.W) : ((w.e.symm.toEmbedding).trans ⟨Subtype.val,Subtype.val_injective⟩) x
    = (w.e.symm x).1 := rfl
  constructor
  · intro x y
    rw [e,e,w.adj,w.e.apply_symm_apply,w.e.apply_symm_apply]
  · intro x s
    rw [e]
    change _ ↔ L.loc (w.e.symm x).1 = (home z,s)
    rw [w.loc,w.e.apply_symm_apply]
    constructor
    · rintro ⟨rfl,rfl⟩; rfl
    · intro h
      exact ⟨home_inj.mp (congrArg Prod.fst h),congrArg Prod.snd h⟩
  · rintro u ⟨s,h⟩
    have h : L.loc u = (home z,s) := h
    exact ⟨w.e ⟨u,z,congrArg Prod.fst h⟩,by rw [e,w.e.symm_apply_apply]⟩

/-- The test at one root. -/
def Passes (X : Annals Γ) (z : Addr) : Prop := ∀ A, Γ z = some A → Test X.C (shape A) (row X.h z)

lemma joinOK_iff (X : Annals Γ) : JoinOK X ↔ ∀ z, Passes X z := Iff.rfl

lemma passes_free (X : Annals Γ) (m : Γ z = none) : Passes X z :=
  fun A h => by rw [m] at h; cases h

/-- **The join test is the same for the proof and for its linking.** -/
theorem Worn.tight (h : Worn L X) (z : Addr) : TightAt L (home z) ↔ Passes X z := by
  have l := h.lifts
  obtain ⟨w⟩ := h
  cases m : Γ z with
  | none =>
    refine iff_of_true (fun x y v q _ _ _ r => ?_) (passes_free X m)
    obtain ⟨F,e,_⟩ := r.2
    rw [q,dress_home,m] at e
    cases e
  | some A =>
    have m' : dressSeq E Γ (home z) = some (dress A) := by rw [dress_home,m]; rfl
    rw [Mend.tight_at_iff l m',test_dress,← (w.transfer z).test]
    constructor
    · intro t B k
      cases Option.some.inj (m.symm.trans k)
      exact t
    · exact fun t => t A m

/-- Spare roots pass for a trivial reason. -/
lemma tight_spare (L : Linking (dressSeq E Γ)) (h : ∀ z, c ≠ home z) : TightAt L c := by
  intro x y v q a _ _ _
  obtain ⟨z,e,_⟩ := adj_homes (L.hom a)
  exact (h z (q.symm.trans e)).elim

theorem Worn.joinOK (h : Worn L X) : L.Tight ↔ JoinOK X := by
  rw [Mend.tight_all,joinOK_iff]
  constructor
  · exact fun t z => (h.tight z).mp (t _)
  · intro t c
    by_cases k : ∃ z, c = home z
    · obtain ⟨z,rfl⟩ := k; exact (h.tight z).mpr (t z)
    · exact tight_spare L fun z e => k ⟨z,e⟩

end PWS.LKStar.Units.Structural.G13.Dress
