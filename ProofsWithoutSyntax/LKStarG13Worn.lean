import ProofsWithoutSyntax.LKStarG13Dress

/-!
# G13 I: an Annals proof with units and its linking

`Worn L X`: the tokens of L at old roots are the vertices of X, with the same edges, colours and
places. `dressed` and `undressed` give one from the other.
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
open PWS.LKStar.Image (Test hit)

variable {z w i j c : Addr} {d d' : ℕ} {E E' : Set ℕ} {Γ Δ Ω : ASeq} {A : Formula} {p q : Path}
  {a : Atom ℕ} {L : Linking (dressSeq E Γ)} {L' : Linking (dressSeq E' Γ)} {X X' : Annals Γ}

/-- The token lies at an old root. -/
def Kept (L : Linking (dressSeq E Γ)) (u : Token L.ι) : Prop := ∃ z, (L.loc u).1 = home z

/-- No token lies over a dressed ⊥. -/
def Bare (L : Linking (dressSeq E Γ)) : Prop :=
  ∀ u z, (L.loc u).1 = home z → ¬ Leaf (dressSeq E Γ) (L.loc u) (.neg 0)

/-- L is X with a second end at a spare root for every singleton. -/
structure Wear (L : Linking (dressSeq E Γ)) (X : Annals Γ) where
  e : {u : Token L.ι // Kept L u} ≃ X.W
  adj : ∀ u v, L.C.Adj u.1 v.1 ↔ X.C.Adj (e u) (e v)
  col : ∀ u v, u.1.1 = v.1.1 ↔ X.colouring.r (e u) (e v)
  loc : ∀ u, L.loc u.1 = spot (X.h (e u))

def Worn (L : Linking (dressSeq E Γ)) (X : Annals Γ) : Prop := Nonempty (Wear L X)

/-! ## Tokens -/

lemma kept_adj {u v : Token L.ι} (h : L.C.Adj u v) : Kept L u ∧ Kept L v := by
  obtain ⟨z,a,b⟩ := adj_homes (L.hom h)
  exact ⟨⟨z,a⟩,z,b⟩

lemma kept_false (L : Linking (dressSeq E Γ)) (i : L.ι) : Kept L (i,false) := by
  by_contra n
  have := (leaf_away (L.leaf (i,false)) n).2
  simp [litLabel] at this

/-- Without ⊥ the second end of a link is at an old root iff the variable is an old one. -/
lemma kept_true (b : Bare L) (i : L.ι) : Kept L (i,true) ↔ L.name i ≠ 0 := by
  constructor
  · rintro ⟨z,k⟩ e
    refine b (i,true) z k ?_
    have := L.leaf (i,true)
    simpa [litLabel,e] using this
  · intro n
    by_contra k
    have := (leaf_away (L.leaf (i,true)) k).2
    simp [litLabel] at this
    exact n this

lemma Wear.bare (w : Wear L X) : Bare L := by
  intro u z k l
  obtain ⟨s,e,t,_⟩ := leaf_home l k
  have g : s = X.h (w.e ⟨u,z,k⟩) := spot_inj (e.trans (w.loc ⟨u,z,k⟩))
  rw [g] at t
  have z' : (X.h (w.e ⟨u,z,k⟩)).label = .zero := tint_inj t
  have m : w.e ⟨u,z,k⟩ ∈ PWS.colourClass X.colouring (w.e ⟨u,z,k⟩) := X.colouring.refl _
  rcases X.axiomatic (w.e ⟨u,z,k⟩) with ⟨v,m',l'⟩|⟨v,v',_,m',n,r⟩
  · rw [m',Set.mem_singleton_iff] at m
    rw [m,l'] at z'
    cases z'
  · rw [m',Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases r with ⟨r,r'⟩|⟨r,r'⟩ <;> rcases m with m|m <;> rw [m] at z' <;>
      first | (rw [r] at z'; cases z') | (rw [r'] at z'; cases z')

lemma Worn.bare (h : Worn L X) : Bare L := let ⟨w⟩ := h; w.bare

lemma Worn.live (h : Worn L X) : Nonempty L.ι := by
  obtain ⟨w⟩ := h
  exact ⟨(w.e.symm X.isCograph.1.some).1.1⟩

/-! ## Undressing -/

/-- The vertices of an undressed linking. -/
abbrev Body (L : Linking (dressSeq E Γ)) := {u : Token L.ι // Kept L u}

def place (L : Linking (dressSeq E Γ)) (u : Body L) : Site Γ :=
  (leaf_home (L.leaf u.1) u.2.choose_spec).choose

lemma place_spot (u : Body L) : spot (place L u) = L.loc u.1 :=
  (leaf_home (L.leaf u.1) u.2.choose_spec).choose_spec.1

lemma place_label (u : Body L) : tint (place L u).label = litLabel L.name u.1 :=
  (leaf_home (L.leaf u.1) u.2.choose_spec).choose_spec.2.1

lemma place_adj (u v : Body L) :
    (raw (dressSeq E Γ)).Adj (L.loc u.1) (L.loc v.1) ↔ (target Γ).Adj (place L u) (place L v) := by
  rw [← place_spot u,← place_spot v]
  exact adj_spot _ _

/-- Vertices of the same link. -/
def tone (L : Linking (dressSeq E Γ)) : Setoid (Body L) where
  r u v := u.1.1 = v.1.1
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

lemma tone_card (u : Body L) : (PWS.colourClass (tone L) u).ncard ≤ 2 := by
  have : Set.InjOn (fun v : Body L => v.1.2) (PWS.colourClass (tone L) u) := by
    intro v m w n e
    exact Subtype.ext (Prod.ext ((show u.1.1 = v.1.1 from m).symm.trans n) e)
  calc (PWS.colourClass (tone L) u).ncard
      = ((fun v : Body L => v.1.2) '' PWS.colourClass (tone L) u).ncard :=
        (Set.InjOn.ncard_image this).symm
    _ ≤ (Set.univ : Set Bool).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = 2 := by simp

lemma tone_nice (L : Linking (dressSeq E Γ)) :
    PWS.IsNice (along L.C (Subtype.val : Body L → Token L.ι)) (tone L) := by
  refine ⟨tone_card,fun U hU hM => L.nice.2 (Subtype.val '' U) ?_ ?_⟩
  · rintro _ ⟨u,m,rfl⟩
    obtain ⟨two,sub⟩ := hU u m
    -- both ends of the link are kept
    have full : ∀ s, ∃ v ∈ U, v.1 = (u.1.1,s) := by
      have inj : Set.InjOn (fun v : Body L => v.1.2) (PWS.colourClass (tone L) u) := by
        intro v m w n e
        exact Subtype.ext (Prod.ext ((show u.1.1 = v.1.1 from m).symm.trans n) e)
      have all : (fun v : Body L => v.1.2) '' PWS.colourClass (tone L) u = Set.univ := by
        refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
        rw [Set.InjOn.ncard_image inj,two]
        simp
      intro s
      obtain ⟨v,n,e⟩ := (all ▸ Set.mem_univ s : s ∈ (fun v : Body L => v.1.2) '' _)
      exact ⟨v,sub n,Prod.ext (show u.1.1 = v.1.1 from n).symm e⟩
    constructor
    · rw [wire_class]
      exact Set.ncard_pair (by simp)
    · intro v n
      obtain ⟨x,mx,e⟩ := full v.2
      exact ⟨x,mx,e.trans (Prod.ext (show u.1.1 = v.1 from n) rfl)⟩
  · obtain ⟨⟨u,m⟩,all⟩ := hM
    refine ⟨⟨_,u,m,rfl⟩,?_⟩
    rintro _ ⟨v,n,rfl⟩
    obtain ⟨x,⟨a,b⟩,q⟩ := all v n
    refine ⟨x.1,⟨⟨x,a,rfl⟩,b⟩,?_⟩
    rintro _ ⟨⟨y,k,rfl⟩,e⟩
    exact congrArg Subtype.val (q y ⟨k,e⟩)

lemma tone_axiom (b : Bare L) (u : Body L) :
    PWS.IsAxiomatic Site.label (place L) (PWS.colourClass (tone L) u) := by
  let i := u.1.1
  let f : Body L := ⟨(i,false),kept_false L i⟩
  have lf : tint (place L f).label = .pos (L.name i) := place_label f
  by_cases k : Kept L (i,true)
  · let t : Body L := ⟨(i,true),k⟩
    have lt : tint (place L t).label = .neg (L.name i) := place_label t
    have n := (kept_true b i).mp k
    obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero n
    refine .inr ⟨f,t,fun h => by simpa using congrArg (fun v : Body L => v.1.2) h,?_,m,.inl ⟨?_,?_⟩⟩
    · ext v
      rw [Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · intro (h : i = v.1.1)
        rcases hs : v.1.2 with _|_
        · exact .inl (Subtype.ext (Prod.ext h.symm hs))
        · exact .inr (Subtype.ext (Prod.ext h.symm hs))
      · rintro (rfl|rfl) <;> exact (rfl : i = i)
    · exact tint_inj (lf.trans (by rw [e]; rfl))
    · exact tint_inj (lt.trans (by rw [e]; rfl))
  · have n : L.name i = 0 := by
      by_contra n
      exact k ((kept_true b i).mpr n)
    refine .inl ⟨f,?_,tint_inj (lf.trans (by rw [n]; rfl))⟩
    ext v
    rw [Set.mem_singleton_iff]
    constructor
    · intro (h : i = v.1.1)
      rcases hs : v.1.2 with _|_
      · exact Subtype.ext (Prod.ext h.symm hs)
      · refine (k ?_).elim
        have := v.2
        rwa [show v.1 = (i,true) from Prod.ext h.symm hs] at this
    · rintro rfl; exact (rfl : i = i)

/-- **Every linking that lifts and has no token over a dressed ⊥ is an Annals proof.** -/
theorem undressed (b : Bare L) (n : Nonempty L.ι) (l : L.Lifts Set.univ) : ∃ X : Annals Γ, Worn L X := by
  let X : Annals Γ :=
    { W := Body L
      C := along L.C Subtype.val
      colouring := tone L
      h := place L
      isCograph := isCograph_iff.mpr ⟨⟨⟨(n.some,false),kept_false L _⟩⟩,along_p4 L.p4 _⟩
      isColouring := fun u v h => L.col h
      isNice := tone_nice L
      isSkewFibration := by
        refine ⟨fun u v h => (place_adj u v).mp (L.hom h),fun u s h => ?_⟩
        have h' : (raw (dressSeq E Γ)).Adj (L.loc u.1) (spot s) := by
          rw [← place_spot u]; exact (adj_spot _ _).mpr h
        obtain ⟨v,_,e,m⟩ := l (Set.mem_univ _) h'
        refine ⟨⟨v,(kept_adj e).2⟩,e,fun k => m ?_⟩
        rw [← place_spot ⟨v,(kept_adj e).2⟩]
        exact (adj_spot _ _).mpr k
      axiomatic := tone_axiom b }
  exact ⟨X,⟨⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun u => (place_spot u).symm⟩⟩⟩

end PWS.LKStar.Units.Structural.G13.Dress
