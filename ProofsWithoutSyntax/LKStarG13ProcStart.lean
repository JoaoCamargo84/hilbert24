import ProofsWithoutSyntax.LKStarG13ProcAlike
import ProofsWithoutSyntax.LKStarG13WornBack
import ProofsWithoutSyntax.LKStarUnitETwinTest

/-!
# G13 I3: Hughes's procedure on Annals proofs with ⊤ and ⊥

`Eliminate early r thin f X Y Z`: some run from ⟨X ⩓ Y⟩ ends with Z. The two rules for ⊤ and ⊥, with
or without the merging of twins, and collection at any time or first, give eight relations. For all of
them:

* no run is infinite (`terminates`), and every maximal run ends with an Annals proof (`sound`);
* every cut has a result (`total`), which does not depend on the encoding (`eliminate_iff`) and
  respects isomorphism (`eliminate_congr`);
* the image with Mix is kept (`keeps_full`), and with the merging of twins also that of LK*W
  (`keeps_weak`);
* with collection first the rule for ⊤ and ⊥ does not matter (`rules_agree`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Proc

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals target JoinOK UnitOK)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound (Frame Target)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
open PWS.LKStar.Units.Structural.G13.Dress
open PWS.LKStar.Hughes (State Clear Leaf leaf_unique Linking Plant start exists_clear plant_first plant_second
  start_ok start_rest start_alike shift shift_off)
open PWS.LKStar.Hughes.Linking (Lifts Lax lax_iff conjoin conjoin_lax)
open PWS.LKStar.G13.Proc hiding Ends

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {early thin : Bool} {r : Rule}
  {X X' : Annals Γ} {Y Y' : Annals Δ} {Z Z' : Annals Ω}

/-! ## The frame -/

/-- The frame of the dressed sequents. The missing ends of X lie at the spare root 0 and those of Y
at the spare root 1. -/
theorem frame (f : Frame Γ Δ Ω i j A) :
    LKStar.Compound.Frame (dressSeq {0} Γ) (dressSeq {1} Δ) (dressSeq {0,1} Ω) (home i) (home j)
      (dress A) where
  first := by rw [dress_home,f.first]; rfl
  second := by rw [dress_home,f.second,← dress_dual]; rfl
  left := by
    intro z n l
    rcases dress_live l with ⟨z,rfl,k⟩|⟨d,m,rfl⟩
    · rw [dress_home,dress_home,f.left (fun e => n (e ▸ rfl)) k]
    · obtain rfl : d = 0 := m
      rw [dress_spare (Set.mem_insert _ _),dress_spare (Set.mem_singleton _)]
  right := by
    intro z n l
    rcases dress_live l with ⟨z,rfl,k⟩|⟨d,m,rfl⟩
    · rw [dress_home,dress_home,f.right (fun e => n (e ▸ rfl)) k]
    · obtain rfl : d = 1 := m
      rw [dress_spare (Set.mem_insert_of_mem _ rfl),dress_spare (Set.mem_singleton _)]
  apart := by
    intro z n l n' l'
    rcases dress_live l with ⟨z,rfl,k⟩|⟨d,m,rfl⟩ <;> rcases dress_live l' with ⟨w,e,k'⟩|⟨d',m',e⟩
    · obtain rfl := home_inj.mp e
      exact f.apart (fun e => n (e ▸ rfl)) k (fun e => n' (e ▸ rfl)) k'
    · exact home_spare e
    · exact home_spare e.symm
    · obtain rfl : d = 0 := m
      obtain rfl : d' = 1 := m'
      exact absurd (spare_inj.mp e) (by decide)
  cover := by
    intro z l
    rcases dress_live l with ⟨z,rfl,k⟩|⟨d,m,rfl⟩
    · have live {E : Set ℕ} {Θ : ASeq} (k : Θ z ≠ none) : dressSeq E Θ (home z) ≠ none := by
        rw [dress_home]; simpa using k
      rcases f.cover k with ⟨n,k⟩|⟨n,k⟩
      · exact .inl ⟨fun e => n (home_inj.mp e),live k⟩
      · exact .inr ⟨fun e => n (home_inj.mp e),live k⟩
    · rcases m with rfl|m
      · exact .inl ⟨fun e => home_spare e.symm,by rw [dress_spare (Set.mem_singleton _)]; simp⟩
      · obtain rfl : d = 1 := m
        exact .inr ⟨fun e => home_spare e.symm,by rw [dress_spare (Set.mem_singleton _)]; simp⟩

/-- The spare roots. -/
def spares : Set Addr := {spare 0,spare 1}

lemma mem_spares {d : ℕ} (h : d ∈ ({0,1} : Set ℕ)) : spare d ∈ spares := by
  rcases h with rfl|h
  · exact .inl rfl
  · obtain rfl : d = 1 := h
    exact .inr rfl

lemma home_off (z : Addr) : home z ∉ spares := by
  rintro (e|e)
  · exact home_spare e
  · exact home_spare e

/-- A linking without tokens over ⊥ has the second ends of its ⊤-axioms at the spare roots. -/
lemma Bare.opened {E : Set ℕ} {L : Linking (dressSeq E Γ)} (b : Bare L) (e : E ⊆ {0,1}) :
    Open spares L := by
  intro k n
  have h : ¬ Kept L (k,true) := fun h => (kept_true b k).mp h n
  obtain ⟨⟨d,m,q⟩,_⟩ := leaf_away (L.leaf (k,true)) h
  rw [q]
  exact mem_spares (e m)

lemma Open.bare {E : Set ℕ} {L : Linking (dressSeq E Γ)} (h : Open spares L) : Bare L := by
  intro u z e l
  exact h.free (u:=u) (by rw [e]; exact home_off z) l

lemma Worn.lax {E : Set ℕ} {L : Linking (dressSeq E Γ)} (h : Worn L X) : L.Lax :=
  let ⟨k⟩ := h.live
  lax_iff.mpr ⟨Set.univ,⟨k,Set.mem_univ k⟩,h.lifts⟩

/-! ## The relations -/

/-- Z is a result of the cut of X and Y. -/
def Eliminate (early : Bool) (r : Rule) (thin : Bool) (f : Frame Γ Δ Ω i j A) (X : Annals Γ)
    (Y : Annals Δ) (Z : Annals Ω) : Prop :=
  ∃ (L : Linking (dressSeq {0} Γ)) (M : Linking (dressSeq {1} Δ))
    (N : Linking (dressSeq {0,1} Ω)) (c : Addr) (h : Clear (dressSeq {0,1} Ω) c),
    Worn L X ∧ Worn M Y ∧ Worn N Z ∧ LKStar.G13.Proc.Ends early r thin (start (frame f) h L M) N

variable {f : Frame Γ Δ Ω i j A} {L : Linking (dressSeq {0} Γ)} {M : Linking (dressSeq {1} Δ)}

/-- The start satisfies everything that a run keeps. -/
theorem start_good (h : Clear (dressSeq {0,1} Ω) c) (l : Worn L X) (m : Worn M Y) :
    Good spares (start (frame f) h L M) where
  ok := start_ok h
  spares := by
    rw [start_rest]
    rintro z (rfl|e)
    · exact dress_spare (Set.mem_insert _ _)
    · obtain rfl : z = spare 1 := e
      exact dress_spare (Set.mem_insert_of_mem _ rfl)
  opened := Open.conjoin (Bare.opened l.bare (by simp)) (Bare.opened m.bare (by simp))
    (plant_first (frame f) h) (plant_second (frame f) h) (home_off i) (home_off j)
  lax := conjoin_lax (plant_first (frame f) h) (plant_second (frame f) h) (Worn.lax l) (Worn.lax m)

/-- A state without cuts, garbage and tokens over ⊥ is an Annals proof. -/
theorem stop_worn {t : State} (g : Good spares t) (e : t.rest = dressSeq {0,1} Ω)
    (h : Stop thin t) : ∃ (N : Linking (dressSeq {0,1} Ω)) (Z : Annals Ω), Worn N Z ∧ t.X.Iso N := by
  obtain ⟨Θ,K,V⟩ := t
  obtain rfl : Θ = dressSeq {0,1} Ω := (State.rest_empty h.1).symm.trans e
  obtain ⟨k,_⟩ := g.lax
  obtain ⟨Z,w⟩ := undressed (Open.bare g.opened) ⟨k⟩ h.2.1
  exact ⟨V,Z,w,.refl _⟩

/-- **Every maximal run ends with an Annals proof** over the remaining formulas. -/
theorem sound (h : Clear (dressSeq {0,1} Ω) c) (l : Worn L X) (m : Worn M Y) {t : State}
    (g : Goes early r thin (start (frame f) h L M) t) (stop : Stop thin t) :
    ∃ Z : Annals Ω, Eliminate early r thin f X Y Z ∧ ∃ N : Linking (dressSeq {0,1} Ω),
      Worn N Z ∧ t.X.Iso N := by
  obtain ⟨a,b⟩ := run_good (goes_run g) (start_good (f:=f) h l m)
  obtain ⟨N,Z,w,i⟩ := stop_worn a (b.trans (start_rest h)) stop
  exact ⟨Z,⟨L,M,N,c,h,l,m,w,t,g,stop,i⟩,N,w,i⟩

/-- **Every cut has a result.** -/
theorem total (early : Bool) (r : Rule) (thin : Bool) (f : Frame Γ Δ Ω i j A) (fin : FiniteRoots Ω)
    (X : Annals Γ) (Y : Annals Δ) : ∃ Z, Eliminate early r thin f X Y Z := by
  obtain ⟨L,l,_⟩ := dressed (E:={0}) (d:=0) X rfl
  obtain ⟨M,m,_⟩ := dressed (E:={1}) (d:=1) Y rfl
  obtain ⟨c,h⟩ := exists_clear (dress_finite (E:={0,1}) (Set.toFinite _) fin)
  obtain ⟨t,g,stop⟩ := goes_extends early r thin (start_ok (f:=frame f) (X:=L) (Y:=M) h)
  obtain ⟨Z,k,_⟩ := sound h l m g stop
  exact ⟨Z,k⟩

/-- The encoding does not matter. -/
theorem eliminate_iff (h : Clear (dressSeq {0,1} Ω) c) (l : Worn L X) (m : Worn M Y) :
    Eliminate early r thin f X Y Z ↔
      ∃ N : Linking (dressSeq {0,1} Ω), Worn N Z ∧ LKStar.G13.Proc.Ends early r thin (start (frame f) h L M) N := by
  constructor
  · rintro ⟨L',M',N,c',h',l',m',n,e⟩
    refine ⟨N,n,e.alike (start_alike h' h ?_ ?_) (start_ok h') (start_ok h) fun z k => ?_⟩
    · exact l'.back l (single_of _) (single_of _) (Image.iso_refl _)
    · exact m'.back m (single_of _) (single_of _) (Image.iso_refl _)
    · rw [start_rest] at k; exact shift_off (h' z k)
  · rintro ⟨N,n,e⟩
    exact ⟨L,M,N,c,h,l,m,n,e⟩

/-- **The relations respect isomorphism.** -/
theorem eliminate_congr (x : X.toData.Iso X'.toData) (y : Y.toData.Iso Y'.toData)
    (z : Z.toData.Iso Z'.toData) :
    Eliminate early r thin f X Y Z ↔ Eliminate early r thin f X' Y' Z' := by
  constructor
  · rintro ⟨L,M,N,c,h,l,m,n,e⟩
    exact ⟨L,M,N,c,h,l.map x,m.map y,n.map z,e⟩
  · rintro ⟨L,M,N,c,h,l,m,n,e⟩
    exact ⟨L,M,N,c,h,l.map (Image.iso_symm x),m.map (Image.iso_symm y),n.map (Image.iso_symm z),e⟩

/-- **With garbage collected first, the rule for ⊤ and ⊥ does not matter.** -/
theorem rules_agree : Eliminate true .copy thin f X Y Z ↔ Eliminate true .drop thin f X Y Z := by
  constructor
  · rintro ⟨L,M,N,c,h,l,m,n,e⟩
    exact ⟨L,M,N,c,h,l,m,n,(ends_agree (start_good (f:=f) h l m)).mp e⟩
  · rintro ⟨L,M,N,c,h,l,m,n,e⟩
    exact ⟨L,M,N,c,h,l,m,n,(ends_agree (start_good (f:=f) h l m)).mpr e⟩

/-- Collecting first is one way to run. -/
theorem early_any (h : Eliminate true r thin f X Y Z) : Eliminate false r thin f X Y Z := by
  obtain ⟨L,M,N,c,h,l,m,n,t,g,s,i⟩ := h
  exact ⟨L,M,N,c,h,l,m,n,t,goes_run g,s,i⟩

/-! ## The image -/

/-- **The image of full LK with Mix is kept.** -/
theorem keeps_full (x : JoinOK X) (y : JoinOK Y) (h : Eliminate early r thin f X Y Z) : JoinOK Z := by
  obtain ⟨L,M,N,c,h,l,m,n,t,g,s,i⟩ := h
  have a := run_good (goes_run g) (start_good (f:=f) h l m)
  obtain ⟨Θ,K,V⟩ := t
  obtain rfl : Θ = dressSeq {0,1} Ω :=
    (State.rest_empty s.1).symm.trans (a.2.trans (start_rest h))
  refine n.joinOK.mp (i.tight rfl ?_)
  refine run_tight (goes_run g) ?_
  exact Linking.Tight.conjoin (l.joinOK.mpr x) (m.joinOK.mpr y) (plant_first (frame f) h)
    (plant_second (frame f) h)

/-- Twins of the proof are twins of its linking. -/
lemma Worn.twin {E : Set ℕ} {N : Linking (dressSeq E Γ)} (w : Wear N X) {x y : X.W}
    (h : Image.Twin X x y) : (w.e.symm x).1.2 = false ∧ (w.e.symm y).1.2 = false ∧
      Twin N (w.e.symm x).1.1 (w.e.symm y).1.1 := by
  obtain ⟨one,same,adj⟩ := h
  have at_ (x : X.W) : N.loc (w.e.symm x).1 = spot (X.h x) := by
    rw [w.loc,w.e.apply_symm_apply]
  -- a vertex over ⊤ is the first end of a link of the variable 0
  have first {x : X.W} (one : (X.h x).label = .one) :
      (w.e.symm x).1.2 = false ∧ N.name (w.e.symm x).1.1 = 0 := by
    have a := N.leaf (w.e.symm x).1
    rw [at_] at a
    have b := leaf_unique a (leaf_spot (X.h x))
    rw [one] at b
    unfold litLabel at b
    cases k : (w.e.symm x).1.2 <;> simp_all [tint]
  obtain ⟨a,n⟩ := first one
  obtain ⟨b,_⟩ := first (same ▸ one)
  have ex : ((w.e.symm x).1.1,false) = (w.e.symm x).1 := Prod.ext rfl a.symm
  have ey : ((w.e.symm y).1.1,false) = (w.e.symm y).1 := Prod.ext rfl b.symm
  refine ⟨a,b,n,?_,fun u => ?_⟩
  · rw [ex,ey,at_,at_,same]
  · rw [ex,ey]
    by_cases k : Kept N u
    · have := adj (w.e ⟨u,k⟩)
      rw [← w.e.apply_symm_apply x,← w.e.apply_symm_apply y,← w.adj,← w.adj] at this
      simpa only [Equiv.symm_apply_apply] using this
    · exact iff_of_false (fun e => k (kept_adj e).2) fun e => k (kept_adj e).2

/-- **If twins are merged, none is left.** -/
theorem no_twins (h : Eliminate early r true f X Y Z) : Image.Plain Z := by
  obtain ⟨L,M,N,c,h,l,m,⟨w⟩,t,g,s,i⟩ := h
  have a := run_good (goes_run g) (start_good (f:=f) h l m)
  obtain ⟨Θ,K,V⟩ := t
  obtain rfl : Θ = dressSeq {0,1} Ω :=
    (State.rest_empty s.1).symm.trans (a.2.trans (start_rest h))
  have plain := (tidy_alike (Hughes.Alike.of_iso (K:=K) i) s.2).2 rfl
  intro x y k
  obtain ⟨p,q,e⟩ := Worn.twin w k
  exact w.e.symm.injective (Subtype.ext (Prod.ext (plain _ _ e) (p.trans q.symm)))

/-- **With merging the image of LK*W is kept as well.** -/
theorem keeps_weak (x : JoinOK X) (y : JoinOK Y) (h : Eliminate early r true f X Y Z) :
    JoinOK Z ∧ UnitOK Z :=
  have j := keeps_full x y h
  ⟨j,(PWS.LKStar.Units.Image.unitOK_plain j).mpr (no_twins h)⟩

end PWS.LKStar.Units.Structural.G13.Proc
