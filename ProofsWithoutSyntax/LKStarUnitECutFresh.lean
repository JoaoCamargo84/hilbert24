import ProofsWithoutSyntax.LKStarUnitECutCommute
import ProofsWithoutSyntax.LKStarCutFresh

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
export PWS.LKStar.Atomic (tag tag_eq)
open PWS.LKStar.Image (localJoins)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Fresh addresses for arbitrary inputs

When the contexts are already disjoint and incomparable, use output_frame
directly. Otherwise give every original root a distinct singleton address.
The site embedding retains its actual formula and leaf, including when
multiple roots have the same formula. -/

variable {Γ : ASeq} {i j : Bool} {x y z : Addr}

def tagged (i : Bool) (Γ : ASeq) : ASeq := fun z =>
  if e : ∃ a, tag i a = z then Γ e.choose else none

@[simp] lemma tagged_at (i : Bool) (Γ : ASeq) (x : Addr) : tagged i Γ (tag i x) = Γ x := by
  have e : ∃ a, tag i a = tag i x := ⟨x,rfl⟩
  rw [tagged,dite_eq_left e,(tag_eq.mp e.choose_spec).2]

lemma tagged_live (m : tagged i Γ z ≠ none) : ∃ x, tag i x = z ∧ Γ x ≠ none := by
  by_cases e : ∃ a, tag i a = z
  · obtain ⟨x,rfl⟩ := e
    exact ⟨x,rfl,by rwa [tagged_at] at m⟩
  simp [tagged,e] at m

lemma tagged_finite (i : Bool) (hf : FiniteRoots Γ) : FiniteRoots (tagged i Γ) := by
  apply (hf.image (tag i)).subset
  intro z m
  obtain ⟨x,a,b⟩ := tagged_live m
  exact ⟨x,b,a⟩

lemma tagged_incomp (i : Bool) (Γ : ASeq) : Perm.Incomp (tagged i Γ) := by
  intro y z m n e
  obtain ⟨_,rfl,_⟩ := tagged_live m
  obtain ⟨_,rfl,_⟩ := tagged_live n
  exact e.eq_of_length rfl

def mapSite (i : Bool) (u : Site Γ) : Site (tagged i Γ) :=
  ⟨tag i u.z,u.A,(tagged_at _ _ _).trans u.live,u.v⟩

lemma mapSite_injective (i : Bool) (Γ : ASeq) : Function.Injective (mapSite (Γ:=Γ) i) := by
  intro u v e
  have p := congrArg Site.path e
  exact Site.unique (tag_eq.mp (congrArg Site.z e)).2 p

lemma mapSite_adj (i : Bool) (u v : Site Γ) :
    (target (tagged i Γ)).Adj (mapSite i u) (mapSite i v) ↔ (target Γ).Adj u v := by
  obtain ⟨x,A,a,p⟩ := u
  obtain ⟨y,B,b,q⟩ := v
  by_cases e : x = y
  · subst y
    cases Option.some.inj (a.symm.trans b)
    exact target_here.trans target_here.symm
  · have n : tag i x ≠ tag i y := fun h => e (tag_eq.mp h).2
    have same {Δ : ASeq} {s t : Site Δ} (m : (target Δ).Adj s t) : s.z = t.z := by
      cases m; rfl
    exact iff_of_false (fun h => n (same h)) (fun h => e (same h))

lemma mapSite_lift {u : Site Γ} {v : Site (tagged i Γ)}
    (m : (target (tagged i Γ)).Adj (mapSite i u) v) :
    ∃ w : Site Γ, v = mapSite i w := by
  obtain ⟨x,A,a,p⟩ := u
  unfold mapSite at m
  cases m with
  | @here _ _ _ _ t _ => exact ⟨⟨x,A,a,t⟩,rfl⟩

def mapProof (i : Bool) (X : Annals Γ) : Annals (tagged i Γ) where
  W := X.W
  C := X.C
  colouring := X.colouring
  h := mapSite i ∘ X.h
  isCograph := X.isCograph
  isColouring := X.isColouring
  isNice := X.isNice
  axiomatic := X.axiomatic
  isSkewFibration := by
    refine ⟨fun _ _ e => (mapSite_adj _ _ _).mpr (X.isSkewFibration.1 e),?_⟩
    intro v w a
    obtain ⟨u,rfl⟩ := mapSite_lift a
    obtain ⟨q,b,c⟩ := X.isSkewFibration.2 v u ((mapSite_adj _ _ _).mp a)
    exact ⟨q,b,fun d => c ((mapSite_adj _ _ _).mp d)⟩

def freshen (i : Bool) (P : Port) : Port where
  Γ := tagged i P.Γ
  x := tag i P.x
  a := P.a
  s := P.s
  lit := (tagged_at _ _ _).trans P.lit
  X := mapProof i P.X
  ι := P.ι
  d := ⟨P.d.name,P.d.e,P.d.live,P.d.label,P.d.colour⟩

lemma fresh_rows (i : Bool) (P : Port) (x : Addr) :
    (freshen i P).rows (tag i x) = P.rows x := by
  funext u p
  change (∃ w, P.d.e w = u ∧ tag i (P.X.h w).z = tag i x ∧ (P.X.h w).path = p) = _
  simp only [tag_eq,true_and]
  rfl

lemma freshen_graph (i : Bool) (P : Port) : (freshen i P).g = P.g := rfl

lemma freshen_used (i : Bool) (P : Port) (v : P.ι) :
    (freshen i P).used v ↔ P.used v := by
  change (freshen i P).atRoot (v,P.s) ↔ P.atRoot (v,P.s)
  rw [Port.atRoot_iff,Port.atRoot_iff]
  change (∃ s, (freshen i P).rows (tag i P.x) (v,P.s) s) ↔ _
  rw [fresh_rows]
  exact Iff.rfl

theorem freshen_mult (i : Bool) (P : Port) : (freshen i P).mult = P.mult :=
  Nat.card_congr ((Equiv.refl P.ι).subtypeEquiv (freshen_used i P))

theorem freshen_same (i : Bool) (p : Same L L') : Same (freshen i L) (freshen i L') := by
  rcases L with ⟨Γ,x,a,s,m,X,ι,d⟩
  rcases L' with ⟨Δ,y,b,t,n,Y,κ,g⟩
  change x = y ∧ ∃ e : Γ = Δ, (e ▸ X : Annals Δ).toData.Iso Y.toData at p
  obtain ⟨rfl,rfl,φ,h,c,r⟩ := p
  exact ⟨rfl,rfl,φ,h,c,fun u => congrArg (mapSite i) (r u)⟩

lemma frame_dual (d : Formula.dual (.lit L.a L.s) = .lit R.a R.s)
    (m : Perm.Disj (residual L) (residual R)) : Frame L R (output L R) := by
  rw [Formula.dual] at d
  exact output_frame (Formula.lit.inj d).1 (Formula.lit.inj d).2.symm m

theorem fresh_frame (d : Formula.dual (.lit L.a L.s) = .lit R.a R.s) :
    Frame (freshen false L) (freshen true R) (output (freshen false L) (freshen true R)) := by
  apply frame_dual (L:=freshen false L) (R:=freshen true R) d
  intro z
  by_contra! n
  have live (i : Bool) (P : Port) (m : residual (freshen i P) z ≠ none) :
      tagged i P.Γ z ≠ none := by
    intro e
    exact m (by unfold residual; split; · rfl
                exact e)
  obtain ⟨a,p,_⟩ := tagged_live (live _ _ n.1)
  obtain ⟨b,q,_⟩ := tagged_live (live _ _ n.2)
  exact Bool.false_ne_true (tag_eq.mp (p.trans q.symm)).1

theorem fresh_incomp (L R : Port) :
    Perm.Incomp (output (freshen false L) (freshen true R)) := by
  have len (x : Addr) (m : output (freshen false L) (freshen true R) x ≠ none) :
      x.length = 1 := by
    by_contra n
    have eq (i : Bool) (P : Port) : residual (freshen i P) x = none := by
      unfold residual
      split
      · rfl
      by_contra e
      obtain ⟨z,rfl,_⟩ := tagged_live (i:=i) (Γ:=P.Γ) e
      exact n rfl
    exact m (by rw [output,Perm.mixOp,eq,eq]; rfl)
  exact fun _ _ a b e => e.eq_of_length ((len _ a).trans (len _ b).symm)

theorem fresh_finite (d : Formula.dual (.lit L.a L.s) = .lit R.a R.s)
    (l : FiniteRoots L.Γ) (r : FiniteRoots R.Γ) :
    FiniteRoots (output (freshen false L) (freshen true R)) :=
  (fresh_frame d).finite (tagged_finite _ l) (tagged_finite _ r)

/-- Every addressed test depends only on the old records. -/
lemma tagged_forall (i : Bool) (L : Port) (T : Formula → (L.T → Path → Prop) → Prop) :
    (∀ z A, tagged i L.Γ z = some A → T A ((freshen i L).rows z)) ↔
      ∀ z A, L.Γ z = some A → T A (L.rows z) := by
  constructor
  · intro h z A m
    have t := h (tag i z) A ((tagged_at i L.Γ z).trans m)
    rwa [fresh_rows] at t
  · intro h y A m
    obtain ⟨z,rfl,_⟩ := tagged_live (i:=i) (Γ:=L.Γ) (z:=y) (by rw [m]; simp)
    rw [fresh_rows]
    exact h z A ((tagged_at i _ _).symm.trans m)

theorem freshen_joinOK (i : Bool) (L : Port) :
    JoinOK (freshen i L).X ↔ JoinOK L.X :=
  (freshen i L).d.joinOK_iff.trans ((tagged_forall i L
    (fun A P => PWS.LKStar.Image.Test L.g (shape A) P)).trans L.d.joinOK_iff.symm)

theorem freshen_unitOK (i : Bool) (L : Port) :
    UnitOK (freshen i L).X ↔ UnitOK L.X :=
  (freshen i L).d.unitOK_iff.trans ((tagged_forall i L
    (fun A P => UnitsOK L.g A P)).trans L.d.unitOK_iff.symm)

theorem freshen_covers (i : Bool) (L : Port) :
    Covers (freshen i L).X ↔ Covers L.X := by
  constructor
  · intro h z m
    obtain ⟨v,p⟩ := h (tag i z) (by change tagged i L.Γ _ ≠ none; rwa [tagged_at])
    exact ⟨v,(tag_eq.mp p).2⟩
  · intro h y m
    obtain ⟨z,rfl,k⟩ := tagged_live (i:=i) (Γ:=L.Γ) m
    obtain ⟨v,p⟩ := h z k
    exact ⟨v,congrArg (tag i) p⟩

theorem freshen_pairs (i : Bool) (L : Port) : pairs (freshen i L).X = pairs L.X := rfl
theorem freshen_singles (i : Bool) (L : Port) : singles (freshen i L).X = singles L.X := rfl

theorem freshen_joins (i : Bool) (L : Port) : joins (freshen i L).X = joins L.X := by
  have inj : Function.Injective (tag i) := fun _ _ e => (tag_eq.mp e).2
  rw [part_sum,part_sum]
  calc
    _ = ∑ᶠ z ∈ Set.range (tag i), part (freshen i L) z := by
      rw [finsum_mem_def]
      apply finsum_congr
      intro z
      by_cases e : z ∈ Set.range (tag i)
      · rw [Set.indicator_of_mem e]
      rw [Set.indicator_of_notMem e]
      apply part_none
      intro _ m
      obtain ⟨x,h,_⟩ := tagged_live (i:=i) (Γ:=L.Γ) m
      exact e ⟨x,h⟩
    _ = _ := by
      rw [finsum_mem_range inj]
      apply finsum_congr
      intro z
      unfold part
      rw [fresh_rows]
      change ((tagged i L.Γ _).map _).getD _ = _
      rw [tagged_at]
      rfl

theorem Same.mult (l : Same L L') : L.mult = L'.mult :=
  Nat.card_congr l.rename.some.hitEquiv

theorem allowed_congr (l : Same L L') (r : Same R R') : Allowed L R ↔ Allowed L' R' :=
  imp_congr l.rename.some.hitEquiv.nonempty_congr r.rename.some.hitEquiv.nonempty_congr

end PWS.LKStar.Units.Structural.Atomic
