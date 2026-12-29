import ProofsWithoutSyntax.LKStarCutCommute

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Fresh addresses for arbitrary inputs

When the contexts are already disjoint and incomparable, use output_frame
directly. Otherwise give every original root a distinct singleton address.
The site embedding retains its actual formula and leaf, including when
multiple roots have the same formula. -/

variable {Γ : ASeq} {i j : Bool} {x y z : Addr}

def tag (i : Bool) (x : Addr) : Addr := [Encodable.encode (i,x)]

lemma tag_eq : tag i x = tag j y ↔ i = j ∧ x = y := by
  simp only [tag,List.cons.injEq,and_true,Encodable.encode_injective.eq_iff,Prod.mk.injEq]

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

lemma tagged_finite (i : Bool) (hf : (rootsOf Γ).Finite) : (rootsOf (tagged i Γ)).Finite := by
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
    exact Weak.target_here.trans Weak.target_here.symm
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
  d := ⟨P.d.name,P.d.e,P.d.label,P.d.colour⟩

lemma freshen_used (i : Bool) (P : Port) (v : P.ι) :
    (freshen i P).used v ↔ P.used v :=
  tag_eq.trans (and_iff_right rfl)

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
    (l : (rootsOf L.Γ).Finite) (r : (rootsOf R.Γ).Finite) :
    (rootsOf (output (freshen false L) (freshen true R))).Finite :=
  (fresh_frame d).finite (tagged_finite _ l) (tagged_finite _ r)

lemma fresh_row (i : Bool) (L : Port) (x : Addr) :
    row (freshen i L).tip (tag i x) = row L.tip x := by
  funext u p
  change (tag i (L.tip u).z = tag i x ∧ (L.tip u).path = p) = _
  rw [tag_eq,and_iff_right rfl]
  rfl

theorem freshen_joinOK (i : Bool) (L : Port) :
    JoinOK (freshen i L).X ↔ JoinOK L.X := by
  constructor
  · intro h z A m
    have t := (freshen i L).d.test h ((tagged_at i L.Γ z).trans m)
    rw [fresh_row] at t
    exact t.map L.d.e (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  · intro h y A m
    change tagged i L.Γ y = some A at m
    obtain ⟨z,rfl,_⟩ := tagged_live (i:=i) (Γ:=L.Γ) (z:=y) (by rw [m]; simp)
    have t : Test (freshen i L).g A (row (freshen i L).tip (tag i z)) := by
      rw [fresh_row]
      exact L.d.test h ((tagged_at i _ _).symm.trans m)
    exact t.map (freshen i L).d.e (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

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
      rw [fresh_row]
      change ((tagged i L.Γ _).map _).getD _ = _
      rw [tagged_at]
      rfl

theorem Same.mult (l : Same L L') : L.mult = L'.mult :=
  Nat.card_congr l.rename.some.hitEquiv

theorem allowed_congr (l : Same L L') (r : Same R R') : Allowed L R ↔ Allowed L' R' :=
  imp_congr l.rename.some.hitEquiv.nonempty_congr r.rename.some.hitEquiv.nonempty_congr

end PWS.LKStar.Atomic
