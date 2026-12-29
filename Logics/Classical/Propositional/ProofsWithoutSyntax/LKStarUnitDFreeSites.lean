import ProofsWithoutSyntax.LKStarUnitDEmbed
import ProofsWithoutSyntax.LKStarUnitSites

/-! Transport the entire addressed proposition, including the unhit sites. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.FromFree
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Image (Annals Site Signing Matches target)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)

variable {ι : Type} {Γ Δ : LKStar.Perm.ASeq} {A B : LKStar.Formula} {x y : Addr}

def seq (Γ : LKStar.Perm.ASeq) : ASeq := fun z => (Γ z).map formula

abbrev Located := Σ X : LGraph ℕ, X.V → Path

private def combine (b : Bool) (x y : Located) : Located :=
  let p : x.1.V ⊕ y.1.V → Path := fun v => match v with
    | .inl a => false :: x.2 a
    | .inr a => true :: y.2 a
  if b then ⟨x.1.join y.1, p⟩ else ⟨x.1.union y.1, p⟩

theorem formula_sites (a : LKStar.Formula) :
    (⟨(toFm (formula a)).toGraph, fmPath (formula a)⟩ : Located) =
      ⟨(LKStar.toFm a).toGraph, LKStar.fmPath a⟩ := by
  induction a with
  | lit n s => cases s <;> rfl
  | conj _ _ ih ik =>
    refine Eq.trans ?_ ((congrArg₂ (combine true) ih ik).trans ?_)
    all_goals
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext v
      cases v <;> rfl
  | disj _ _ ih ik =>
    refine Eq.trans ?_ ((congrArg₂ (combine false) ih ik).trans ?_)
    all_goals
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext v
      cases v <;> rfl


def transport {a b : Located} (h : a = b) : b.1.V ≃ a.1.V := by
  subst b
  exact Equiv.refl _

lemma trans_path {a b : Located} (h : a = b) (x : b.1.V) :
    a.2 (transport h x) = b.2 x := by subst b; rfl

lemma trans_adj {a b : Located} (h : a = b) (x y : b.1.V) :
    a.1.G.Adj (transport h x) (transport h y) ↔ b.1.G.Adj x y := by subst b; rfl

lemma trans_label {a b : Located} (h : a = b) (x : b.1.V) :
    a.1.label (transport h x) = b.1.label x := by subst b; rfl

def site (u : LKStar.Weak.Site Γ) : Site (seq Γ) :=
  ⟨u.z,formula u.A,by simp [seq,u.live],transport (formula_sites u.A) u.v⟩

lemma site_label (u : LKStar.Weak.Site Γ) : (site u).label = u.label :=
  trans_label (formula_sites u.A) u.v

lemma site_path (u : LKStar.Weak.Site Γ) : (site u).path = u.path :=
  trans_path (formula_sites u.A) u.v

def sites (Γ : LKStar.Perm.ASeq) : LKStar.Weak.Site Γ ≃ Site (seq Γ) :=
  Equiv.ofBijective site (by
    constructor
    · intro x y h
      exact LKStar.Weak.Site.unique (congrArg Site.z h)
        ((site_path x).symm.trans ((congrArg Site.path h).trans (site_path y)))
    rintro ⟨z,B,m,v⟩
    obtain ⟨A,l,rfl⟩ := Option.map_eq_some_iff.mp m
    obtain ⟨u,rfl⟩ := (transport (formula_sites A)).surjective v
    exact ⟨⟨z,A,l,u⟩,rfl⟩)

lemma sites_adj (u v : LKStar.Weak.Site Γ) :
    (target (seq Γ)).Adj (site u) (site v) ↔ (LKStar.Weak.target Γ).Adj u v := by
  constructor
  · intro e
    have hz : u.z = v.z := by
      change (site u).z = (site v).z
      generalize site u = a, site v = b at *
      cases e
      rfl
    obtain ⟨z,A,m,x⟩ := u
    obtain ⟨w,B,n,y⟩ := v
    change z = w at hz
    subst w
    obtain rfl := Option.some.inj (m.symm.trans n)
    exact LKStar.Weak.target_here.mpr ((trans_adj (formula_sites _) x y).mp
      (Units.Image.target_here.mp e))
  intro e
  cases e with
  | here _ h => exact Units.Image.target_here.mpr ((trans_adj (formula_sites _) _ _).mpr h)

def annals (X : LKStar.Image.Annals Γ) : Annals (seq Γ) where
  W := X.W
  C := X.C
  colouring := X.colouring
  h := site ∘ X.h
  isCograph := X.isCograph
  isColouring := X.isColouring
  isNice := X.isNice
  isSkewFibration := by
    refine ⟨fun _ _ e => (sites_adj _ _).mpr (X.isSkewFibration.1 e),?_⟩
    intro u y e
    obtain ⟨v,rfl⟩ := (sites Γ).surjective y
    obtain ⟨w,m,n⟩ := X.isSkewFibration.2 u v ((sites_adj _ _).mp e)
    exact ⟨w,m,fun k => n ((sites_adj _ _).mp k)⟩
  axiomatic := by
    intro u
    simpa only [IsAxiomatic,Function.comp_apply,site_label] using X.axiomatic u

theorem annals_iso_iff (X Y : LKStar.Image.Annals Γ) :
    (annals X).toData.Iso (annals Y).toData ↔ X.toData.Iso Y.toData := by
  constructor
  · rintro ⟨e,a,b,c⟩
    exact ⟨e,a,b,fun u => (sites Γ).injective (c u)⟩
  · rintro ⟨e,a,b,c⟩
    exact ⟨e,a,b,fun u => congrArg site (c u)⟩

lemma skew_formula (A : LKStar.Formula) (g : Graph ι) :
    Weak.Skew (formula A) g ↔ LKStar.Weak.Skew A g :=
  iff_of_eq (congrArg (fun a : Located => g.Lifts a.1 a.2) (formula_sites A))

theorem allowed (N : Weak.Drawing ι) (S : Set Addr) (K : Set ι) :
    Weak.Allowed (seq Γ) N S K ↔ LKStar.Weak.Allowed Γ N S K := by
  constructor
  · intro h z A g e
    obtain ⟨m,n⟩ := h (A:=formula A) (g:=g) (z:=z) ⟨by simp [seq,e.1],e.2⟩
    exact ⟨(skew_formula _ _).mp m,n⟩
  intro h z D g e
  obtain ⟨A,b,rfl⟩ := Option.map_eq_some_iff.mp e.1
  obtain ⟨m,n⟩ := h (A:=A) (g:=g) (z:=z) ⟨b,e.2⟩
  exact ⟨(skew_formula _ _).mpr m,n⟩

theorem hub (Γ : LKStar.Perm.ASeq) (N : Weak.Drawing ι) (S : Set Addr) :
    Weak.Hub (seq Γ) N S = LKStar.Weak.Hub Γ N S := by
  ext i
  simp only [Weak.Hub,LKStar.Weak.Hub,Set.mem_ofPred_eq,allowed]

/-- All signs are live in a transported unit-free trace. -/
theorem signed {p : LKStar.Weak.WPT} (h : LKStar.Weak.WProves p Γ)
    (l : LKStar.Weak.ClosedTrace p) :
    ∃ d : Signing (annals (LKStar.Weak.traceProof h l)) p.Wire,
      Matches d (LKStar.Weak.Ilax p) := by
  let d : Signing (annals (LKStar.Weak.traceProof h l)) p.Wire :=
    { name := fun w => some (p.atom w)
      e := Function.Embedding.refl _
      live := fun u => iff_of_true ⟨u,rfl⟩ (by simp [hasEnd])
      label := by
        intro x
        change Token p.Wire at x
        change (site (LKStar.Weak.tip h x)).label = _
        rw [site_label,LKStar.Weak.tip_label]
        rfl
      colour := fun _ _ => Iff.rfl }
  refine ⟨d,?_,?_⟩
  · intro u z s
    change LKStar.Weak.Record _ u z s ↔ ∃ x : Token p.Wire, x = u ∧
      (LKStar.Weak.tip h x).z = z ∧ (site (LKStar.Weak.tip h x)).path = s
    simp only [site_path,exists_eq_left]
    constructor
    · exact fun m => LKStar.Weak.Record.unique h.good (LKStar.Weak.tip_record h u) m
    rintro ⟨rfl,rfl⟩
    exact LKStar.Weak.tip_record h u
  intro u v
  change LKStar.Weak.Edge _ u v ↔ ∃ x y, (LKStar.Weak.source h.good).Adj x y ∧ x = u ∧ y = v
  simp only [LKStar.Weak.source_adj,exists_eq_right,exists_eq_right_right]

end PWS.LKStar.Units.Structural.FromFree
