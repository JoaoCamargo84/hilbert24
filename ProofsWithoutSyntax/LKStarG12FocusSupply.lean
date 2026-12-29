import ProofsWithoutSyntax.LKStarG12FocusStep

/-!
# Finding the resolved part of a planted branch

The lifting subset in the projection still uses the port, even
after a choice under all conjunctions in the projected formula.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c d i j : Addr} {b : Bool}
  {X : Linking Γ} {Y : Linking Δ} {Z : Linking Ω} {M K : Set X.ι} {U : Set Y.ι}

def Feeds (X : Linking Γ) (i : Addr) : Prop :=
  ∃ M, Resolved (· ≠ i) X M ∧ X.Reaches M i

lemma feeds_projection (h : Γ c = some (conj A B)) (l : X.Lax)
    (r : Rigid X c) (p : X.Reaches Set.univ c) (q : Bool) :
    Feeds (X.project h q) c := by
  obtain ⟨K,n,k,_⟩ := resolve_lax (project_lax l h q) (· ≠ c) Set.finite_empty
    (fun _ m => m.elim)
  refine ⟨K,k,?_⟩
  by_contra miss
  exact miss (rigid_meets r p h q (inside_lifts k.lift
    (fun u m w => miss ⟨u,m,w⟩)) n)

lemma Feeds.hit (p : Feeds X i) : X.Reaches Set.univ i := by
  obtain ⟨_,_,u,_,e⟩ := p
  exact ⟨u,trivial,e⟩

lemma planted_resolved (f : Plant Γ Ω i d b A B) (l : Resolved (· ≠ i) X M)
    (e : X.ι → Z.ι)
    (a : ∀ u v, X.C.Adj u v → Z.C.Adj (e u.1,u.2) (e v.1,v.2))
    (p : ∀ u, Z.loc (e u.1,u.2) = plant i d b (X.loc u)) :
    Resolved (· ≠ d) Z (e '' M) := by
  constructor
  · rintro ⟨_,s⟩ ⟨k,m,rfl⟩ y t r
    rw [p (k,s)] at r
    have off : (X.loc (k,s)).1 ≠ i :=
      fun z => t (r.1.symm.trans ((f.plant_root (X.leaf (k,s))).mpr z))
    rw [plant_off off] at r
    obtain ⟨v,n,g,z⟩ := l.lift m (fun w => off (r.1.trans w))
      ((raw_congr (f.ctx off (X.leaf (k,s)).live)).mp r)
    have u : (X.loc v).1 ≠ i := fun w => off ((X.hom g).1.trans w)
    refine ⟨(e v.1,v.2),⟨v.1,n,rfl⟩,a _ _ g,?_⟩
    rw [p v,plant_off u]
    exact mt (raw_congr (f.ctx u (X.leaf v).live)).mp z
  · rintro _ ⟨⟨_,s⟩,⟨⟨k,m,rfl⟩,n⟩,rfl⟩ _ ⟨⟨_,t⟩,⟨⟨j,w,rfl⟩,o⟩,rfl⟩ g
    rw [p (k,s)] at n g
    rw [p (j,t)] at o g
    exact l.stable
      ⟨(k,s),⟨m,mt (mt (f.plant_root (X.leaf (k,s))).mp) n⟩,rfl⟩
      ⟨(j,t),⟨w,mt (mt (f.plant_root (X.leaf (j,t))).mp) o⟩,rfl⟩
      ((f.adj (X.leaf (k,s)) (X.leaf (j,t))).mp g)

lemma focus_right (f : Plant Γ Ω d d false A B) (g : Plant Δ Ω j d true A B)
    (e : d ≠ c) (n : Δ c = none) (a : Demand X c d K) (p : Feeds Y j)
    {V : Set (X.ι ⊕ Y.ι)} (keep : ∀ i, Sum.inl i ∈ V → i ∈ K) :
    Focus (· ≠ c) (X.conjoin Y f g) d V := by
  obtain ⟨J,l,u,m,r⟩ := p
  refine ⟨Sum.inr '' J,?_,planted_resolved g l _ (fun _ _ z => z) (fun _ => rfl),?_⟩
  · rintro ⟨_,s⟩ ⟨k,_,rfl⟩
    exact plant_away g e n (X:=Y) (k,s)
  · intro N o t w
    have h : Off (· ≠ c) X (Sum.inl ⁻¹' N) := by
      intro v mv y ey z
      refine lift_left f g o mv (y:=y) ?_ z
      change (plant d d false y).1 ≠ c
      by_cases k : y.1 = d
      · simpa [plant,k] using e
      · rw [plant_off k]; exact ey
    exact a h (fun _ x => keep _ (t x)) ((reach_iff f g o e).mpr ⟨u,w ⟨_,m,rfl⟩,r⟩)

lemma focus_left (f : Plant Γ Ω i d false A B) (g : Plant Δ Ω d d true A B)
    (e : d ≠ c) (n : Γ c = none) (a : Demand Y c d U) (p : Feeds X i)
    {V : Set (X.ι ⊕ Y.ι)} (keep : ∀ i, Sum.inr i ∈ V → i ∈ U) :
    Focus (· ≠ c) (X.conjoin Y f g) d V := by
  obtain ⟨J,l,u,m,r⟩ := p
  refine ⟨Sum.inl '' J,?_,planted_resolved f l _ (fun _ _ z => z) (fun _ => rfl),?_⟩
  · rintro ⟨_,s⟩ ⟨k,_,rfl⟩
    exact plant_away f e n (X:=X) (k,s)
  · intro N o t w
    have h : Off (· ≠ c) Y (Sum.inr ⁻¹' N) := by
      intro v mv y ey z
      refine lift_right f g o mv (y:=y) ?_ z
      change (plant d d true y).1 ≠ c
      by_cases k : y.1 = d
      · simpa [plant,k] using e
      · rw [plant_off k]; exact ey
    exact a h (fun _ x => keep _ (t x)) ((reach_iff f g o e).mp ⟨u,w ⟨_,m,rfl⟩,r⟩)

end PWS.LKStar.G12.Outer
