import ProofsWithoutSyntax.LKStarG12Rigid

/-!
# The untouched child of the root

At the active child, omit all lifting requirements. After deleting the
disjunctive side there, the opened proof cannot supply the other child.
The conjunction projection at that other child supplies a free part
which requires precisely this missing support.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c d i j : Addr} {b : Bool}
  {X : Linking Γ} {Y : Linking Δ} {Z : Linking Ω} {M K : Set X.ι} {U : Set Y.ι}

def Away (X : Linking Γ) (c : Addr) : Set X.ι :=
  {i | ∀ b, (X.loc (i,b)).1 ≠ c}

def Demand (X : Linking Γ) (c d : Addr) (K : Set X.ι) : Prop :=
  ∀ ⦃N⦄, Off (· ≠ c) X N → N ⊆ K → ¬ X.Reaches N d

def Stock (X : Linking Γ) (c d : Addr) (K : Set X.ι) : Prop :=
  ∃ M, Inside (· ≠ c) X M ∧ Free X {d} M ∧ ∀ N, Off (· ≠ c) X N → N ⊆ K → ¬ M ⊆ N

def Supplies (X : Linking Γ) (i : Addr) : Prop :=
  ∃ M, X.Lifts M ∧ X.Reaches M i

lemma supply_projection (h : Γ c = some (conj A B)) (l : X.Lax)
    (r : Rigid X c) (p : X.Reaches Set.univ c) (q : Bool) :
    Supplies (X.project h q) c := by
  obtain ⟨K,n,k⟩ := lax_iff.mp (project_lax l h q)
  exact ⟨K,k,rigid_meets r p h q k n⟩

lemma demand_open {D E : Formula} (f : Fresh Γ i) (h : Γ i = some (conj A B))
    (q : Bool) (k : cond q B A = disj D E) (r : Rigid (X.project h q) i)
    (e : c = 0::i ∨ c = 1::i)
    (hit : (X.opened f h q k).Reaches Set.univ c) :
    Demand (X.opened f h q k) c d (Away (X.opened f h q k) c) := by
  intro N l a p
  obtain ⟨u,_,w⟩ := hit
  obtain ⟨v,m,_⟩ := p
  have all := inside_lifts l (fun t m => a m t.2)
  have x := rigid_open f h q k r all ⟨v.1,m⟩ u (w.symm ▸ e)
  exact a x u.2 w

lemma Stock.transfer {R : X.ι → Y.ι → Prop} (a : Stock X c d K)
    (h : Transfer (· ≠ c) X Y R) (k : ∀ i j, R i j → j ∈ U → i ∈ K) :
    Stock Y c d U := by
  obtain ⟨M,i,f,u⟩ := a
  obtain ⟨b,p⟩ := h.forward i f
  refine ⟨_,b,p,fun N l g t => u _ (h.pull l) ?_ ?_⟩
  · rintro j ⟨w,n,r⟩
    exact k j w r (g n)
  · intro v n
    obtain ⟨w,r⟩ := h.total v (fun s => i (v,s) n)
    exact ⟨w,t ⟨v,n,r⟩,r⟩

lemma Stock.project (a : Stock X c d (X.avoids c (!b))) (h : Γ c = some (conj A B))
    (fr : Fresh Γ c) : Reserve (Elsewhere c) (X.project h b) d := by
  have w : Stock (X.project h b) c d Set.univ :=
    a.transfer (transfer_project X h b (fun m => m rfl))
      (fun _ k e _ => e.symm ▸ k.property)
  obtain ⟨M,i,f,u⟩ := w
  have fixed {z} (n : Function.update Γ c (some (cond b B A)) z ≠ none) (p : z ≠ c) :
      Elsewhere c z := by
    rw [Function.update_of_ne p] at n
    exact ⟨p,fr.off n⟩
  refine ⟨M,fun t m => fixed ((X.project h b).leaf t).live (i t m),f,fun N o => u N ?_
    (Set.subset_univ _)⟩
  intro t m y p r
  exact o m (fixed (raw_leaf r).2.choose_spec.live p) r

/-- The free part on a planted branch. -/
lemma planted_free (f : Plant Γ Ω i d b A B) (l : X.Lifts M)
    (e : X.ι → Z.ι)
    (a : ∀ u v, X.C.Adj u v → Z.C.Adj (e u.1,u.2) (e v.1,v.2))
    (p : ∀ u : Token X.ι, Z.loc (e u.1,u.2) = plant i d b (X.loc u)) :
    Free Z {d} (e '' M) := by
  rintro ⟨_,s⟩ ⟨k,m,rfl⟩ y t r
  rw [p (k,s)] at t r
  rcases f.back (X.leaf (k,s)) r with ⟨w,h,rfl⟩|⟨v,w,_,rfl,_⟩
  · obtain ⟨v,n,g,z⟩ := l m h
    obtain ⟨_,w'⟩ := (raw_leaf h).2
    refine ⟨(e v.1,v.2),⟨v.1,n,rfl⟩,a _ _ g,?_⟩
    rw [p v]
    exact mt (f.adj (X.leaf v) w').mp z
  · exact (t d (Finset.mem_singleton_self d) b
      ((plant_side f (X.leaf (k,s))).mpr ⟨v,rfl⟩) ⟨rfl,w,rfl⟩).elim

lemma plant_away (f : Plant Γ Ω i d b A B) (e : d ≠ c) (n : Γ c = none)
    (u : Token X.ι) : (plant i d b (X.loc u)).1 ≠ c := by
  by_cases a : (X.loc u).1 = i
  · exact fun h => e (((f.plant_root (X.leaf u)).mpr a).symm.trans h)
  · rw [plant_off a]
    exact fun h => (X.leaf u).live (h.symm ▸ n)

lemma stock_right (f : Plant Γ Ω d d false A B) (g : Plant Δ Ω j d true A B)
    (e : d ≠ c) (n : Δ c = none) (a : Demand X c d K) (p : Supplies Y j)
    {V : Set (X.ι ⊕ Y.ι)} (keep : ∀ i, Sum.inl i ∈ V → i ∈ K) :
    Stock (X.conjoin Y f g) c d V := by
  obtain ⟨J,l,u,m,r⟩ := p
  refine ⟨Sum.inr '' J,?_,planted_free g l _ (fun _ _ z => z) (fun _ => rfl),?_⟩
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

lemma stock_left (f : Plant Γ Ω i d false A B) (g : Plant Δ Ω d d true A B)
    (e : d ≠ c) (n : Γ c = none) (a : Demand Y c d U) (p : Supplies X i)
    {V : Set (X.ι ⊕ Y.ι)} (keep : ∀ i, Sum.inr i ∈ V → i ∈ U) :
    Stock (X.conjoin Y f g) c d V := by
  obtain ⟨J,l,u,m,r⟩ := p
  refine ⟨Sum.inl '' J,?_,planted_free f l _ (fun _ _ z => z) (fun _ => rfl),?_⟩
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
