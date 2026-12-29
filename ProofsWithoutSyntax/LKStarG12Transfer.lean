import ProofsWithoutSyntax.LKStarG12FreeHub

/-!
# Transfer of a witness on unchanged roots

A relation on couples, possibly partial and many-to-many, can transport
a free part forward and pull a lifting part back. Only the indicated
roots have to be preserved. They exclude the root under reduction.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Θ : ASeq} {X : Linking Γ} {Y : Linking Δ} {Z : Linking Θ}
  {P : Addr → Prop} {d : Addr} {R : X.ι → Y.ι → Prop}

structure Transfer (P : Addr → Prop) (X : Linking Γ) (Y : Linking Δ)
    (R : X.ι → Y.ι → Prop) : Prop where
  target : ∀ z, P z → Δ z = Γ z
  total : ∀ i, (∀ b, P (X.loc (i,b)).1) → ∃ j, R i j
  place : ∀ {i j}, R i j → ∀ b, P (X.loc (i,b)).1 → Y.loc (j,b) = X.loc (i,b)
  edge : ∀ {i j k l}, R i j → R k l → ∀ b a, P (X.loc (i,b)).1 →
    X.C.Adj (i,b) (k,a) → Y.C.Adj (j,b) (l,a)
  back : ∀ {i j}, R i j → ∀ b, P (X.loc (i,b)).1 →
    ∀ v, Y.C.Adj (j,b) v → ∃ k, R k v.1 ∧ X.C.Adj (i,b) (k,v.2)

lemma Transfer.forward {M : Set X.ι} {D : Finset Addr} (h : Transfer P X Y R)
    (a : Inside P X M) (f : Free X D M) :
    Inside P Y {j | ∃ i ∈ M, R i j} ∧ Free Y D {j | ∃ i ∈ M, R i j} := by
  constructor
  · rintro ⟨j,b⟩ ⟨i,m,k⟩
    rw [h.place k b (a (i,b) m)]
    exact a (i,b) m
  · rintro ⟨j,b⟩ ⟨i,m,k⟩ y w e
    have p := a (i,b) m
    rw [h.place k b p] at w e
    obtain ⟨⟨v,s⟩,n,l,u⟩ := f m w ((raw_congr (h.target _ p)).mp e)
    obtain ⟨t,z⟩ := h.total v (fun r => a (v,r) n)
    refine ⟨(t,s),⟨v,n,z⟩,h.edge k z b s p l,?_⟩
    rw [h.place z s (a (v,s) n)]
    exact mt (raw_congr (h.target _ (a (v,s) n))).mp u

lemma Transfer.pull {N : Set Y.ι} (h : Transfer P X Y R) (a : Off P Y N) :
    Off P X {i | ∃ j ∈ N, R i j} := by
  rintro ⟨i,b⟩ ⟨j,n,k⟩ y m r
  have p : P (X.loc (i,b)).1 := r.1.symm ▸ (show P y.1 from m)
  have e := (raw_congr (h.target _ p)).mpr r
  rw [← h.place k b p] at e
  obtain ⟨⟨t,s⟩,l,w,u⟩ := a (u:=(j,b)) n m e
  obtain ⟨v,z,q⟩ := h.back k b p (t,s) w
  have pv : P (X.loc (v,s)).1 := (X.hom q).1 ▸ p
  rw [h.place z s pv] at u
  exact ⟨(v,s),⟨t,l,z⟩,q,mt (raw_congr (h.target _ pv)).mpr u⟩

theorem Reserve.transfer (a : Reserve P X d) (h : Transfer P X Y R) : Reserve P Y d := by
  obtain ⟨M,i,f,u⟩ := a
  obtain ⟨b,k⟩ := h.forward i f
  refine ⟨_,b,k,fun N l g => u _ (h.pull l) ?_⟩
  intro v n
  obtain ⟨t,p⟩ := h.total v (fun s => i (v,s) n)
  exact ⟨t,g ⟨v,n,p⟩,p⟩

variable {c i j : Addr} {b : Bool} {A B : Formula}

lemma transfer_project (X : Linking Γ) (h : Γ c = some (conj A B)) (q : Bool)
    (e : ¬ P c) : Transfer P X (X.project h q) (fun i k => i = k.val) := by
  refine ⟨fun z m => Function.update_of_ne (show z ≠ c from fun u => e (u ▸ m)) _ _,?_,?_,?_,?_⟩
  · intro i p
    exact ⟨⟨i,fun b u => e (u.1 ▸ p b)⟩,rfl⟩
  · rintro _ j rfl b p
    exact strip_off (fun v => e (v ▸ p))
  · rintro _ j _ k rfl rfl b s _ a
    exact a
  · rintro _ j rfl b _ ⟨k,t⟩ a
    exact ⟨k.val,rfl,a⟩

lemma transfer_open {D E : Formula} (X : Linking Γ) (f : Fresh Γ c)
    (h : Γ c = some (conj A B)) (q : Bool) (k : cond q B A = disj D E)
    (e : ¬ P c) (a : ¬ P (0::c)) (b : ¬ P (1::c)) :
    Transfer P (X.project h q) (X.opened f h q k) (fun i j => i = j.val) := by
  refine ⟨?_,fun i _ => ⟨⟨i,trivial⟩,rfl⟩,?_,?_,?_⟩
  · intro z p
    have v : z ≠ c := fun t => e (t ▸ p)
    rw [Function.update_of_ne v]
    exact split_off v ⟨fun t => a (t ▸ p),fun t => b (t ▸ p)⟩
  · rintro _ j rfl t p
    exact unpar_off (fun v => e (v ▸ p))
  · rintro _ u _ v rfl rfl _ _ _ d
    exact d
  · rintro _ u rfl _ _ ⟨v,t⟩ d
    exact ⟨v.val,rfl,d⟩

lemma transfer_left (X : Linking Γ) (Y : Linking Δ) (f : Plant Γ Θ i c false A B)
    (g : Plant Δ Θ j c true A B) (e : ¬ P i) (ctx : ∀ z, P z → Θ z = Γ z) :
    Transfer P X (X.conjoin Y f g) (fun k v => v = .inl k) := by
  refine ⟨ctx,fun k _ => ⟨_,rfl⟩,?_,?_,?_⟩
  · rintro k _ rfl b p
    exact plant_off (fun v => e (v ▸ p))
  · rintro k _ v _ rfl rfl _ _ _ a
    exact a
  · rintro k _ rfl b p ⟨v|v,t⟩ a
    · exact ⟨v,rfl,a⟩
    · have h : (X.loc (k,b)).1 = i := a.1
      exact (e (h ▸ p)).elim

lemma transfer_right (X : Linking Γ) (Y : Linking Δ) (f : Plant Γ Θ i c false A B)
    (g : Plant Δ Θ j c true A B) (e : ¬ P j) (ctx : ∀ z, P z → Θ z = Δ z) :
    Transfer P Y (X.conjoin Y f g) (fun k v => v = .inr k) := by
  refine ⟨ctx,fun k _ => ⟨_,rfl⟩,?_,?_,?_⟩
  · rintro k _ rfl b p
    exact plant_off (fun v => e (v ▸ p))
  · rintro k _ v _ rfl rfl _ _ _ a
    exact a
  · rintro k _ rfl b p ⟨v|v,t⟩ a
    · have h : (Y.loc (k,b)).1 = j := a.2
      exact (e (h ▸ p)).elim
    · exact ⟨v,rfl,a⟩

end PWS.LKStar.G12.Outer
