import ProofsWithoutSyntax.LKStarG12ActivePort

/-!
# Resolved support at a last literal
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {U V X : Linking Γ} {Y : Linking Δ} {P : Addr → Prop}
  {x : ℕ} {s b : Bool} {c : Addr} {p : X.ι → Bool} {q : Y.ι → Bool}

def LastAt (P : Addr → Prop) (Γ : ASeq) (c : Addr) : Prop :=
  ∀ z, Γ z ≠ none → z ≠ c → P z

lemma LastAt.update (l : LastAt P Γ c) (A : Option Formula) :
    LastAt P (Function.update Γ c A) c := by
  intro z a e
  apply l z _ e
  rwa [Function.update_of_ne e] at a

lemma LastAt.empty (l : LastAt P Γ c) (M : Set X.ι) :
    restSites P X M c = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨⟨u,⟨_,n⟩,rfl⟩,h⟩
  exact n (l _ (X.leaf u).live h)

def Touch (P : Addr → Prop) (X : Linking Γ) (c : Addr) : Prop :=
  ∃ M, Resolved P X M ∧ X.Reaches M c

lemma last_touch (l : LastAt P Γ c) (h : Γ c = some (lit x s))
    (a : Supplies X c) : Touch P X c := by
  obtain ⟨M,k,t⟩ := a
  refine ⟨M,⟨fun _ m _ _ r => k m r,?_⟩,t⟩
  rintro _ ⟨u,⟨_,n⟩,rfl⟩ _ _ r
  exact literal_isolated h (by_contra fun e => n (l _ (X.leaf u).live e)) r

lemma Touch.image {t : V.ι → Bool} (a : Touch P U c) (g : Tagged U V t b) :
    Touch P V c := by
  obtain ⟨M,r,u,m,h⟩ := a
  obtain ⟨e,_,_,adj,loc⟩ := g
  exact ⟨_,r.image e (fun i j => (adj i j).mp) loc (fun _ _ => rfl),
    (e u.1,u.2),⟨_,m,rfl⟩,by rw [loc u]; exact h⟩

def Needed (P : Addr → Prop) (X : Linking Γ) (c : Addr) (p : X.ι → Bool) : Prop :=
  ∀ M, Resolved P X M → (∃ i ∈ M, p i = true) → X.Reaches M c

lemma needed_project {A B : Formula} (h : Γ c = some (conj A B)) (b : Bool)
    (a : ¬ Avoiding P X p c) :
    Needed P (X.project h b) c (fun i => p i.val) := by
  rintro M g ⟨i,m,t⟩
  by_contra z
  obtain ⟨f,k⟩ := g.unproject z
  exact a ⟨_,f,k,i.val,⟨i,m,rfl⟩,t⟩

theorem last_insert (f : Facing Γ Δ Ω c c x s)
    (u : LastAt P Γ c) (v : LastAt P Δ c) (hx : Touch P X c) (hy : Touch P Y c)
    (need : Needed P Y c q) (w : Extra P X p ∨ Extra P Y q) :
    Extra P (X.insert Y f) (joint X Y c s p q) := by
  have ok (M : Set X.ι) (N : Set Y.ι) :
      IsStable (raw Ω) (restSites P X M c ∪ restSites P Y N c) := by
    rw [u.empty, v.empty, Set.union_empty]
    exact fun _ m => m.elim
  rcases w with ⟨M,k,t⟩|⟨N,k,t⟩
  · obtain ⟨N,d,h⟩ := hy
    exact blend_host f k d (ok M N) h t
  · obtain ⟨M,d,h⟩ := hx
    exact blend_guest f d k (ok M N) h (need N k t) t

end PWS.LKStar.G12.Outer
