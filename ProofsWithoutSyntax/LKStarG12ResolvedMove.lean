import ProofsWithoutSyntax.LKStarG12Resolution

/-!
# Moving a resolution through projections and planted branches

A single resolution can ignore the new edges to the opposite branch.
Those edges occur only at a pending root.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Θ : ASeq} {X : Linking Γ} {Y : Linking Δ} {P : Addr → Prop}
  {p : X.ι → Bool} {q : Y.ι → Bool} {A B D E : Formula} {c i j : Addr}
  {b : Bool} {M : Set X.ι}

/-- An explicit move on the chosen couples. -/
lemma resolved_move (a : Resolved P X M) {R : X.ι → Y.ι → Prop}
    (h : Transfer P X Y R) (all : ∀ i ∈ M, ∃ j, R i j)
    (ctx : ∀ {i j}, R i j → ∀ b, P (Y.loc (j,b)).1 → P (X.loc (i,b)).1)
    (adj : ∀ {i j k l}, R i j → R k l → ∀ b s,
      (raw Δ).Adj (Y.loc (j,b)) (Y.loc (l,s)) → (raw Γ).Adj (X.loc (i,b)) (X.loc (k,s))) :
    Resolved P Y {j | ∃ i ∈ M, R i j} := by
  constructor
  · rintro ⟨j,b⟩ ⟨i,m,r⟩ y t e
    have u := ctx r b (e.1.symm ▸ (show P y.1 from t))
    rw [h.place r b u] at e
    obtain ⟨⟨k,s⟩,n,g,w⟩ := a.lift m t ((raw_congr (h.target _ u)).mp e)
    obtain ⟨l,z⟩ := all k n
    have v := (show P (X.loc (k,s)).1 from (X.hom g).1 ▸ u)
    refine ⟨(l,s),⟨k,n,z⟩,h.edge r z b s u g,?_⟩
    rw [h.place z s v]
    exact mt (raw_congr (h.target _ v)).mp w
  · rintro _ ⟨⟨j,b⟩,⟨⟨i,m,r⟩,n⟩,rfl⟩ _ ⟨⟨l,s⟩,⟨⟨k,t,z⟩,v⟩,rfl⟩ e
    exact a.stable ⟨(i,b),⟨m,fun u => n (by rw [h.place r b u]; exact u)⟩,rfl⟩
      ⟨(k,s),⟨t,fun u => v (by rw [h.place z s u]; exact u)⟩,rfl⟩ (adj r z b s e)

lemma Extra.move (a : Extra P X p) {R : X.ι → Y.ι → Prop}
    (h : Transfer P X Y R) (all : ∀ i, ∃ j, R i j)
    (ctx : ∀ {i j}, R i j → ∀ b, P (Y.loc (j,b)).1 → P (X.loc (i,b)).1)
    (adj : ∀ {i j k l}, R i j → R k l → ∀ b s,
      (raw Δ).Adj (Y.loc (j,b)) (Y.loc (l,s)) → (raw Γ).Adj (X.loc (i,b)) (X.loc (k,s)))
    (col : ∀ {i j}, R i j → q j = p i) : Extra P Y q := by
  obtain ⟨M,g,i,m,k⟩ := a
  obtain ⟨j,r⟩ := all i
  exact ⟨_,resolved_move g h (fun u _ => all u) ctx adj,j,⟨i,m,r⟩,(col r).trans k⟩

lemma Resolved.project (a : Resolved P X M) (h : Γ c = some (conj A B))
    (n : ¬ P c) (k : M ⊆ X.avoids c (!b)) :
    Resolved P (X.project h b) {j | ∃ i ∈ M, i = j.val} := by
  refine resolved_move a (transfer_project X h b n) (fun i m => ⟨⟨i,k m⟩,rfl⟩) ?_ ?_
  · rintro i j rfl s
    change P (strip c (X.loc (j.val,s))).1 → _
    rw [strip_root]
    exact id
  · rintro _ j _ l rfl rfl s t
    exact ((project_carry h b).adj (j.property s) (l.property t)
      (X.leaf (j.val,s)) (X.leaf (l.val,t))).mp

lemma Resolved.side (a : Resolved P X M) (h : Γ c = some (conj A B))
    (n : ¬ P c) : M ⊆ X.avoids c true ∨ M ⊆ X.avoids c false := by
  by_cases k : M ⊆ X.avoids c true
  · exact .inl k
  right
  obtain ⟨i,m,t⟩ := Set.not_subset.mp k
  change ¬ ∀ s, ¬ Under c true (X.loc (i,s)) at t
  push Not at t
  obtain ⟨s,r⟩ := t
  intro j v b g
  apply a.stable ⟨(i,s),⟨m,fun u => n (r.1 ▸ u)⟩,rfl⟩
    ⟨(j,b),⟨v,fun u => n (g.1 ▸ u)⟩,rfl⟩
  obtain ⟨p,e,w⟩ := (X.leaf (i,s)).at_root h r.1
  obtain ⟨q,f,z⟩ := (X.leaf (j,b)).at_root h g.1
  rw [e] at r ⊢
  rw [f] at g ⊢
  obtain ⟨_,p',rfl⟩ := r
  obtain ⟨_,q',rfl⟩ := g
  exact (raw_at (l:=(c,true::p')) h).mpr ⟨rfl,cross_between (b:=true) w z⟩

lemma Extra.project (a : Extra P X p) (h : Γ c = some (conj A B)) (n : ¬ P c) :
    Extra P (X.project h false) (fun j => p j.val) ∨
    Extra P (X.project h true) (fun j => p j.val) := by
  obtain ⟨M,r,i,m,k⟩ := a
  rcases r.side h n with s|s
  · exact .inl ⟨_,r.project h n (b:=false) s,⟨i,s m⟩,⟨i,m,rfl⟩,k⟩
  · exact .inr ⟨_,r.project h n (b:=true) s,⟨i,s m⟩,⟨i,m,rfl⟩,k⟩

lemma Extra.opened (f : Fresh Γ c) (h : Γ c = some (conj A B)) (k : cond b B A = disj D E)
    (n : ¬ P c) (lo : ¬ P (0::c)) (hi : ¬ P (1::c))
    {p : (X.project h b).ι → Bool} (a : Extra P (X.project h b) p) :
    Extra P (X.opened f h b k) (fun j => p j.val) := by
  refine a.move (transfer_open X f h b k n lo hi) (fun i => ⟨⟨i,trivial⟩,rfl⟩) ?_ ?_
    (fun e => congrArg p e.symm)
  · rintro _ j rfl s
    let u := (X.project h b).loc (j.val,s)
    change P (unpar c u).1 → P u.1
    by_cases e : u.1 = c
    · obtain ⟨d,r,t,_⟩ := ((X.project h b).leaf (j.val,s)).at_disj
        ((update_self_eq _).trans (congrArg some k)) e
      change u = _ at t
      rw [t,unpar_at]
      cases d
      · exact fun m => (lo m).elim
      · exact fun m => (hi m).elim
    rw [unpar_off e]
    exact id
  · rintro _ j _ l rfl rfl s t
    exact ((open_carry f _ k).adj trivial trivial
      ((X.project h b).leaf (j.val,s)) ((X.project h b).leaf (l.val,t))).mp

end PWS.LKStar.G12.Outer
