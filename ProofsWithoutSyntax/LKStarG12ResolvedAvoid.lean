import ProofsWithoutSyntax.LKStarG12ResolvedBlend

/-!
# Resolved parts missing a literal

When there is a late-only host, a single part avoiding the cut can
be copied into its world. The host itself need not be in the hub.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {X : Linking Γ} {Y : Linking Δ} {P : Addr → Prop}
  {c : Addr} {x : ℕ} {s : Bool} {M : Set X.ι} {N : Set Y.ι}
  {p : X.ι → Bool} {q : Y.ι → Bool}

lemma Resolved.image (a : Resolved P X M)
    (e : X.ι → Y.ι) (adj : ∀ u v, X.C.Adj u v → Y.C.Adj (e u.1,u.2) (e v.1,v.2))
    (place : ∀ u, Y.loc (e u.1,u.2) = X.loc u)
    (same : ∀ u, u.1 ∈ M → Δ (X.loc u).1 = Γ (X.loc u).1) :
    Resolved P Y (e '' M) := by
  have sub : boundary P Y (e '' M) ⊆ boundary P X M := by
    rintro _ ⟨⟨_,b⟩,⟨⟨i,m,rfl⟩,n⟩,rfl⟩
    rw [place (i,b)] at n ⊢
    exact ⟨(i,b),⟨m,n⟩,rfl⟩
  constructor
  · rintro ⟨_,b⟩ ⟨i,m,rfl⟩ y t h
    rw [place (i,b)] at h
    obtain ⟨v,n,g,w⟩ := a.lift m t ((raw_congr (same (i,b) m)).mp h)
    exact ⟨(e v.1,v.2),⟨v.1,n,rfl⟩,adj (i,b) v g,by
      rw [place v]; exact mt (raw_congr (same v n)).mp w⟩
  · intro l m r n d
    obtain ⟨u,⟨k,_⟩,rfl⟩ := sub m
    exact a.stable (sub m) (sub n) ((raw_congr (same u k)).mp d)

lemma resolve_lax {S : Set Loc} (h : X.Lax) (P : Addr → Prop)
    (fin : S.Finite) (stable : IsStable (raw Γ) S) :
    ∃ M, M.Nonempty ∧ Resolved P X M ∧ IsStable (raw Γ) (boundary P X M ∪ S) := by
  have : Nonempty X.core.ι := h.to_subtype
  obtain ⟨M,n,a,b⟩ := resolve X.core_lifts P fin stable
  refine ⟨_,n.image Subtype.val,a.image (Y:=X) Subtype.val
    (fun _ _ z => z) (fun _ => rfl) (fun _ _ => rfl),?_⟩
  have sub : boundary P X (Subtype.val '' M) ⊆ boundary P X.core M := by
    rintro _ ⟨⟨_,s⟩,⟨⟨i,m,rfl⟩,u⟩,rfl⟩
    exact ⟨(i,s),⟨m,u⟩,rfl⟩
  have u := Set.union_subset_union sub (Set.Subset.refl S)
  exact fun _ i _ j => b (u i) (u j)

/-- There is at least one nonempty resolution avoiding c. -/
def Bypass (P : Addr → Prop) (X : Linking Γ) (c : Addr) : Prop :=
  ∃ M, M.Nonempty ∧ Resolved P X M ∧ ¬ X.Reaches M c

lemma Resolved.unproject {A B : Formula} {b : Bool} {h : Γ c = some (conj A B)}
    {M : Set (X.project h b).ι} (a : Resolved P (X.project h b) M)
    (miss : ¬ (X.project h b).Reaches M c) :
    Resolved P X (Subtype.val '' M) ∧ ¬ X.Reaches (Subtype.val '' M) c := by
  have place (u : Token (X.project h b).ι) (m : u.1 ∈ M) :
      (X.project h b).loc u = X.loc (u.1.val,u.2) :=
    strip_off (fun k => miss ⟨u,m,(strip_root _ _).trans k⟩)
  have off (u : Token (X.project h b).ι) (m : u.1 ∈ M) :
      (X.loc (u.1.val,u.2)).1 ≠ c := fun k => miss ⟨u,m,(strip_root _ _).trans k⟩
  have sub : boundary P X (Subtype.val '' M) ⊆ boundary P (X.project h b) M := by
    rintro _ ⟨⟨_,s⟩,⟨⟨i,m,rfl⟩,n⟩,rfl⟩
    exact ⟨(i,s),⟨m,by rw [place (i,s) m]; exact n⟩,place (i,s) m⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨_,s⟩ ⟨i,m,rfl⟩ y t g
    have e := (raw_congr (Function.update_of_ne (off (i,s) m) (some (cond b B A)) Γ)).mpr g
    rw [← place (i,s) m] at e
    obtain ⟨v,n,k,d⟩ := a.lift m t e
    rw [place v n] at d
    exact ⟨(v.1.val,v.2),⟨v.1,n,rfl⟩,k,mt (raw_congr (Function.update_of_ne (off v n) _ _)).mpr d⟩
  · rintro _ l r n e
    obtain ⟨⟨_,s⟩,⟨⟨i,m,rfl⟩,_⟩,rfl⟩ := l
    exact a.stable (sub ⟨(i.val,s),⟨⟨i,m,rfl⟩,by assumption⟩,rfl⟩)
      (sub n) ((raw_congr (Function.update_of_ne (off (i,s) m) _ _)).mpr e)
  · rintro ⟨⟨_,s⟩,⟨i,m,rfl⟩,k⟩
    exact off (i,s) m k

lemma bypass_iff {A B : Formula} (h : Γ c = some (conj A B)) (n : ¬ P c) (b : Bool) :
    Bypass P (X.project h b) c ↔ Bypass P X c := by
  constructor
  · rintro ⟨M,k,a,r⟩
    exact ⟨_,k.image _,a.unproject r⟩
  · rintro ⟨M,⟨i,m⟩,a,r⟩
    have s : M ⊆ X.avoids c (!b) := fun v k d u => r ⟨(v,d),k,u.1⟩
    refine ⟨{j | ∃ k ∈ M, k = j.val},⟨⟨i,s m⟩,i,m,rfl⟩,a.project h n (b:=b) s,?_⟩
    rintro ⟨⟨j,t⟩,⟨_,k,rfl⟩,e⟩
    exact r ⟨(j.val,t),k,(strip_root _ _).symm.trans e⟩

lemma copy_extra (f : Facing Γ Δ Ω c c x s) (a : Bypass P Y c)
    (red : ∃ i ∈ X.hits c s, p i = true) :
    Extra P (X.insert Y f) (joint X Y c s p q) := by
  obtain ⟨i,u,z⟩ := red
  obtain ⟨N,⟨v,m⟩,b,miss⟩ := a
  let k : X.hits c s := ⟨i,u⟩
  let h := f.graft X
  let L : Set (Slots X Y (X.hits c s)) := {w | ∃ v ∈ N, w = .inr (k,v)}
  have off {v : Token Y.ι} (m : v.1 ∈ N) : (Y.loc v).1 ≠ c := fun e => miss ⟨v,m,e⟩
  have oo (v : Token Y.ι) (m : v.1 ∈ N) : origin Y (X.hits c s) c (copy k v) = .inr (k,v) :=
    origin_kept k (off m)
  have sub : boundary P (X.graft Y h) L ⊆ boundary P Y N := by
    rintro _ ⟨⟨_,t⟩,⟨⟨j,n,rfl⟩,w⟩,rfl⟩
    change ¬ P ((X.graft Y h).loc (copy k (j,t))).1 at w
    change (X.graft Y h).loc (copy k (j,t)) ∈ _
    rw [graft_loc_right (h:=h) (oo (j,t) n)] at w ⊢
    exact ⟨(j,t),⟨n,w⟩,rfl⟩
  refine ⟨L,⟨?_,?_⟩,.inr (k,v),⟨v,m,rfl⟩,by change (p i || q v) = true; simp [z]⟩
  · change Off P (X.graft Y h) L
    rintro ⟨_,t⟩ ⟨j,n,rfl⟩ y py r
    change (raw Ω).Adj ((X.graft Y h).loc (copy k (j,t))) y at r
    rw [graft_loc_right (h:=h) (oo (j,t) n)] at r
    obtain ⟨w,o,d,e⟩ := b.lift n py
      ((raw_congr (f.right (off (v:=(j,t)) n) (Y.leaf (j,t)).live)).mp r)
    refine ⟨copy k w,⟨w.1,o,rfl⟩,(graft_adj_right (oo (j,t) n) (oo w o)).mpr ⟨rfl,d⟩,?_⟩
    rw [graft_loc_right (oo w o)]
    exact mt (raw_congr (f.right (off o) (Y.leaf w).live)).mp e
  · intro l d r e g
    have u := sub d
    obtain ⟨w,⟨j,_⟩,rfl⟩ := u
    exact b.stable (sub d) (sub e) ((raw_congr (f.right (off j) (Y.leaf w).live)).mp g)

end PWS.LKStar.G12.Outer
