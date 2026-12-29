import ProofsWithoutSyntax.LKStarG12Every

/-!
# Every choice retains a coloured witness through a literal
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Θ Ω : ASeq} {P : Addr → Prop} {X : Linking Γ} {Y : Linking Δ}
  {p : X.ι → Bool} {q : Y.ι → Bool} {S T : Set Loc} {c i j : Addr} {A B D E : Formula}
  {b : Bool}

variable {x : ℕ} {s : Bool}

/-- In a layer before insertion the literal may be used freely. -/
def permit (c : Addr) (S : Set Loc) : Set Loc := {l | l.1 = c ∨ l ∈ S}

lemma Allows.permit (a : Allows P Ω S) (r : SameOff c Γ Ω)
    (h : Γ c = some (lit x s)) : Allows P Γ (Outer.permit c S) := by
  refine ⟨fun z k v => .inr (a.1 z k v),?_⟩
  intro z F e
  by_cases b : z = c
  · subst z
    cases Option.some.inj (e.symm.trans h)
    exact Or.inl rfl
  have v (t : Path) : (z,t) ∈ Outer.permit c S ↔ (z,t) ∈ S := or_iff_right b
  simp only [v]
  exact a.2 z F ((r z b).symm.trans e)

lemma colour_copy (f : Facing Γ Δ Ω c c x s) (k : X.hits c s)
    {N : Set Y.ι} (b : Off P Y N) (miss : ¬ Y.Reaches N c)
    (v : ∀ u, u.1 ∈ N → Y.loc u ∈ permit c S)
    (red : ∃ i ∈ N, q i = true) :
    Coloured P (X.insert Y f) (joint X Y c s p q) S := by
  let h := f.graft X
  let L : Set (Slots X Y (X.hits c s)) := {w | ∃ v ∈ N, w = .inr (k,v)}
  have off {u : Token Y.ι} (m : u.1 ∈ N) : (Y.loc u).1 ≠ c := fun e => miss ⟨u,m,e⟩
  have oo (u : Token Y.ι) (m : u.1 ∈ N) : origin Y (X.hits c s) c (copy k u) = .inr (k,u) :=
    origin_kept k (off m)
  obtain ⟨i,m,r⟩ := red
  refine ⟨L,?_,?_,.inr (k,i),⟨i,m,rfl⟩,by change (p k.val || q i) = true; simp [r]⟩
  · change Off P (X.graft Y h) L
    rintro ⟨_,t⟩ ⟨j,n,rfl⟩ y py d
    change (raw Ω).Adj ((X.graft Y h).loc (copy k (j,t))) y at d
    rw [graft_loc_right (h:=h) (oo (j,t) n)] at d
    obtain ⟨w,o,g,e⟩ := b n py
      ((raw_congr (f.right (off (u:=(j,t)) n) (Y.leaf (j,t)).live)).mp d)
    refine ⟨copy k w,⟨w.1,o,rfl⟩,(graft_adj_right (oo (j,t) n) (oo w o)).mpr ⟨rfl,g⟩,?_⟩
    rw [graft_loc_right (oo w o)]
    exact mt (raw_congr (f.right (off o) (Y.leaf w).live)).mp e
  · rintro ⟨_,t⟩ ⟨j,n,rfl⟩
    change (X.graft Y h).loc (copy k (j,t)) ∈ S
    rw [graft_loc_right (oo (j,t) n)]
    exact (v (j,t) n).resolve_left (off n)

lemma insert_colours (f : Facing Γ Δ Ω c c x s) (a : Allows P Ω S)
    (z : Coloured P X p (permit c S)) (w : Coloured P Y q (permit c S)) :
    Coloured P (X.insert Y f) (joint X Y c s p q) S := by
  obtain ⟨M,l,r,i,m,k⟩ := z
  obtain ⟨N,u,v,j,n,b⟩ := w
  by_cases live : ∀ i ∈ M, i ∈ X.hits c s → Y.Reaches N c
  · refine ⟨_,blend_off f l u live,?_,?_⟩
    · intro t d
      by_cases ht : P ((X.insert Y f).loc t).1
      · exact a.1 _ ht _
      rcases blend_sites f (P:=P) (M:=M) (N:=N) ⟨t,⟨d,ht⟩,rfl⟩ with e|e
      · obtain ⟨⟨t,⟨x,_⟩,eq⟩,o⟩ := e
        exact (eq ▸ r t x : (X.insert Y f).loc _ ∈ permit c S).resolve_left o
      · obtain ⟨⟨t,⟨x,_⟩,eq⟩,o⟩ := e
        exact (eq ▸ v t x : (X.insert Y f).loc _ ∈ permit c S).resolve_left o
    · by_cases t : i ∈ X.hits c s
      · exact ⟨.inr (⟨i,t⟩,j),⟨m,n⟩,by change (p i || q j) = true; simp [k]⟩
      exact ⟨.inl ⟨i,t⟩,m,k⟩
  push Not at live
  obtain ⟨i,_,h,miss⟩ := live
  exact colour_copy f ⟨i,h⟩ u miss v ⟨j,n,b⟩

theorem Everywhere.insert (a : Everywhere P X p) (d : Everywhere P Y q)
    (f : Facing Γ Δ Ω c c x s) (l : SameOff c Γ Ω) (r : SameOff c Δ Ω) :
    Everywhere P (X.insert Y f) (joint X Y c s p q) :=
  fun _ h => insert_colours f h (a _ (h.permit l f.first)) (d _ (h.permit r f.second))

end PWS.LKStar.G12.Outer
