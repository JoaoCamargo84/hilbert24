import ProofsWithoutSyntax.LKStarG12ResolvedAvoid

/-!
# Persistence at a literal with a late-only host

A compatible part on the opposite side either reaches the literal or
avoids it. In the latter case, any late-only host makes an extra copy.
The argument requires no assumption on cycles or on contraction.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {X : Linking Γ} {Y : Linking Δ} {P : Addr → Prop}
  {c : Addr} {x : ℕ} {s : Bool} {M : Set X.ι} {N : Set Y.ι}
  {p : X.ι → Bool} {q : Y.ι → Bool}

def SameOff (c : Addr) (Γ Δ : ASeq) := ∀ z, z ≠ c → Γ z = Δ z

lemma SameOff.symm (g : SameOff c Γ Δ) : SameOff c Δ Γ :=
  fun z n => (g z n).symm

lemma SameOff.trans (g : SameOff c Γ Δ) (h : SameOff c Δ Ω) : SameOff c Γ Ω :=
  fun z n => (g z n).trans (h z n)

lemma update_same {A B : Option Formula} :
    SameOff c (Function.update Γ c A) (Function.update Γ c B) := by
  intro z n
  rw [Function.update_of_ne n,Function.update_of_ne n]

theorem compatible (a : Resolved P X M) (l : Y.Lax)
    (u : SameOff c Γ Ω) (v : SameOff c Δ Ω) :
    ∃ N, N.Nonempty ∧ Resolved P Y N ∧
      IsStable (raw Ω) (restSites P X M c ∪ restSites P Y N c) := by
  have fin : (restSites P X M c).Finite :=
    (boundary_finite P X M).subset (fun _ h => h.1)
  have stable : IsStable (raw Δ) (restSites P X M c) :=
    fun _ m _ n e => a.stable m.1 n.1 ((raw_congr ((v.trans u.symm) _ m.2)).mp e)
  obtain ⟨N,k,b,g⟩ := resolve_lax l P fin stable
  have sub : restSites P X M c ∪ restSites P Y N c ⊆ boundary P Y N ∪ restSites P X M c :=
    fun _ m => m.elim Or.inr (fun j => .inl j.1)
  exact ⟨N,k,b,fun _ m _ n e => g (sub m) (sub n)
    ((raw_congr (v.symm _ (m.elim (fun t => t.2) (fun t => t.2)))).mp e)⟩

lemma base_extra (f : Facing Γ Δ Ω c c x s)
    (u : SameOff c Γ Ω) (a : Resolved P X M) (miss : ¬ X.Reaches M c)
    (red : ∃ i ∈ M, p i = true) :
    Extra P (X.insert Y f) (joint X Y c s p q) := by
  have b : Resolved P Y ∅ := ⟨(fun _ m => m.elim),by rintro _ ⟨_,⟨m,_⟩,_⟩; exact m.elim⟩
  have sub : restSites P X M c ∪ restSites P Y ∅ c ⊆ restSites P X M c := by
    rintro _ (m|⟨⟨_,⟨m,_⟩,_⟩,_⟩)
    · exact m
    · exact m.elim
  have g := blend_resolved f a b (fun _ m _ n e =>
    a.stable (sub m).1 (sub n).1 ((raw_congr (u.symm _ (sub m).2)).mp e))
    (fun i m k => (miss ⟨(i,s),m,k⟩).elim)
  obtain ⟨i,m,t⟩ := red
  exact ⟨_,g,.inl ⟨i,fun k => miss ⟨(i,s),m,k⟩⟩,m,t⟩

/-- When the literal is unavoidable in every nonempty resolution,
one may use either orientation without an extra host. -/
theorem necessary_insert (f : Facing Γ Δ Ω c c x s)
    (u : SameOff c Γ Ω) (v : SameOff c Δ Ω) (l : X.Lax) (r : Y.Lax)
    (nx : ¬ Bypass P X c) (ny : ¬ Bypass P Y c)
    (a : Extra P X p ∨ Extra P Y q) :
    Extra P (X.insert Y f) (joint X Y c s p q) := by
  rcases a with ⟨M,g,i,m,k⟩|⟨N,g,i,m,k⟩
  · obtain ⟨N,b,t,d⟩ := compatible g r u v
    exact blend_host f g t d (by_contra fun w => ny ⟨N,b,t,w⟩) ⟨i,m,k⟩
  · obtain ⟨M,b,t,d⟩ := compatible g l v u
    rw [Set.union_comm] at d
    exact blend_guest f t g d (by_contra fun w => nx ⟨M,b,t,w⟩)
      (by_contra fun w => ny ⟨N,⟨i,m⟩,g,w⟩) ⟨i,m,k⟩

theorem resolved_insert (f : Facing Γ Δ Ω c c x s)
    (u : SameOff c Γ Ω) (v : SameOff c Δ Ω) (l : X.Lax) (r : Y.Lax)
    (both : Bypass P X c ↔ Bypass P Y c)
    (host : Bypass P Y c → ∃ i ∈ X.hits c s, p i = true)
    (a : Extra P X p ∨ Extra P Y q) :
    Extra P (X.insert Y f) (joint X Y c s p q) := by
  by_cases b : Bypass P Y c
  · exact copy_extra f b (host b)
  exact necessary_insert f u v l r (mt both.mp b) b a

variable {V : Linking Γ}

def MarkedHost (X : Linking Γ) (p : X.ι → Bool) (c : Addr) (b : Bool) : Prop :=
  ∃ u, p u.1 = true ∧ Under c b (X.loc u) ∧ u.1 ∈ X.avoids c (!b)

lemma marked_hit {b d : Bool} (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (e : cond b (lit x (!s)) (lit x s) = lit x d) (m : MarkedHost X p c b) :
    ∃ i ∈ (X.project h b).hits c d, p i.val = true := by
  obtain ⟨u,t,a,k⟩ := m
  let i : (X.project h b).ι := ⟨u.1,k⟩
  exact ⟨i,(X.project h b).hits_complete ((update_self_eq _).trans (congrArg some e))
    (i,u.2) ((strip_root _ _).trans a.1),t⟩

theorem literal_marked (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (n : ¬ P c) (b : Bool) (a : Tagged V X p false) (w : Extra P X p)
    (l : X.Lax) (host : Bypass P X c → MarkedHost X p c b) :
    Ahead P (V.literal h b) (X.literal h b) := by
  have alt := w.project h n
  cases b
  · refine ⟨_,(a.project h false).insert_with (· || ·) rfl (a.project h true) facing_first,?_⟩
    exact resolved_insert facing_first update_same update_same (project_lax l h false)
      (project_lax l h true) ((bypass_iff h n false).trans (bypass_iff h n true).symm)
      (fun k => marked_hit (b:=false) h rfl (host ((bypass_iff h n true).mp k))) alt
  · refine ⟨_,(a.project h true).insert_with (· || ·) rfl (a.project h false) facing_second,?_⟩
    exact resolved_insert facing_second update_same update_same (project_lax l h true)
      (project_lax l h false) ((bypass_iff h n true).trans (bypass_iff h n false).symm)
      (fun k => marked_hit (b:=true) h rfl (host ((bypass_iff h n false).mp k))) alt.symm

end PWS.LKStar.G12.Outer
