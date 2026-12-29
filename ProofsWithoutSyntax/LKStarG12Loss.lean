import ProofsWithoutSyntax.LKStarG12Sync

/-!
# Any disappearance in a maximal run occurs at an active literal

Both prefixes are part of the statement. The early suffix ends at a
positive maximum of the entire system with arbitrary collection.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c i j : Addr}
  {U V : Linking Γ} {K : Finset Addr} {r s t u v w : State}

def fixed (r : State) (z : Addr) : Prop := r.rest z ≠ none

lemma fixed_iff (e : t.rest = r.rest) {z : Addr} (k : t.Γ z ≠ none) :
    fixed r z ↔ z ∉ t.cuts := by
  unfold fixed
  rw [← e]
  simp [State.rest,k]

lemma fixed_off (e : t.rest = r.rest) (m : c ∈ t.cuts) (z : Addr)
    (p : fixed r z) : z ≠ c ∧ t.Γ z ≠ none := by
  unfold fixed at p
  rw [← e] at p
  by_cases a : z ∈ t.cuts
  · simp [State.rest,a] at p
  exact ⟨fun h => a (h.symm ▸ m),by simpa [State.rest,a] using p⟩

lemma fixed_away (e : t.rest = r.rest) (m : c ∈ t.cuts) (f : Fresh t.Γ c) :
    ∀ z, fixed r z → Elsewhere c z := by
  intro z p
  obtain ⟨u,v⟩ := fixed_off e m z p
  exact ⟨u,f.off v⟩

lemma missing_core (g : Mend.Below s t) (e : t.rest = r.rest) (h : Missing t.X t.cuts) :
    Ahead (fixed r) s.X.core t.X := by
  obtain ⟨Γ,K,X⟩ := s
  obtain ⟨_,_,Y⟩ := t
  obtain ⟨rfl,rfl,z⟩ := g
  obtain ⟨p,b,M,l,w⟩ := h.ahead ((Mend.sub_keep _).trans z) X.core_lifts
  exact ⟨p,b,M,l.restrict (fun u _ => (fixed_iff e (Y.leaf u).live).symm),w⟩

lemma eager_run (k : Relation.ReflTransGen Eager s u) : Run s u :=
  Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Eager.step) _ _ k

lemma Block.active {p : V.ι → Bool} {x : ℕ} {d b : Bool} {P : Addr → Prop}
    (a : Block P U V p c b) (n : ¬ P c)
    (h : Γ c = some (conj (lit x d) (lit x (!d)))) (m : c ∈ K)
    (l : U.Lifts Set.univ) (hi : Ceiling ⟨Γ,K,V⟩ (count w.X))
    (step : Cut ⟨Γ,K,U⟩ c u) (k : Run u w) (f : Final w) (pos : 0 < count w.X) :
    ∀ q, Uses U c q := by
  obtain ⟨q,t⟩ := a.used h n
  have sub : Mend.Sub U V := by
    obtain ⟨e,_,v⟩ := a.image
    exact ⟨e,v⟩
  intro j
  by_contra no
  have off (z : Token U.ι) : (U.loc z).1 ≠ c := by
    intro d
    rcases side_or h (U.leaf z) d j with p|p
    · exact no ⟨z,p⟩
    · exact no (by simpa using Uses.other h l (q:=!j) ⟨z,p⟩)
  have := silent_step sub h off q t m hi step k f
  omega

/-- All the data of a lost resolution along a matched prefix. -/
def Loss (r : State) : Prop :=
  ∃ (Γ : ASeq) (K : Finset Addr) (U V : Linking Γ) (c : Addr) (x : ℕ) (d b : Bool)
    (h : Γ c = some (conj (lit x d) (lit x (!d)))) (p : V.ι → Bool) (u w : State),
    Matched r ⟨Γ,K,U⟩ ⟨Γ,K,V⟩ ∧ c ∈ K ∧ U.Lifts Set.univ ∧
    Block (fixed r) U V p c b ∧ (∀ q, Uses U c q) ∧
    u.Γ = Function.update Γ c none ∧ u.cuts = K.erase c ∧ (U.literal h b).Iso u.X ∧
    Relation.ReflTransGen Eager u w ∧ Final w ∧ 0 < count w.X ∧ Ceiling r (count w.X) ∧
    ¬ Ahead (fixed r) (U.literal h b).core (V.literal h b)

theorem carry_or_loss (o : r.Ok) (l : r.X.Lax) (g : Matched r s t)
    (a : Ahead (fixed r) s.X.core t.X) (f : s.X.Lifts Set.univ)
    (k : Together s t u v) (z : Relation.ReflTransGen Eager u w)
    (end_ : Final w) (pos : 0 < count w.X) (hi : Ceiling r (count w.X)) :
    Ahead (fixed r) u.X.core v.X ∨ Loss r := by
  obtain ⟨_,ctx,lax⟩ := g.sound o l
  have e := a.pre (core_self f).symm
  cases k with
  | orAnd m A B fr h out cuts iso =>
    left
    have b := e.reduceOr fr h (fixed_away ctx m fr)
    obtain ⟨Θ,J,Z⟩ := u
    cases out
    exact (b.pre iso.symm).keep _
  | andOr m A B fr h out cuts iso =>
    left
    have b := e.reduceAnd fr h (fixed_away ctx m fr)
    obtain ⟨Θ,J,Z⟩ := u
    cases out
    exact (b.pre iso.symm).keep _
  | @literal Γ K U V c y m x d b h out cuts iso =>
    by_cases p : Ahead (fixed r) (U.literal h b).core (V.literal h b)
    · left
      obtain ⟨Θ,J,Z⟩ := u
      cases out
      exact p.pre iso.core.symm
    right
    have n : ¬ fixed r c := fun e => (fixed_off ctx m c e).1 rfl
    obtain ⟨tag,a⟩ := block_of_loss h n b e lax p
    have active := a.active n h m f (hi.reduce g.late)
      (.literal x d b h out cuts iso) (eager_run z) end_ pos
    exact ⟨Γ,K,U,V,c,x,d,b,h,tag,u,w,g,m,f,a,active,out,cuts,iso,z,end_,pos,hi,p⟩

end PWS.LKStar.G12.Outer
