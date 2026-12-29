import ProofsWithoutSyntax.LKStarHughesTiming

/-!
# Two disjoint images through a cut

A bit on the target couples distinguishes the two embeddings. For a literal
cut the base inherits its bit and each copy takes the bit of its host.
The induced embeddings preserve all edges internally. There is no constraint
on edges between the images, even after a new conjunction has been planted.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Θ Ω : ASeq} {A B D E : Formula} {c i j z w : Addr} {x : ℕ} {s b : Bool}
  {X X' : Linking Γ} {Y Y' : Linking Δ} {Z : Linking Θ}

/-- An induced embedding with a specified bit on the image. -/
def Tagged (X : Linking Γ) (Y : Linking Δ) (p : Y.ι → Bool) (b : Bool) : Prop :=
  ∃ e : X.ι → Y.ι, (∀ k, p (e k) = b) ∧ Function.Injective e ∧
    (∀ u v, X.C.Adj u v ↔ Y.C.Adj (e u.1,u.2) (e v.1,v.2)) ∧
      ∀ u, Y.loc (e u.1,u.2) = X.loc u

/-- Two induced embeddings with disjoint sets of couples. -/
def Two (X : Linking Γ) (Y : Linking Δ) (Z : Linking Θ) : Prop :=
  ∃ p, Tagged X Z p false ∧ Tagged Y Z p true

lemma Tagged.pre {p : Z.ι → Bool} (h : Tagged Y Z p b) (g : X.Iso Y) : Tagged X Z p b := by
  obtain ⟨e,t,i,a,l⟩ := h
  obtain ⟨f,u,v⟩ := g
  exact ⟨e ∘ f,fun k => t _,i.comp f.injective,fun _ _ => (u _ _).trans (a _ _),
    fun _ => (l _).trans (v _)⟩

lemma Tagged.project {p : X'.ι → Bool} (g : Tagged X X' p b) (h : Γ c = some (conj A B))
    (q : Bool) : Tagged (X.project h q) (X'.project h q) (fun k => p k.val) b := by
  obtain ⟨e,t,i,a,l⟩ := g
  have ok (k : (X.project h q).ι) : e k.val ∈ X'.avoids c (!q) := by
    intro d
    rw [l (k.val,d)]
    exact k.property d
  exact ⟨fun k => ⟨e k.val,ok k⟩,fun k => t _,fun _ _ h => Subtype.ext (i (congrArg Subtype.val h)),
    fun u v => a (u.1.val,u.2) (v.1.val,v.2),fun u => congrArg (strip c) (l (u.1.val,u.2))⟩

lemma Tagged.opened {p : X'.ι → Bool} (g : Tagged X X' p b) (f : Fresh Γ c)
    (h : Γ c = some (conj A B)) (q : Bool) (k : cond q B A = disj D E) :
    Tagged (X.opened f h q k) (X'.opened f h q k) (fun j => p j.val.val) b := by
  obtain ⟨e,t,i,a,l⟩ := g.project h q
  exact ⟨fun j => ⟨e j.val,trivial⟩,fun j => t _,fun _ _ h => Subtype.ext (i (congrArg Subtype.val h)),
    fun u v => a (u.1.val,u.2) (v.1.val,v.2),fun u => congrArg (unpar c) (l (u.1.val,u.2))⟩

lemma Tagged.conjoin {p : X'.ι → Bool} {r : Y'.ι → Bool}
    (h : Tagged X X' p b) (k : Tagged Y Y' r b)
    (f : Plant Γ Θ c z false A B) (g : Plant Δ Θ w z true A B) :
    Tagged (X.conjoin Y f g) (X'.conjoin Y' f g) (Sum.elim p r) b := by
  obtain ⟨e,t,i,a,b⟩ := h
  obtain ⟨e',t',i',a',b'⟩ := k
  refine ⟨Sum.map e e',?_,i.sumMap i',?_,?_⟩
  · exact Sum.rec t t'
  · rintro ⟨u|u,s⟩ ⟨v|v,t⟩
    · exact a (u,s) (v,t)
    · refine and_congr ?_ ?_
      · change (X.loc (u,s)).1 = _ ↔ (X'.loc (e u,s)).1 = _
        rw [b (u,s)]
      · change (Y.loc (v,t)).1 = _ ↔ (Y'.loc (e' v,t)).1 = _
        rw [b' (v,t)]
    · refine and_congr ?_ ?_
      · change (X.loc (v,t)).1 = _ ↔ (X'.loc (e v,t)).1 = _
        rw [b (v,t)]
      · change (Y.loc (u,s)).1 = _ ↔ (Y'.loc (e' u,s)).1 = _
        rw [b' (u,s)]
    · exact a' (u,s) (v,t)
  · rintro ⟨u|u,s⟩
    · exact congrArg (plant c z false) (b (u,s))
    · exact congrArg (plant w z true) (b' (u,s))

lemma Tagged.insert_with (op : Bool → Bool → Bool) (same : op b b = b) {p : X'.ι → Bool} {r : Y'.ι → Bool}
    (g : Tagged X X' p b) (k : Tagged Y Y' r b) (f : Facing Γ Δ Ω i j x s) :
    Tagged (X.insert Y f) (X'.insert Y' f)
      (Sum.elim (fun v => p v.val) (fun v => op (p v.1.val) (r v.2))) b := by
  obtain ⟨e,t,n,a,l⟩ := g
  obtain ⟨e',t',n',a',l'⟩ := k
  have hit (k : X.ι) : k ∈ X.hits i s ↔ e k ∈ X'.hits i s := by
    change (X.loc (k,s)).1 = i ↔ (X'.loc (e k,s)).1 = i
    rw [l (k,s)]
  let m : Slots X Y (X.hits i s) → Slots X' Y' (X'.hits i s) :=
    Sum.map (fun k => ⟨e k.val,fun h => k.property ((hit _).mpr h)⟩)
      (Prod.map (fun k => ⟨e k.val,(hit _).mp k.property⟩) e')
  let φ : Token X.ι ⊕ X.hits i s × Token Y.ι → Token X'.ι ⊕ X'.hits i s × Token Y'.ι :=
    Sum.map (fun u => (e u.1,u.2))
      (Prod.map (fun k => ⟨e k.val,(hit _).mp k.property⟩) fun v => (e' v.1,v.2))
  have o (u : Token (Slots X Y (X.hits i s))) :
      origin Y' (X'.hits i s) j (m u.1,u.2) = φ (origin Y (X.hits i s) j u) := by
    rcases u with ⟨k|⟨k,v⟩,b⟩
    · rfl
    · by_cases h : (Y.loc (v,b)).1 = j
      · have h' : (Y'.loc (e' v,b)).1 = j := by rw [l' (v,b)]; exact h
        exact (origin_moved (v:=(e' v,b)) _ h').trans
          (congrArg φ (origin_moved (v:=(v,b)) k h)).symm
      · have h' : (Y'.loc (e' v,b)).1 ≠ j := by rw [l' (v,b)]; exact h
        exact (origin_kept (v:=(e' v,b)) _ h').trans
          (congrArg φ (origin_kept (v:=(v,b)) k h)).symm
  have edge (u v) : (sheet X Y (X.hits i s)).Adj u v ↔
      (sheet X' Y' (X'.hits i s)).Adj (φ u) (φ v) := by
    rcases u with u|⟨k,u⟩ <;> rcases v with v|⟨k',v⟩
    · exact a u v
    · exact Iff.rfl
    · exact Iff.rfl
    · refine and_congr ?_ (a' u v)
      change k = k' ↔ _
      exact ⟨fun h => h ▸ rfl,fun h => Subtype.ext (n (congrArg Subtype.val h))⟩
  refine ⟨m,?_,?_,fun u v => ?_,fun u => ?_⟩
  · rintro (v|⟨v,w⟩)
    · exact t v.val
    · change op (p (e v.val)) (r (e' w)) = b
      rw [t,t',same]
  · refine Function.Injective.sumMap (fun _ _ q => Subtype.ext (n (congrArg Subtype.val q)))
      (Function.Injective.prodMap (fun _ _ q => Subtype.ext (n (congrArg Subtype.val q))) n')
  · exact (edge (origin Y (X.hits i s) j u) (origin Y (X.hits i s) j v)).trans
      (iff_of_eq (congrArg₂ (sheet X' Y' (X'.hits i s)).Adj (o u).symm (o v).symm))
  · refine (congrArg (Sum.elim X'.loc fun q : X'.hits i s × Token Y'.ι => Y'.loc q.2) (o u)).trans ?_
    change _ = Sum.elim X.loc (fun q : X.hits i s × Token Y.ι => Y.loc q.2) (origin Y (X.hits i s) j u)
    generalize origin Y (X.hits i s) j u = w
    rcases w with w|q
    · exact l w
    · exact l' q.2

lemma Tagged.insert {p : X'.ι → Bool} {r : Y'.ι → Bool}
    (g : Tagged X X' p b) (k : Tagged Y Y' r b) (f : Facing Γ Δ Ω i j x s) :
    Tagged (X.insert Y f) (X'.insert Y' f)
      (Sum.elim (fun v => p v.val) (fun v => p v.1.val)) b :=
  g.insert_with (fun a _ => a) rfl k f

variable {U V W : Linking Γ}

lemma Two.pre (g : Two U V W) (e : Y.Iso U) : Two Y V W := by
  obtain ⟨p,h,k⟩ := g
  exact ⟨p,h.pre e,k⟩

lemma Two.reduceOr (g : Two U V W) (f : Fresh Γ c)
    (h : Γ c = some (conj (disj A B) (conj D E))) :
    Two (U.reduceOr f h) (V.reduceOr f h) (W.reduceOr f h) := by
  obtain ⟨p,a,b⟩ := g
  unfold Linking.reduceOr
  exact ⟨_,((a.opened f h false rfl).conjoin ((a.project h true).project _ false) _ _).conjoin
    ((a.project h true).project _ true) _ _,
    ((b.opened f h false rfl).conjoin ((b.project h true).project _ false) _ _).conjoin
    ((b.project h true).project _ true) _ _⟩

lemma Two.reduceAnd (g : Two U V W) (f : Fresh Γ c)
    (h : Γ c = some (conj (conj A B) (disj D E))) :
    Two (U.reduceAnd f h) (V.reduceAnd f h) (W.reduceAnd f h) := by
  obtain ⟨p,a,b⟩ := g
  unfold Linking.reduceAnd
  exact ⟨_,((a.project h false).project _ true).conjoin
    (((a.project h false).project _ false).conjoin (a.opened f h true rfl) _ _) _ _,
    ((b.project h false).project _ true).conjoin
    (((b.project h false).project _ false).conjoin (b.opened f h true rfl) _ _) _ _⟩

lemma Two.literal (g : Two U V W)
    (h : Γ c = some (conj (lit x s) (lit x (!s)))) (q : Bool) :
    Two (U.literal h q) (V.literal h q) (W.literal h q) := by
  obtain ⟨p,a,b⟩ := g
  cases q
  · exact ⟨_,(a.project h false).insert (a.project h true) facing_first,
      (b.project h false).insert (b.project h true) facing_first⟩
  · exact ⟨_,(a.project h true).insert (a.project h false) facing_second,
      (b.project h true).insert (b.project h false) facing_second⟩

/-- A common choice of the pending root and orientation for both embeddings. -/
def Pair (r s t : State) : Prop :=
  r.Γ = t.Γ ∧ s.Γ = t.Γ ∧ r.cuts = t.cuts ∧ s.cuts = t.cuts ∧ Two r.X s.X t.X

theorem Pair.cut {r s t r' : State} (g : Pair r s t) (a : Cut r c r') :
    ∃ s' t', Cut s c s' ∧ Cut t c t' ∧ Pair r' s' t' := by
  obtain ⟨_,_,U⟩ := r
  obtain ⟨_,_,V⟩ := s
  obtain ⟨Γ,K,W⟩ := t
  obtain ⟨Θ,K',U'⟩ := r'
  obtain ⟨rfl,rfl,rfl,rfl,g⟩ := g
  cases a with
  | orAnd A B f h out cuts iso =>
    cases out
    exact ⟨⟨_,K',V.reduceOr f h⟩,⟨_,K',W.reduceOr f h⟩,
      .orAnd A B f h rfl cuts (.refl _),.orAnd A B f h rfl cuts (.refl _),
      rfl,rfl,rfl,rfl,(g.reduceOr f h).pre iso.symm⟩
  | andOr A B f h out cuts iso =>
    cases out
    exact ⟨⟨_,K',V.reduceAnd f h⟩,⟨_,K',W.reduceAnd f h⟩,
      .andOr A B f h rfl cuts (.refl _),.andOr A B f h rfl cuts (.refl _),
      rfl,rfl,rfl,rfl,(g.reduceAnd f h).pre iso.symm⟩
  | literal x b q h out cuts iso =>
    cases out
    exact ⟨⟨_,K',V.literal h q⟩,⟨_,K',W.literal h q⟩,
      .literal x b q h rfl cuts (.refl _),.literal x b q h rfl cuts (.refl _),
      rfl,rfl,rfl,rfl,(g.literal h q).pre iso.symm⟩

end PWS.LKStar.G12.Outer
