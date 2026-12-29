import ProofsWithoutSyntax.LKStarHughesHub

/-!
# Projection and Lemma 6.1

The projection to one conjunct deletes every couple with a token over the
other one. If the coupling has a nonempty hub, so has its projection.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)

variable {Γ Δ : ASeq} {A B : Formula} {c : Addr} {b s : Bool} {p q : Path} {a : Atom ℕ}
  {l m y : Loc}

/-! ## Peeling -/

/-- If every nonempty part of N has a bad member, then N can be removed one
bad member at a time. The rank records when. -/
lemma peel {ι : Type} [Finite ι] (bad : Set ι → ι → Prop) : ∀ (n : ℕ) (N : Set ι), N.ncard = n →
    (∀ J ⊆ N, J.Nonempty → ∃ i ∈ J, bad J i) →
    ∃ r : ι → ℕ, ∀ i ∈ N, bad {j | j ∈ N ∧ r i ≤ r j} i := by
  intro n
  induction n with
  | zero =>
    intro N h _
    rw [(Set.ncard_eq_zero).mp h]
    exact ⟨fun _ => 0,fun _ m => m.elim⟩
  | succ n ih =>
    intro N h all
    obtain ⟨i,m,k⟩ := all N subset_rfl (Set.nonempty_of_ncard_ne_zero (by omega))
    have card : (N \ {i}).ncard = n := by
      have := Set.ncard_sdiff_singleton_add_one m
      omega
    obtain ⟨r,good⟩ := ih _ card fun J s => all J (s.trans Set.sdiff_subset)
    refine ⟨fun j => if j = i then 0 else r j + 1,fun j mj => ?_⟩
    by_cases e : j = i
    · subst e
      convert k using 1
      ext t
      simp
    · convert good j ⟨mj,e⟩ using 1
      ext t
      by_cases f : t = i <;> simp [e,f]

namespace Linking

variable {X : Linking Γ} {K J : Set X.ι} {S : Set Loc} {φ : Loc → Loc}

/-- Skew lifting for the couples of K at the leaves in S alone. -/
def LiftsIn (X : Linking Γ) (S : Set Loc) (K : Set X.ι) : Prop :=
  ∀ ⦃u : Token X.ι⦄, u.1 ∈ K → ∀ ⦃y : Loc⦄, y ∈ S → (raw Γ).Adj (X.loc u) y →
    ∃ v, v.1 ∈ K ∧ X.C.Adj u v ∧ ¬ (raw Γ).Adj (X.loc v) y

/-- The graph part of Lemma 6.1. P and D are the leaves of the two
conjuncts of a conjunction. Some couples avoid D and lift away from it. -/
theorem escape [Nonempty X.ι] (h : X.Lifts Set.univ) {P D : Set Loc} (ne : P.Nonempty)
    (join : ∀ l ∈ P, ∀ m ∈ D, (raw Γ).Adj l m)
    (out : ∀ l, l ∈ P ∪ D → ∀ m, (raw Γ).Adj l m → m ∈ P ∪ D) :
    ∃ K : Set X.ι, K.Nonempty ∧ (∀ u, u.1 ∈ K → X.loc u ∉ D) ∧ X.LiftsIn Dᶜ K := by
  by_contra no
  push Not at no
  let N : Set X.ι := {i | ∀ s, X.loc (i,s) ∉ D}
  let bad (J : Set X.ι) (i : X.ι) := ∃ s y, y ∉ D ∧ (raw Γ).Adj (X.loc (i,s)) y ∧
    ∀ v : Token X.ι, v.1 ∈ J → X.C.Adj (i,s) v → (raw Γ).Adj (X.loc v) y
  obtain ⟨r,rank⟩ := peel bad _ N rfl fun J s ne => by
    have k := no J ne (fun u m => s m u.2)
    unfold LiftsIn at k
    push Not at k
    obtain ⟨u,m,y,d,e,f⟩ := k
    exact ⟨u.1,m,u.2,y,d,e,f⟩
  have pick (i : X.ι) : ∃ s, (i ∈ N → ∃ y, y ∉ D ∧ (raw Γ).Adj (X.loc (i,s)) y ∧
      ∀ v : Token X.ι, v.1 ∈ {j | j ∈ N ∧ r i ≤ r j} → X.C.Adj (i,s) v →
        (raw Γ).Adj (X.loc v) y) ∧ (i ∉ N → X.loc (i,s) ∈ D) := by
    by_cases m : i ∈ N
    · obtain ⟨s,k⟩ := rank i m
      exact ⟨s,fun _ => k,fun n => (n m).elim⟩
    · have k : ¬ ∀ s, X.loc (i,s) ∉ D := m
      push Not at k
      obtain ⟨s,k⟩ := k
      exact ⟨s,fun n => (m n).elim,fun _ => k⟩
  choose d low high using pick
  obtain ⟨Q,max,sel⟩ := choice_clique X.p4 X.col X.nice d
  have esc := clique_escapes X.p4 (raw_p4 Γ) (h:=X.loc)
    ⟨fun _ _ => X.hom,fun u y a => by
      obtain ⟨v,_,e⟩ := h (Set.mem_univ u.1) a
      exact ⟨v,e⟩⟩ max
  have token {u : Token X.ι} (m : u ∈ Q) : u = (u.1,d u.1) := Prod.ext rfl (sel u m)
  -- the clique has a token away from D
  obtain ⟨g,mg⟩ := ne
  obtain ⟨u,mu,nu⟩ := esc g
  have inN {u} (m : u ∈ Q) (n : X.loc u ∉ D) : u.1 ∈ N := by
    by_contra k
    have z := high u.1 k
    rw [← token m] at z
    exact n z
  have start : u.1 ∈ N := inN mu fun z => nu (join g mg _ z).symm
  obtain ⟨i,⟨mi,qi⟩,least⟩ := Set.exists_min_image {i | i ∈ N ∧ (i,d i) ∈ Q} r (Set.toFinite _)
    ⟨u.1,start,token mu ▸ mu⟩
  obtain ⟨y,ny,e,f⟩ := low i mi
  obtain ⟨v,mv,nv⟩ := esc y
  have dif : (i,d i) ≠ v := by rintro rfl; exact nv e
  have link : X.C.Adj (i,d i) v := by
    by_contra k
    exact (isClause_iff.mp max).1 qi mv ((SimpleGraph.compl_adj _ _ _).mpr ⟨dif,k⟩)
  by_cases z : X.loc v ∈ D
  · have a := X.hom link
    have w := out _ (.inr z) _ a.symm
    have t := out _ w _ e
    exact nv (join y (t.resolve_right ny) _ z).symm
  · have n := inN mv z
    have k : r v.1 < r i := by
      by_contra k
      exact nv (f v ⟨n,not_lt.mp k⟩ link)
    exact absurd (least v.1 ⟨n,token mv ▸ mv⟩) (not_le.mpr k)

end Linking

/-! ## Moving leaves -/

/-- φ carries the leaves of Γ in S to leaves of Δ, together with their
literals and exactly their neighbours in S. -/
structure Carry (Γ Δ : ASeq) (S : Set Loc) (φ : Loc → Loc) : Prop where
  leaf : ∀ {l a}, l ∈ S → Leaf Γ l a → Leaf Δ (φ l) a
  adj : ∀ {l m a b}, l ∈ S → m ∈ S → Leaf Γ l a → Leaf Γ m b →
    ((raw Δ).Adj (φ l) (φ m) ↔ (raw Γ).Adj l m)
  back : ∀ {l y a}, l ∈ S → Leaf Γ l a → (raw Δ).Adj (φ l) y →
    ∃ m ∈ S, (raw Γ).Adj l m ∧ φ m = y

namespace Linking

variable {X : Linking Γ} {K J : Set X.ι} {S : Set Loc} {φ : Loc → Loc}

/-- The couples of K, moved to another target. -/
def carry (X : Linking Γ) (K : Set X.ι) (h : Carry Γ Δ S φ) (k : ∀ u, u.1 ∈ K → X.loc u ∈ S) :
    Linking Δ where
  ι := K
  C := (X.keep K).C
  loc := φ ∘ (X.keep K).loc
  name := (X.keep K).name
  leaf := fun u => h.leaf (k _ u.1.property) ((X.keep K).leaf u)
  hom := fun {u v} e => (h.adj (k _ u.1.property) (k _ v.1.property) ((X.keep K).leaf u)
    ((X.keep K).leaf v)).mpr ((X.keep K).hom e)
  p4 := (X.keep K).p4
  col := (X.keep K).col
  nice := (X.keep K).nice

lemma carry_lifts {h : Carry Γ Δ S φ} {k : ∀ u, u.1 ∈ K → X.loc u ∈ S} {L : Set K} :
    (X.carry K h k).Lifts L ↔ X.LiftsIn S (Subtype.val '' L) := by
  constructor
  · rintro g ⟨_,s⟩ ⟨j,m,rfl⟩ y z a
    obtain ⟨b,t⟩ := (raw_leaf a).2
    obtain ⟨v,n,e,f⟩ := g (u:=(j,s)) m
      ((h.adj (k (j.val,s) j.property) z (X.leaf (j.val,s)) t).mpr a)
    exact ⟨(v.1.val,v.2),⟨v.1,n,rfl⟩,e,fun w => f
      ((h.adj (k (v.1.val,v.2) v.1.property) z (X.leaf (v.1.val,v.2)) t).mpr w)⟩
  · rintro g ⟨j,s⟩ m y a
    obtain ⟨x,z,w,rfl⟩ := h.back (k (j.val,s) j.property) (X.leaf (j.val,s)) a
    obtain ⟨b,t⟩ := (raw_leaf w).2
    obtain ⟨⟨_,v⟩,⟨i,n,rfl⟩,e,f⟩ := g (u:=(j.val,s)) ⟨j,m,rfl⟩ z w
    exact ⟨(i,v),n,e,fun r => f
      ((h.adj (k (i.val,v) i.property) z (X.leaf (i.val,v)) t).mp r)⟩

lemma carry_lax {h : Carry Γ Δ S φ} {k : ∀ u, u.1 ∈ K → X.loc u ∈ S} :
    (X.carry K h k).Lax ↔ ∃ J ⊆ K, J.Nonempty ∧ X.LiftsIn S J := by
  rw [lax_iff]
  constructor
  · rintro ⟨L,⟨i,m⟩,h⟩
    exact ⟨Subtype.val '' L,by rintro _ ⟨j,_,rfl⟩; exact j.property,⟨_,i,m,rfl⟩,carry_lifts.mp h⟩
  · rintro ⟨J,s,⟨i,m⟩,g⟩
    refine ⟨{j | j.val ∈ J},⟨⟨i,s m⟩,m⟩,carry_lifts.mpr ?_⟩
    convert g using 1
    ext j
    exact ⟨fun ⟨t,n,e⟩ => e ▸ n,fun n => ⟨⟨j,s n⟩,n,rfl⟩⟩

lemma liftsIn_univ : X.LiftsIn Set.univ K ↔ X.Lifts K :=
  ⟨fun h _ m _ a => h m (Set.mem_univ _) a,fun h _ m _ _ a => h m a⟩

/-- Moving all couples and all leaves preserves the hub. -/
lemma carry_hub {h : Carry Γ Δ Set.univ φ} {k : ∀ u, u.1 ∈ (Set.univ : Set X.ι) →
    X.loc u ∈ Set.univ} : (X.carry Set.univ h k).Lax ↔ X.Lax := by
  rw [carry_lax,lax_iff]
  constructor
  · rintro ⟨J,_,n,g⟩; exact ⟨J,n,liftsIn_univ.mp g⟩
  · rintro ⟨J,n,g⟩; exact ⟨J,Set.subset_univ _,n,liftsIn_univ.mpr g⟩

end Linking

/-! ## The two conjuncts -/

/-- The location lies below branch b of the root at c. -/
def Under (c : Addr) (b : Bool) (l : Loc) : Prop := l.1 = c ∧ ∃ p, l.2 = b :: p

/-- The projection forgets the first step below c. -/
def strip (c : Addr) (l : Loc) : Loc := if l.1 = c then (c,l.2.tail) else l

lemma spot_conj : Spot (conj A B) p a ↔ ∃ b q, p = b :: q ∧ Spot (cond b B A) q a := by
  constructor
  · intro h
    match p with
    | false :: q => exact ⟨false,q,rfl,h⟩
    | true :: q => exact ⟨true,q,rfl,h⟩
  · rintro ⟨_|_,q,rfl,h⟩ <;> exact h

lemma spot_disj : Spot (disj A B) p a ↔ ∃ b q, p = b :: q ∧ Spot (cond b B A) q a := by
  constructor
  · intro h
    match p with
    | false :: q => exact ⟨false,q,rfl,h⟩
    | true :: q => exact ⟨true,q,rfl,h⟩
  · rintro ⟨_|_,q,rfl,h⟩ <;> exact h

lemma cross_inside : Cross (conj A B) (b :: p) (b :: q) ↔ Cross (cond b B A) p q := by
  cases b <;> exact Iff.rfl

lemma cross_between (h : Spot (cond b B A) p a) {a'} (k : Spot (cond (!b) B A) q a') :
    Cross (conj A B) (b :: p) ((!b) :: q) := by
  cases b
  · exact ⟨⟨_,h⟩,_,k⟩
  · exact ⟨⟨_,h⟩,_,k⟩

lemma side_or (h : Γ c = some (conj A B)) (k : Leaf Γ l a) (e : l.1 = c) (b : Bool) :
    Under c b l ∨ Under c (!b) l := by
  obtain ⟨z,p⟩ := l
  obtain rfl : z = c := e
  obtain ⟨F,x,t⟩ := k
  cases Option.some.inj (h.symm.trans x)
  obtain ⟨s,q,e,_⟩ := spot_conj.mp t
  by_cases f : s = b
  · exact .inl ⟨rfl,q,f ▸ e⟩
  · exact .inr ⟨rfl,q,(show s = !b by cases s <;> cases b <;> simp_all) ▸ e⟩

/-- A leaf outside the deleted conjunct is either at another root or below b. -/
lemma strip_cases (h : Γ c = some (conj A B)) (k : Leaf Γ l a) (n : ¬ Under c (!b) l) :
    (l.1 ≠ c ∧ strip c l = l) ∨ ∃ p, l = (c,b :: p) ∧ strip c l = (c,p) ∧
      Spot (cond b B A) p a := by
  by_cases e : l.1 = c
  · obtain ⟨z,q⟩ := l
    obtain rfl : z = c := e
    obtain ⟨_,p,f⟩ := (side_or h k rfl b).resolve_right n
    obtain rfl : q = b :: p := f
    refine .inr ⟨p,rfl,by simp [strip],?_⟩
    obtain ⟨F,x,t⟩ := k
    cases Option.some.inj (h.symm.trans x)
    cases b <;> exact t
  · exact .inl ⟨e,by simp [strip,e]⟩

theorem project_carry (h : Γ c = some (conj A B)) (b : Bool) :
    Carry Γ (Function.update Γ c (some (cond b B A))) {l | ¬ Under c (!b) l} (strip c) := by
  have self : Function.update Γ c (some (cond b B A)) c = some (cond b B A) := by simp
  constructor
  · intro l a n k
    rcases strip_cases h k n with ⟨e,f⟩|⟨p,rfl,f,t⟩
    · rw [f]
      exact (leaf_congr (Function.update_of_ne e _ _)).mpr k
    · rw [f]
      exact ⟨_,self,t⟩
  · intro l m a a' n n' k k'
    rcases strip_cases h k n with ⟨e,f⟩|⟨p,rfl,f,t⟩ <;>
      rcases strip_cases h k' n' with ⟨e',f'⟩|⟨p',rfl,f',t'⟩ <;> rw [f,f']
    · exact raw_congr (Function.update_of_ne e _ _)
    · exact iff_of_false (fun r => e r.1) (fun r => e r.1)
    · exact iff_of_false (fun r => e' r.1.symm) (fun r => e' r.1.symm)
    · rw [raw_at (l:=(c,p)) self,raw_at (l:=(c,b :: p)) h]
      exact and_congr_right fun _ => cross_inside.symm
  · intro l y a n k r
    rcases strip_cases h k n with ⟨e,f⟩|⟨p,rfl,f,t⟩ <;> rw [f] at r
    · refine ⟨y,?_,(raw_congr (Function.update_of_ne e _ _)).mp r,?_⟩
      · exact fun z => e (r.1.trans z.1)
      · rw [strip,ite_eq_right (fun z => e (r.1.trans z))]
    · obtain ⟨z,q⟩ := y
      obtain rfl : c = z := r.1
      refine ⟨(c,b :: q),?_,(raw_at (l:=(c,b :: p)) h).mpr
        ⟨rfl,cross_inside.mpr ((raw_at (l:=(c,p)) self).mp r).2⟩,by simp [strip]⟩
      rintro ⟨_,_,e⟩
      cases b <;> cases e

namespace Linking

variable {X Y : Linking Γ}

/-- The couples with no token below branch b of the root at c. -/
def avoids (X : Linking Γ) (c : Addr) (b : Bool) : Set X.ι := {i | ∀ s, ¬ Under c b (X.loc (i,s))}

/-- Projection of a conjunction at c to its conjunct b. -/
def project (X : Linking Γ) (h : Γ c = some (conj A B)) (b : Bool) :
    Linking (Function.update Γ c (some (cond b B A))) :=
  X.carry (X.avoids c (!b)) (project_carry h b) (fun u m => m u.2)

/-- Lemma 6.1 for a coupling that lifts everywhere. -/
lemma project_lax_total [Nonempty X.ι] (l : X.Lifts Set.univ) (h : Γ c = some (conj A B))
    (b : Bool) : (X.project h b).Lax := by
  let part (b : Bool) : Set Loc := {l | Under c b l ∧ ∃ a, Leaf Γ l a}
  have two (x : Loc) (e : x.1 = c) (k : ∃ a, Leaf Γ x a) : x ∈ part b ∪ part (!b) := by
    obtain ⟨a,k⟩ := k
    exact (side_or h k e b).imp (fun u => ⟨u,_,k⟩) (fun u => ⟨u,_,k⟩)
  obtain ⟨K,ne,off,g⟩ := X.escape l (P:=part b) (D:=part (!b)) (by
      obtain ⟨p,a,t⟩ := spot_exists (cond b B A)
      exact ⟨(c,b :: p),⟨rfl,p,rfl⟩,a,_,h,spot_conj.mpr ⟨b,p,rfl,t⟩⟩)
    (by
      rintro ⟨_,_⟩ ⟨⟨rfl,p,e⟩,a,F,x,t⟩ ⟨_,_⟩ ⟨⟨rfl,q,f⟩,a',F',x',t'⟩
      cases Option.some.inj (h.symm.trans x)
      cases Option.some.inj (h.symm.trans x')
      dsimp only at e f t t'
      subst e f
      exact (raw_at (l:=(_,b :: p)) h).mpr ⟨rfl,cross_between
        (by cases b <;> exact t) (by cases b <;> exact t')⟩)
    (by
      rintro x m y r
      have e : x.1 = c := m.elim (fun m => m.1.1) (fun m => m.1.1)
      exact two y (r.1.symm.trans e) (raw_leaf r).2)
  refine carry_lax.mpr ⟨K,fun i m s u => off (i,s) m ⟨u,_,X.leaf _⟩,ne,?_⟩
  intro u m y z r
  exact g m (fun k => z k.1) r

/-- Projecting first and deleting couples afterwards commute. -/
lemma project_keep {K : Set X.ι} (h : Γ c = some (conj A B)) (b : Bool)
    (l : ((X.keep K).project h b).Lax) : (X.project h b).Lax := by
  obtain ⟨J,s,ne,g⟩ := carry_lax.mp l
  refine carry_lax.mpr ⟨Subtype.val '' J,?_,ne.image _,?_⟩
  · rintro _ ⟨j,m,rfl⟩ t
    exact s m t
  · rintro ⟨_,t⟩ ⟨j,m,rfl⟩ y z r
    obtain ⟨v,n,e,f⟩ := g (u:=(j,t)) m z r
    exact ⟨(v.1.val,v.2),⟨v.1,n,rfl⟩,e,f⟩

/-- Hughes's Lemma 6.1. A lax combinatorial proof projects to a lax one. -/
theorem project_lax (l : X.Lax) (h : Γ c = some (conj A B)) (b : Bool) :
    (X.project h b).Lax :=
  haveI : Nonempty X.core.ι := l.to_subtype
  project_keep (K:=X.hub) h b (project_lax_total X.core_lifts h b)

end Linking

end PWS.LKStar.Hughes
