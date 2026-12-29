import ProofsWithoutSyntax.LKStarG11CutNeeded

/-!
# Cuts without a loop

Let one side of the cut be a conjunction of literals, each used once, and suppose that no
two of them hang together outside the cut. Then every link of that input belongs to exactly
one of the literals. If the hub is taken before every step, the two projections of a
compound step and the host and the copies of a literal step have no link in common.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)
open Ports (flip)
open Linking

variable {Γ Δ Θ Ω : ASeq} {c d : Addr} {p q r : Path} {s t o : Bool} {A B : Formula}
  {S S' : State} {E : Linking Θ}

lemma near_symm {k l : E.ι} (h : Hangs E c k l) : Hangs E c l k := by
  obtain ⟨a,b,n,e⟩ := h
  exact ⟨b,a,by rw [← (E.hom e).1]; exact n,e.symm⟩

lemma hang_symm {k l : E.ι} (h : Relation.ReflTransGen (Hangs E c) k l) :
    Relation.ReflTransGen (Hangs E c) l k := by
  induction h with
  | refl => exact .refl
  | tail _ n ih => exact .head (near_symm n) ih

/-- The links of T lift at every end outside the root c. -/
def Linking.Aside (X : Linking Γ) (c : Addr) (T : Set X.ι) : Prop :=
  ∀ u : Token X.ι, u.1 ∈ T → (X.loc u).1 ≠ c → ∀ y, (raw Γ).Adj (X.loc u) y →
    ∃ v, v.1 ∈ T ∧ X.C.Adj u v ∧ ¬ (raw Γ).Adj (X.loc v) y

/-- D contains the links of the input with the conjunction, on the side s of the cut c. -/
structure Tidy (E : Linking Θ) (c : Addr) (A : Formula) (s : Bool) (D : Set E.ι) : Prop where
  root : Θ c = some (conj A A.dual)
  side : ∀ {k l}, Hangs E c k l → (k ∈ D ↔ l ∈ D)
  inside : ∀ {u p}, E.loc u = (c,s :: p) → u.1 ∈ D
  outside : ∀ {u p}, E.loc u = (c,(!s) :: p) → u.1 ∉ D
  free : ∀ {p r}, ¬ Cross (conj A A.dual) ((!s) :: p) ((!s) :: r)
  full : ∀ {u v p r}, E.loc u = (c,s :: p) → E.loc v = (c,s :: r) → u ≠ v → E.C.Adj u v
  all : ∀ {b p a}, Spot (conj A A.dual) (b :: p) a → ∃ u, E.loc u = (c,b :: p)
  one : ∀ {u v l}, l.1 = c → E.loc u = l → E.loc v = l → u = v
  lifts : E.Aside c D
  low : ∀ T : Set E.ι, T ⊆ D → T.Nonempty → E.Aside c T →
    (∀ u p, E.loc u = (c,s :: p) → u.1 ∈ T) ∨ (∀ u p, E.loc u = (c,s :: p) → u.1 ∉ T) → D ⊆ T
  high : ∀ T : Set E.ι, T ⊆ Dᶜ → T.Nonempty → E.Aside c T → Dᶜ ⊆ T
  loop : ¬ Loop E c

/-- The link k hangs together with the literal p of the conjunction. -/
def Hits (E : Linking Θ) (c : Addr) (s : Bool) (p : Path) (k : E.ι) : Prop :=
  ∃ v, E.loc v = (c,s :: p) ∧ Relation.ReflTransGen (Hangs E c) k v.1

lemma Hits.near {k l : E.ι} (h : Hits E c s p k) (n : Hangs E c k l) : Hits E c s p l :=
  let ⟨v,e,r⟩ := h
  ⟨v,e,.head (near_symm n) r⟩

namespace Tidy

variable {D : Set E.ι}

lemma unique (C : Tidy E c A s D) {k : E.ι} (h : Hits E c s p k) (h' : Hits E c s r k) :
    p = r := by
  obtain ⟨u,hu,a⟩ := h
  obtain ⟨v,hv,b⟩ := h'
  by_contra n
  refine C.loop ⟨u,v,s,p,r,hu,hv,C.full hu hv ?_,(hang_symm a).trans b⟩
  rintro rfl
  rw [hu] at hv
  exact n (List.cons.inj (Prod.mk.inj hv).2).2

lemma hits_side (C : Tidy E c A s D) {k : E.ι} (h : Hits E c s p k) : k ∈ D := by
  obtain ⟨v,e,r⟩ := h
  have this := C.inside e
  have key {l m} (r : Relation.ReflTransGen (Hangs E c) l m) (h : l ∈ D) : m ∈ D := by
    induction r with
    | refl => exact h
    | tail _ n ih => exact (C.side n).mp ih
  exact key (hang_symm r) this

/-- There is a literal on the side b. -/
lemma exists_port (C : Tidy E c A s D) (b : Bool) : ∃ u p, E.loc u = (c,b :: p) := by
  have : ∃ p a, Spot (conj A A.dual) (b :: p) a := by
    cases b
    · exact spot_exists A
    · exact spot_exists A.dual
  obtain ⟨p,a,h⟩ := this
  obtain ⟨u,e⟩ := C.all h
  exact ⟨u,p,e⟩

/-- No part of the input avoids the conjunction. -/
lemma no_part (C : Tidy E c A s D) {T : Set E.ι} (sub : T ⊆ D) (n : T.Nonempty)
    (lift : E.Aside c T) (no : ∀ u p, E.loc u = (c,s :: p) → u.1 ∉ T) : False := by
  obtain ⟨u,p,e⟩ := C.exists_port s
  exact no u p e (C.low T sub n lift (.inr no) (C.inside e))

/-- Every link of the input belongs to a literal. -/
lemma hits (C : Tidy E c A s D) {k : E.ι} (m : k ∈ D) : ∃ p, Hits E c s p k := by
  by_contra n
  push Not at n
  have closed {l} (h : Relation.ReflTransGen (Hangs E c) k l) : l ∈ D := by
    induction h with
    | refl => exact m
    | tail _ n ih => exact (C.side n).mp ih
  refine C.no_part (T:={l | Relation.ReflTransGen (Hangs E c) k l}) (fun l h => closed h)
    ⟨k,.refl⟩ ?_ fun u p e h => n p ⟨u,e,h⟩
  intro u h o y a
  obtain ⟨v,-,e,f⟩ := C.lifts u (closed h) o y a
  exact ⟨v,h.tail ⟨u.2,v.2,o,e⟩,e,f⟩

end Tidy

/-! ## Parts of a coupling that lift outside one cut -/

/-- The formulas outside the cuts are those of the first coupling. -/
def Ground (Θ : ASeq) (S : State) : Prop := ∀ z, z ∉ S.cuts → S.Γ z ≠ none → S.Γ z = Θ z

lemma cross_sides {b : Bool} {a a' : Atom ℕ} (h : Spot (conj A B) (b :: p) a)
    (k : Spot (conj A B) ((!b) :: r) a') : Cross (conj A B) (b :: p) ((!b) :: r) := by
  cases b <;> exact ⟨⟨_,h⟩,_,k⟩

section Zone

variable {D : Set E.ι} {g : Token S.X.ι → Token E.ι} {seg : S.X.ι → Set E.ι} {M : Set S.X.ι}

/-- The links of E with the property P in the part M. -/
def Through (P : E.ι → Prop) (M : Set S.X.ι) (seg : S.X.ι → Set E.ι) : Set E.ι :=
  {x | P x ∧ ∃ k ∈ M, x ∈ seg k}

/-- The links of E in a part that lifts outside d lift outside the cut. -/
lemma zone_aside (T : E.Trace c S.X S.cuts g seg) (G : Ground Θ S)
    (off : ∀ u : Token S.X.ι, u.1 ∈ M → (S.X.loc u).1 ∉ S.cuts → ∀ y,
      (raw S.Γ).Adj (S.X.loc u) y → ∃ v, v.1 ∈ M ∧ S.X.C.Adj u v ∧ ¬ (raw S.Γ).Adj (S.X.loc v) y)
    {P : E.ι → Prop}
    (near : ∀ {k l}, Hangs E c k l → P k → P l) :
    E.Aside c (Through P M seg) := by
  rintro ⟨x,b⟩ ⟨hP,k,hk,hx⟩ o y a
  rcases T.ends k x hx b with ⟨r,e⟩|⟨s,p,e,_⟩
  swap
  · exact (o (congrArg Prod.fst e)).elim
  have n : (S.X.loc (k,r)).1 ∉ S.cuts := T.ctx_iff.mpr (by rw [e]; exact o)
  have l : S.X.loc (k,r) = E.loc (x,b) := by rw [(T.ctx _ n).2,e]
  have same (w : Token S.X.ι) (n : (S.X.loc w).1 ∉ S.cuts) :
      (raw S.Γ).Adj (S.X.loc w) y ↔ (raw Θ).Adj (S.X.loc w) y :=
    raw_congr (G _ n (S.X.leaf w).live)
  obtain ⟨v,hv,e',f⟩ := off (k,r) hk n y ((same _ n).mpr (l ▸ a))
  have n' : (S.X.loc v).1 ∉ S.cuts := by rw [← (S.X.hom e').1]; exact n
  have a' := T.adj _ _ n e'
  rw [e] at a'
  refine ⟨g v,⟨near ⟨b,_,o,a'⟩ hP,v.1,hv,T.own v⟩,a',?_⟩
  rw [← (T.ctx v n').2]
  exact fun h => f ((same v n').mpr h)

/-- A part without an end at the literal p has no link that belongs to p. -/
lemma zone_avoids (C : Tidy E c A s D) (T : E.Trace c S.X S.cuts g seg) (G : Ground Θ S)
    (ok : S.Ok) (m : place c q ∈ S.cuts) (off : S.X.Aside (place c q) M) {p' : Path}
    (no : ∀ u : Token S.X.ι, u.1 ∈ M → S.X.loc u ≠ (place c q,s :: p')) :
    ∀ k ∈ M, ∀ x ∈ seg k, ¬ Hits E c s (q ++ p') x := by
  intro k hk x hx h
  refine C.no_part (T:=Through (Hits E c s (q ++ p')) M seg) (fun x h => C.hits_side h.1) ⟨x,h,k,hk,hx⟩
    (zone_aside T G (fun u hu n => off u hu fun e => n (e ▸ m)) fun n h => Hits.near h n) ?_
  rintro ⟨u,b⟩ p e ⟨h,k,hk,hx⟩
  obtain rfl := C.unique h ⟨_,e,.refl⟩
  rcases T.ends k u hx b with ⟨r,e'⟩|⟨s',p,e',n,_⟩
  · have at_ : (S.X.loc (k,r)).1 ∈ S.cuts := by
      by_contra n
      exact (T.ctx _ n).1 (by rw [e',e])
    obtain ⟨q',s',p₁,i,j⟩ := T.cut _ at_
    rw [e',e] at j
    obtain ⟨rfl,j₂⟩ := List.cons.inj (Prod.mk.inj j).2
    rw [i] at at_
    obtain rfl := prefix_pending ok m at_ (List.prefix_append q p') (j₂ ▸ List.prefix_append _ _)
    obtain rfl := List.append_cancel_left j₂
    exact no _ hk i
  · rw [e] at e'
    obtain ⟨-,rfl⟩ := List.cons.inj (Prod.mk.inj e').2
    exact n q (List.prefix_append _ _) m

/-- A part without an end on the other side of the cut consists of links that belong to the
literals at its ends. -/
lemma zone_inside (C : Tidy E c A s D) (T : E.Trace c S.X S.cuts g seg) (G : Ground Θ S)
    (ok : S.Ok) (H : Shape c A S) (m : place c q ∈ S.cuts) (off : S.X.Aside (place c q) M)
    (no : ∀ u : Token S.X.ι, u.1 ∈ M → ∀ p', S.X.loc u ≠ (place c q,(!s) :: p')) :
    ∀ k ∈ M, ∀ x ∈ seg k, ∃ p', Hits E c s (q ++ p') x ∧
      ∃ u : Token S.X.ι, u.1 ∈ M ∧ S.X.loc u = (place c q,s :: p') := by
  have away : ∀ z ∉ S.cuts, z ≠ place c q := fun z n e => n (e ▸ m)
  -- no link of the other input
  have in_D : ∀ k ∈ M, ∀ x ∈ seg k, x ∈ D := by
    intro k hk x hx
    by_contra n
    have sub := C.high (Through (fun x => x ∉ D) M seg) (fun x h => h.1) ⟨x,n,k,hk,hx⟩
      (zone_aside T G (fun u hu n => off u hu (away _ n)) (P:=fun x => x ∉ D) fun n h => fun i => h ((C.side n).mpr i))
    obtain ⟨q₁,B,hq,hB,-,hs⟩ := H _ m
    obtain rfl := place_inj hq
    obtain ⟨p',a,i⟩ : ∃ p a, Spot (conj B B.dual) ((!s) :: p) a := by
      cases s
      · exact spot_exists B.dual
      · exact spot_exists B
    obtain ⟨⟨u,b⟩,e⟩ := C.all ((hs _ _ _).mpr i)
    obtain ⟨-,k,hk,hx⟩ := sub (C.outside e)
    rcases T.ends k u hx b with ⟨r,e'⟩|⟨s',p,e',n,_⟩
    · have at_ : (S.X.loc (k,r)).1 ∈ S.cuts := by
        by_contra n
        exact (T.ctx _ n).1 (by rw [e',e])
      obtain ⟨q',s',p₁,i,j⟩ := T.cut _ at_
      rw [e',e] at j
      obtain ⟨rfl,j₂⟩ := List.cons.inj (Prod.mk.inj j).2
      rw [i] at at_
      obtain rfl := prefix_pending ok m at_ (List.prefix_append q p')
        (j₂ ▸ List.prefix_append _ _)
      exact no _ hk _ i
    · rw [e] at e'
      obtain ⟨-,rfl⟩ := List.cons.inj (Prod.mk.inj e').2
      exact n q (List.prefix_append _ _) m
  -- all ends at cuts are at this one
  have here : ∀ u : Token S.X.ι, u.1 ∈ M → (S.X.loc u).1 ∈ S.cuts →
      ∃ p', S.X.loc u = (place c q,s :: p') := by
    intro u hu at_
    obtain ⟨q',s',p',i,j⟩ := T.cut u at_
    have side : s' = s := by
      by_contra n
      obtain rfl : s' = !s := by cases s' <;> cases s <;> simp_all
      exact C.outside j (in_D _ hu _ (T.own u))
    subst side
    by_cases e : place c q' = place c q
    · exact ⟨p',by rw [i,e]⟩
    · refine (?_ : False).elim
      rw [i] at at_
      obtain ⟨-,B,-,hB,-⟩ := H _ at_
      obtain ⟨z,l,hz⟩ : ∃ p a, Spot (conj B B.dual) ((!s') :: p) a := by
        cases s'
        · exact spot_exists B.dual
        · exact spot_exists B
      have hB : S.Γ (place c q') = some (conj B B.dual) := hB
      have cross {w : Token S.X.ι} {r} (i : S.X.loc w = (place c q',s' :: r)) :
          (raw S.Γ).Adj (S.X.loc w) (place c q',(!s') :: z) := by
        obtain ⟨x,h,b⟩ := (S.X.leaf w).at_root (i:=place c q') hB (congrArg Prod.fst i)
        rw [i] at h ⊢
        obtain rfl := (Prod.mk.inj h).2
        exact (raw_at (l:=(place c q',s' :: r)) hB).mpr ⟨rfl,cross_sides b hz⟩
      obtain ⟨v,hv,a,f⟩ := off u hu (by rw [i]; exact e) _ (cross i)
      have root := (S.X.hom a).1
      rw [i] at root
      obtain ⟨q₂,s₂,p₂,i₂,j₂⟩ := T.cut v (by rw [← root]; exact at_)
      have side : s₂ = s' := by
        by_contra n
        obtain rfl : s₂ = !s' := by cases s₂ <;> cases s' <;> simp_all
        exact C.outside j₂ (in_D _ hv _ (T.own v))
      subst side
      obtain rfl := place_inj (root.trans (congrArg Prod.fst i₂))
      exact f (cross i₂)
  intro k hk x hx
  obtain ⟨p,h⟩ := C.hits (in_D k hk x hx)
  by_contra n
  refine C.no_part (T:=Through (Hits E c s p) M seg) (fun x h => C.hits_side h.1) ⟨x,h,k,hk,hx⟩
    (zone_aside T G (fun u hu n => off u hu (away _ n)) fun n h => Hits.near h n) ?_
  rintro ⟨u,b⟩ p₁ e ⟨h',k,hk,hx⟩
  obtain rfl := C.unique h' ⟨_,e,.refl⟩
  rcases T.ends k u hx b with ⟨r,e'⟩|⟨s',p₂,e',-,y,f,hy⟩
  · have at_ : (S.X.loc (k,r)).1 ∈ S.cuts := by
      by_contra n
      exact (T.ctx _ n).1 (by rw [e',e])
    obtain ⟨p',i⟩ := here (k,r) hk at_
    obtain ⟨q',s',p₂,i',j⟩ := T.cut _ at_
    rw [i] at i'
    obtain ⟨a,b⟩ := Prod.mk.inj i'
    obtain ⟨-,rfl⟩ := List.cons.inj b
    obtain rfl := place_inj a
    rw [e',e] at j
    obtain ⟨-,rfl⟩ := List.cons.inj (Prod.mk.inj j).2
    exact n ⟨p',h,_,hk,i⟩
  · rw [e] at e'
    obtain ⟨rfl,rfl⟩ := List.cons.inj (Prod.mk.inj e').2
    exact C.outside f (in_D k hk _ hy)

end Zone

end PWS.LKStar.Hughes
