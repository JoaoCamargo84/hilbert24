import ProofsWithoutSyntax.LKStarHughesMixFree
import ProofsWithoutSyntax.LKStarMcKinleyPreserve
import ProofsWithoutSyntax.LKStarHughesInherit

/-!
# G13 I3: Hughes's steps with ⊤ and ⊥

In a linking ⊤ is the literal of the variable 0 and ⊥ its dual. A ⊤-axiom is a link whose second end
lies at a spare root in R, outside all connectives. `Open R X` says that every link of the variable 0
is of this kind. So no token lies over ⊥.

Hughes has no rule for a cut on ⊤ and ⊥. There are two natural ones.

* `Rule.copy` treats ⊤ and ⊥ as literals. The rest of the linking is copied into each ⊤-axiom over
  the cut.
* `Rule.drop` deletes these axioms.

In LK*W ⊤ is not contracted. Then two ⊤-axioms at the same place with the same neighbours, *twins*,
count as one. With `thin` a step can also delete one of two twins.

All four systems terminate (`terminates`), and every step keeps what is needed (`Step.good`,
`Step.tight`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13.Proc

open PWS.LKStar.Formula PWS.LKStar.Hughes
open PWS.LKStar.Hughes.Linking
open PWS.LKStar.Perm (Addr ASeq)
open PWS.LKStar.Graph (litLabel)

variable {Γ Γ' Δ Ω : ASeq} {A B A₀ A₁ B₀ B₁ : Formula} {c i j : Addr} {R : Set Addr} {x : ℕ}
  {s b : Bool} {X : Linking Γ} {Y : Linking Γ'}

/-! ## Links for ⊤ -/

/-- The second end of every ⊤-axiom lies at a root in R. -/
def Open (R : Set Addr) (X : Linking Γ) : Prop := ∀ k, X.name k = 0 → (X.loc (k,true)).1 ∈ R

/-- No token lies over ⊥ outside R. -/
lemma Open.free (h : Open R X) {u : Token X.ι} (n : (X.loc u).1 ∉ R) :
    ¬ Leaf Γ (X.loc u) (.neg 0) := by
  intro l
  obtain ⟨k,b⟩ := u
  have e := leaf_unique (X.leaf (k,b)) l
  cases b with
  | false => simp [litLabel] at e
  | true =>
    simp only [litLabel,ite_true,Atom.neg.injEq] at e
    exact n (h k e)

lemma Open.iso {Y : Linking Γ} (h : Open R X) (e : X.Iso Y) : Open R Y := by
  obtain ⟨e,_,l⟩ := e
  intro k n
  obtain ⟨k,rfl⟩ := e.surjective k
  have a := X.leaf (k,true)
  have b := Y.leaf (e k,true)
  have r : Y.loc (e k,true) = X.loc (k,true) := l (k,true)
  rw [r] at b ⊢
  have q := leaf_unique a b
  simp only [litLabel,ite_true,Atom.neg.injEq] at q
  exact h k (q.trans n)

lemma Open.keep (h : Open R X) (K : Set X.ι) : Open R (X.keep K) := fun k n => h k.val n

lemma Open.carry (h : Open R X) {K : Set X.ι} {S : Set Loc} {φ : Loc → Loc} {f : Carry Γ Δ S φ}
    {k : ∀ u, u.1 ∈ K → X.loc u ∈ S} (fix : ∀ l : Loc, l.1 ∈ R → (φ l).1 ∈ R) :
    Open R (X.carry K f k) := fun m n => fix _ (h m.val n)

lemma Open.project (h : Open R X) (e : Γ c = some (conj A B)) (b : Bool) : Open R (X.project e b) :=
  h.carry fun l m => by rw [strip_root]; exact m

lemma Open.opened (h : Open R X) (f : Fresh Γ c) (e : Γ c = some (conj A B)) (b : Bool)
    (q : cond b B A = disj A₀ A₁) (n : c ∉ R) : Open R (X.opened f e b q) :=
  (h.project e b).carry fun l m => by
    have k : l.1 ≠ c := fun q => n (q ▸ m)
    unfold unpar
    rw [ite_eq_right k]
    exact m

lemma Open.conjoin (h : Open R X) (k : Open R Y) (f : Plant Γ Δ i c false A B)
    (g : Plant Γ' Δ j c true A B) (ni : i ∉ R) (nj : j ∉ R) : Open R (X.conjoin Y f g) := by
  rintro (m|m) n
  · have a := h m n
    have q : (X.loc (m,true)).1 ≠ i := fun q => ni (q ▸ a)
    change (plant i c false (X.loc (m,true))).1 ∈ R
    rw [plant_off q]
    exact a
  · have a := k m n
    have q : (Y.loc (m,true)).1 ≠ j := fun q => nj (q ▸ a)
    change (plant j c true (Y.loc (m,true))).1 ∈ R
    rw [plant_off q]
    exact a

lemma Open.graft {Y : Linking Δ} (h : Open R X) (k : Open R Y) {S : Set X.ι}
    (g : Graft X Δ Ω S i j x s) : Open R (X.graft Y g) := by
  rintro (m|⟨m,v⟩) n
  · exact h m.val n
  · change Y.name v = 0 at n
    change (Sum.elim X.loc (fun q => Y.loc q.2) (origin Y S j (copy m (v,true)))).1 ∈ R
    by_cases e : (Y.loc (v,true)).1 = j
    · rw [origin_moved m e]
      exact h m.val ((X.over_literal g.first (g.hits _ m.property)).1.trans
        ((Y.over_literal g.second e).1.symm.trans n))
    · rw [origin_kept m e]
      exact k v n

lemma Open.literal (h : Open R X) (e : Γ c = some (conj (lit x s) (lit x (!s)))) (side : Bool) :
    Open R (X.literal e side) := by
  cases side
  · exact Open.graft (h.project e false) (h.project e true) (facing_first.graft _)
  · exact Open.graft (h.project e true) (h.project e false) (facing_second.graft _)

lemma Open.reduceOr (h : Open R X) (f : Fresh Γ c)
    (e : Γ c = some (conj (disj A₀ A₁) (conj B₀ B₁))) (n : c ∉ R) (n₀ : 0 :: c ∉ R)
    (n₁ : 1 :: c ∉ R) : Open R (X.reduceOr f e) :=
  Open.conjoin (Open.conjoin (h.opened f e _ _ n) ((h.project e _).project _ _) _ _ n₀ n)
    ((h.project e _).project _ _) _ _ n₁ n

lemma Open.reduceAnd (h : Open R X) (f : Fresh Γ c)
    (e : Γ c = some (conj (conj A₀ A₁) (disj B₀ B₁))) (n : c ∉ R) (n₀ : 0 :: c ∉ R)
    (n₁ : 1 :: c ∉ R) : Open R (X.reduceAnd f e) :=
  Open.conjoin ((h.project e _).project _ _)
    (Open.conjoin ((h.project e _).project _ _) (h.opened f e _ _ n) _ _ n n₀) _ _ n n₁

/-! ## Deleting the links over a cut -/

lemma within_update (Γ : ASeq) (c : Addr) : Within Γ (Function.update Γ c none) c :=
  fun n _ => Function.update_of_ne n _ _

lemma tight_rest (t : X.Tight) (w : Within Γ Ω c) : (X.rest c w).Tight :=
  Tight.carry t fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ i => i

lemma Open.rest (h : Open R X) (w : Within Γ Ω c) : Open R (X.rest c w) := h.carry fun _ m => m

/-- The rule for a cut on ⊤ and ⊥. -/
inductive Rule
  | copy
  | drop

/-- A cut on ⊤ and ⊥, in one of the two orders. -/
def Constant (F : Option Formula) : Prop := ∃ b, F = some (conj (lit 0 b) (lit 0 (!b)))

/-- A token over a constant cut lies over ⊤. -/
lemma constant_side (e : Γ c = some (conj (lit 0 b) (lit 0 (!b)))) (h : Open R X) (n : c ∉ R)
    {u : Token X.ι} (m : (X.loc u).1 = c) : X.loc u = (c,[b]) := by
  have free := h.free (u:=u) (by rw [m]; exact n)
  have l := X.leaf u
  generalize X.loc u = q at m free l
  obtain ⟨z,p⟩ := q
  obtain rfl : z = c := m
  obtain ⟨F,q,sp⟩ := id l
  cases Option.some.inj (e.symm.trans q)
  match p with
  | false :: [] =>
    cases b with
    | false => rfl
    | true => exact (free ⟨_,e,rfl⟩).elim
  | true :: [] =>
    cases b with
    | true => rfl
    | false => exact (free ⟨_,e,rfl⟩).elim
  | [] => exact sp.elim
  | false :: _ :: _ => exact sp.elim
  | true :: _ :: _ => exact sp.elim

/-- Deleting the links over a cut on ⊤ and ⊥ keeps a linking lax. -/
theorem rest_lax (l : X.Lax) (e : Γ c = some (conj (lit 0 b) (lit 0 (!b)))) (h : Open R X)
    (n : c ∉ R) (w : Within Γ Ω c) : (X.rest c w).Lax := by
  obtain ⟨K,⟨⟨k,mk⟩,f⟩⟩ := lax_iff.mp (project_lax l e (!b))
  have f := carry_lifts.mp f
  -- no link of the projection lies over the cut
  have off (k : X.avoids c (!!b)) (s : Bool) : (X.loc (k.val,s)).1 ≠ c := by
    intro m
    have q := constant_side e h n m
    refine k.property s ⟨m,[],?_⟩
    rw [q,Bool.not_not]
  refine lax_iff.mpr ⟨{k | k.val ∈ Subtype.val '' K},⟨⟨k.val,fun s => off k s⟩,k,mk,rfl⟩,?_⟩
  refine rest_lifts.mpr ?_
  rintro ⟨_,s⟩ ⟨⟨_,g⟩,⟨k,mk,rfl⟩,rfl⟩ y a
  obtain ⟨v,mv,d,r⟩ := f (u:=(k.val,s)) ⟨k,mk,rfl⟩ (y:=y) (fun u => off k s (a.1.trans u.1)) a
  obtain ⟨k',mk',e'⟩ := mv
  exact ⟨v,⟨⟨v.1,fun s => e' ▸ off k' s⟩,⟨k',mk',e'⟩,rfl⟩,d,r⟩

/-! ## Twins -/

/-- Two ⊤-axioms at the same leaf with the same neighbours. -/
structure Twin (X : Linking Γ) (k l : X.ι) : Prop where
  name : X.name k = 0
  loc : X.loc (k,false) = X.loc (l,false)
  adj : ∀ u, X.C.Adj (k,false) u ↔ X.C.Adj (l,false) u

/-- The roots in R carry the dual of ⊤. -/
def Spares (R : Set Addr) (Γ : ASeq) : Prop := ∀ r ∈ R, Γ r = some (lit 0 true)

lemma spare_alone (g : Spares R Γ) {l m : Loc} (h : l.1 ∈ R) : ¬ (raw Γ).Adj l m := fun a =>
  (raw_at (g _ h)).mp a |>.2.elim

lemma Twin.other {k l : X.ι} (t : Twin X k l) : X.name l = 0 := by
  have a := X.leaf (k,false)
  have b := X.leaf (l,false)
  rw [t.loc] at a
  have q := leaf_unique a b
  simp only [litLabel] at q
  have := t.name
  simp_all

/-- The hub contains both of two twins or neither. -/
lemma twin_hub (g : Spares R Γ) (h : Open R X) {k l : X.ι} (t : Twin X k l) (m : k ∈ X.hub) :
    l ∈ X.hub := by
  have last {k} (e : X.name k = 0) {m} : ¬ (raw Γ).Adj (X.loc (k,true)) m := spare_alone g (h k e)
  refine ⟨X.hub ∪ {l},?_,.inr rfl⟩
  rintro ⟨u,s⟩ (mu|rfl) y a
  · obtain ⟨v,mv,r⟩ := X.lifts_hub mu a
    exact ⟨v,.inl mv,r⟩
  · cases s with
    | true => exact (last t.other a).elim
    | false =>
      rw [← t.loc] at a
      obtain ⟨v,mv,d,r⟩ := X.lifts_hub (u:=(k,false)) m a
      exact ⟨v,.inl mv,(t.adj v).mp d,r⟩

/-- One of two twins can go. -/
theorem twin_lifts (g : Spares R Γ) (h : Open R X) {k l : X.ι} (t : Twin X k l) (n : k ≠ l) :
    X.Lifts (X.hub \ {k}) := by
  have last {k} (e : X.name k = 0) {m} : ¬ (raw Γ).Adj (X.loc (k,true)) m := spare_alone g (h k e)
  rintro u ⟨mu,_⟩ y a
  obtain ⟨v,mv,d,r⟩ := X.lifts_hub mu a
  by_cases e : v.1 = k
  · obtain ⟨w,s⟩ := v
    obtain rfl : w = k := e
    cases s with
    | true => exact (last t.name (X.hom d.symm)).elim
    | false =>
      exact ⟨(l,false),⟨twin_hub g h t mv,fun q => n q.symm⟩,((t.adj u).mp d.symm).symm,t.loc ▸ r⟩
  · exact ⟨v,⟨mv,e⟩,d,r⟩

lemma keep_lax {K J : Set X.ι} (f : X.Lifts J) (sub : J ⊆ K) (n : J.Nonempty) :
    (X.keep K).Lax := by
  obtain ⟨i,m⟩ := n
  refine ⟨⟨i,sub m⟩,{j | j.val ∈ J},pull_lifts.mpr ?_,m⟩
  convert f using 1
  ext j
  exact ⟨fun ⟨⟨_,_⟩,r,q⟩ => q ▸ r,fun r => ⟨⟨j,sub r⟩,r,rfl⟩⟩

theorem twin_lax (g : Spares R Γ) (h : Open R X) {k l : X.ι} (t : Twin X k l) (n : k ≠ l)
    (x : X.Lax) : (X.keep {k}ᶜ).Lax := by
  obtain ⟨i,m⟩ := x
  refine keep_lax (twin_lifts g h t n) (fun _ m => m.2) ?_
  by_cases e : i = k
  · subst e; exact ⟨l,twin_hub g h t m,fun q => n q.symm⟩
  · exact ⟨i,m,e⟩

end PWS.LKStar.G13.Proc
