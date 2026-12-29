import ProofsWithoutSyntax.LKStarHughesConjoin
import ProofsWithoutSyntax.LKStarCutNice

/-!
# Insertion

Y is inserted at a set S of couples of X, each with one end over a literal
root i. Every copy of Y gives its tokens over the dual literal at j the leaf
and the neighbours of the other end. With S a single couple this is Hughes's
g[h/y], with S all of them the iterate g[h].
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Graph (litLabel)
open Ports (flip flip_flip flip_ne)
open Atomic (Matched matched_even)

variable {Γ Δ Ω : ASeq} {i j : Addr} {x : ℕ} {s : Bool} {p : Path} {a : Atom ℕ} {l y : Loc}
  {ι κ V : Type}

/-! ## Layers -/

/-- Disjoint copies of a graph. -/
def layers (κ : Type) (G : SimpleGraph V) : SimpleGraph (κ × V) where
  Adj u v := u.1 = v.1 ∧ G.Adj u.2 v.2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => G.irrefl e.2⟩

lemma layers_p4 {G : SimpleGraph V} (h : P4Free G) : P4Free (layers κ G) := by
  rintro ⟨k,u⟩ ⟨_,v⟩ ⟨_,w⟩ ⟨_,z⟩ ⟨⟨rfl,a⟩,⟨rfl,b⟩,⟨rfl,c⟩,d,e,f⟩
  exact h u v w z ⟨a,b,c,fun m => d ⟨rfl,m⟩,fun m => e ⟨rfl,m⟩,fun m => f ⟨rfl,m⟩⟩

lemma no_matching [Finite ι] {C : SimpleGraph (Token ι)} (h : IsNice C (wireColour ι))
    {U : Set (Token ι)} (ne : U.Nonempty) (cl : ∀ u ∈ U, flip u ∈ U) : ¬ Matched C U := by
  intro m
  refine h.2 U (fun u k => ?_) ⟨ne,m⟩
  rw [wire_class]
  refine ⟨Set.ncard_pair (by simp),?_⟩
  have f := cl u k
  rcases u with ⟨n,_|_⟩ <;> rintro _ (rfl|rfl) <;> first | exact k | exact f

/-! ## Tokens over a literal root -/

lemma at_literal {name : ι → ℕ} {u : Token ι} (h : Leaf Γ l (litLabel name u))
    (r : Γ i = some (lit x s)) (e : l.1 = i) : l = (i,[]) ∧ name u.1 = x ∧ u.2 = s := by
  obtain ⟨p,rfl,t⟩ := h.at_root r e
  cases p with
  | cons => exact t.elim
  | nil =>
    have t : litLabel name u = if s then .neg x else .pos x := t
    unfold litLabel at t
    cases s <;> cases f : u.2 <;> simp [f] at t ⊢ <;> exact t

lemma literal_isolated (r : Γ i = some (lit x s)) (e : l.1 = i) : ¬ (raw Γ).Adj l y := by
  intro h
  exact ((raw_at (e ▸ r)).mp h).2

namespace Linking

variable {X : Linking Γ} {Y : Linking Δ} {S : Set X.ι}

lemma over_literal (X : Linking Γ) (r : Γ i = some (lit x s)) {u : Token X.ι}
    (e : (X.loc u).1 = i) : X.name u.1 = x ∧ u.2 = s := (at_literal (X.leaf u) r e).2

/-- The couples of X to be replaced, the two literal roots and the new target. -/
structure Graft (X : Linking Γ) (Δ Ω : ASeq) (S : Set X.ι) (i j : Addr) (x : ℕ) (s : Bool) :
    Prop where
  first : Γ i = some (lit x s)
  second : Δ j = some (lit x (!s))
  hits : ∀ k ∈ S, (X.loc (k,s)).1 = i
  left : ∀ u : Token X.ι, (u.1 ∈ S → u.2 ≠ s) → Ω (X.loc u).1 = Γ (X.loc u).1
  right : ∀ {z}, z ≠ j → Δ z ≠ none → Ω z = Δ z

abbrev Slots (X : Linking Γ) (Y : Linking Δ) (S : Set X.ι) := {k // k ∉ S} ⊕ S × Y.ι

/-- The token that a new token stands for: one of X, or one of a copy of Y. -/
def origin (Y : Linking Δ) (S : Set X.ι) (j : Addr) :
    Token (Slots X Y S) → Token X.ι ⊕ S × Token Y.ι
  | (.inl k,b) => .inl (k.val,b)
  | (.inr (k,v),b) => if (Y.loc (v,b)).1 = j then .inl (k.val,b) else .inr (k,(v,b))

/-- The token of copy k over the token v of Y. -/
def copy {Y : Linking Δ} (k : S) (v : Token Y.ι) : Token (Slots X Y S) := (.inr (k,v.1),v.2)

lemma copy_injective (k : S) : Function.Injective (copy (Y:=Y) k) := by
  rintro ⟨v,b⟩ ⟨w,c⟩ h
  simpa [copy] using h

lemma origin_moved (k : S) {v : Token Y.ι} (h : (Y.loc v).1 = j) :
    origin Y S j (copy k v) = .inl (k.val,v.2) := ite_eq_left h

lemma origin_kept (k : S) {v : Token Y.ι} (h : (Y.loc v).1 ≠ j) :
    origin Y S j (copy k v) = .inr (k,v) := ite_eq_right h

lemma origin_right {w : Token (Slots X Y S)} {k : S} {v : Token Y.ι}
    (e : origin Y S j w = .inr (k,v)) : (Y.loc v).1 ≠ j ∧ w = copy k v := by
  rcases w with ⟨n|⟨n,m⟩,b⟩ <;> simp only [origin] at e
  · cases e
  split at e <;> cases e
  exact ⟨by assumption,rfl⟩

/-- Edges between the tokens of X, and inside each copy of Y. -/
def sheet (X : Linking Γ) (Y : Linking Δ) (S : Set X.ι) :
    SimpleGraph (Token X.ι ⊕ S × Token Y.ι) := gUnion X.C (layers S Y.C)

def graftGraph (X : Linking Γ) (Y : Linking Δ) (S : Set X.ι) (j : Addr) :
    SimpleGraph (Token (Slots X Y S)) := along (sheet X Y S) (origin Y S j)

variable (h : Graft X Δ Ω S i j x s)
include h

lemma Graft.origin_left {w : Token (Slots X Y S)} {u : Token X.ι}
    (e : origin Y S j w = .inl u) : u.1 ∈ S → u.2 ≠ s := by
  rcases w with ⟨n|⟨n,m⟩,b⟩ <;> simp only [origin] at e
  · cases e
    exact fun k => (n.property k).elim
  split at e
  next k =>
    cases e
    rintro - rfl
    have q := (Y.over_literal h.second k).2
    cases b <;> cases q
  next => cases e

omit h in
/-- Two selected tokens never stand for the same one. -/
lemma same_origin {U : Set (Token (Slots X Y S))} (m : Matched (graftGraph X Y S j) U)
    {u v : Token (Slots X Y S)} (a : u ∈ U) (b : v ∈ U)
    (p : origin Y S j u = origin Y S j v) : u = v := by
  obtain ⟨z,⟨n,e⟩,_⟩ := m u a
  have k : (graftGraph X Y S j).Adj v z := by
    change (sheet X Y S).Adj _ _
    rw [← p]; exact e
  exact (m z n).unique ⟨a,e.symm⟩ ⟨b,k.symm⟩

omit h in
/-- In a copy the unmoved tokens keep all their neighbours. -/
lemma copy_matched {U : Set (Token (Slots X Y S))} (m : Matched (graftGraph X Y S j) U) (k : S) :
    Matched Y.C {v | copy k v ∈ U ∧ (Y.loc v).1 ≠ j} := by
  rintro v ⟨a,n⟩
  obtain ⟨w,⟨b,e⟩,u⟩ := m _ a
  change (sheet X Y S).Adj _ _ at e
  rw [origin_kept k n] at e
  cases f : origin Y S j w with
  | inl => rw [f] at e; exact False.elim e
  | inr q =>
    rcases q with ⟨k',z⟩
    rw [f] at e
    obtain ⟨rfl,e⟩ := e
    obtain ⟨t,rfl⟩ := origin_right f
    refine ⟨z,⟨⟨b,t⟩,e⟩,?_⟩
    rintro y ⟨⟨c,d⟩,r⟩
    apply copy_injective k
    refine u _ ⟨c,?_⟩
    change (sheet X Y S).Adj _ _
    rw [origin_kept k n,origin_kept k d]
    exact ⟨rfl,r⟩

lemma no_moved {U : Set (Token (Slots X Y S))} (cl : ∀ u ∈ U, flip u ∈ U)
    (m : Matched (graftGraph X Y S j) U) (k : S) {v : Token Y.ι} (a : copy k v ∈ U)
    (n : (Y.loc v).1 = j) : False := by
  let A : Set (Token Y.ι) := {u | copy k u ∈ U}
  have ev : Even A.ncard := even_ncard_of_involution A flip
    (fun u b => cl _ b) (fun u _ => flip_flip u) (fun u _ => flip_ne u)
  have one {w : Token Y.ι} (b : copy k w ∈ U) (t : (Y.loc w).1 = j) : w = v := by
    apply copy_injective k
    apply same_origin m b a
    rw [origin_moved k t,origin_moved k n,(Y.over_literal h.second t).2,
      (Y.over_literal h.second n).2]
  have eq : A \ {v} = {u | copy k u ∈ U ∧ (Y.loc u).1 ≠ j} := by
    ext u
    exact ⟨fun p => ⟨p.1,fun t => p.2 (one p.1 t)⟩,fun p => ⟨p.1,fun e => p.2
      ((show u = v from e).symm ▸ n)⟩⟩
  rw [← Set.ncard_sdiff_singleton_add_one (show v ∈ A from a),eq] at ev
  exact (Nat.even_add_one.mp ev) (matched_even (copy_matched m k))

lemma no_copy {U : Set (Token (Slots X Y S))} (cl : ∀ u ∈ U, flip u ∈ U)
    (m : Matched (graftGraph X Y S j) U) (k : S) (v : Token Y.ι) (a : copy k v ∈ U) : False := by
  have eq : {u : Token Y.ι | copy k u ∈ U} = {u | copy k u ∈ U ∧ (Y.loc u).1 ≠ j} := by
    ext u
    exact ⟨fun p => ⟨p,no_moved h cl m k p⟩,fun p => p.1⟩
  refine no_matching Y.nice (U:={u | copy k u ∈ U}) ⟨v,a⟩ (fun _ b => cl _ b) ?_
  rw [eq]
  exact copy_matched m k

theorem graft_nice : IsNice (graftGraph X Y S j) (wireColour (Slots X Y S)) := by
  refine ⟨fun u => ?_,?_⟩
  · rw [wire_class,Set.ncard_pair (by simp)]
  intro U b k
  have cl : ∀ u ∈ U, flip u ∈ U := fun u m => (b u m).2 (show u.1 = (flip u).1 from rfl)
  have m : Matched (graftGraph X Y S j) U := k.2
  have all : ∀ w ∈ U, ∃ (n : {k // k ∉ S}) (t : Bool), w = (.inl n,t) := by
    rintro ⟨n|⟨n,v⟩,t⟩ a
    · exact ⟨n,t,rfl⟩
    exact (no_copy h cl m n (v,t) a).elim
  let A : Set (Token X.ι) := {u | ∃ (n : {k // k ∉ S}) (t : Bool), (.inl n,t) ∈ U ∧ u = (n.val,t)}
  refine no_matching X.nice (U:=A) ?_ ?_ ?_
  · obtain ⟨w,a⟩ := k.1
    obtain ⟨n,t,rfl⟩ := all w a
    exact ⟨_,n,t,a,rfl⟩
  · rintro _ ⟨n,t,a,rfl⟩
    exact ⟨n,!t,cl _ a,rfl⟩
  · rintro _ ⟨n,t,a,rfl⟩
    obtain ⟨v,⟨f,g⟩,u⟩ := m _ a
    obtain ⟨n',t',rfl⟩ := all _ f
    refine ⟨(n'.val,t'),⟨⟨n',t',f,rfl⟩,g⟩,?_⟩
    rintro _ ⟨⟨l,r,p,rfl⟩,e⟩
    have q := u (.inl l,r) ⟨p,e⟩
    cases q
    rfl

/-- Insert Y at the couples of S. -/
def graft (X : Linking Γ) (Y : Linking Δ) {S : Set X.ι} (h : Graft X Δ Ω S i j x s) :
    Linking Ω where
  ι := Slots X Y S
  C := graftGraph X Y S j
  loc := fun u => Sum.elim X.loc (fun q => Y.loc q.2) (origin Y S j u)
  name := Sum.elim (fun k => X.name k.val) (fun q => Y.name q.2)
  leaf := by
    rintro ⟨k|⟨k,v⟩,b⟩
    · exact (leaf_congr (h.left (k.val,b) fun m => (k.property m).elim)).mpr (X.leaf (k.val,b))
    · by_cases e : (Y.loc (v,b)).1 = j
      · have o : origin Y S j (.inr (k,v),b) = .inl (k.val,b) := origin_moved (v:=(v,b)) k e
        have n : X.name k.val = Y.name v :=
          (X.over_literal h.first (h.hits _ k.property)).1.trans
            (Y.over_literal h.second e).1.symm
        have t := (leaf_congr (h.left (k.val,b) (h.origin_left o))).mpr (X.leaf (k.val,b))
        rw [o]
        change Leaf Ω (X.loc (k.val,b)) (if b then .neg (Y.name v) else .pos (Y.name v))
        rw [← n]
        exact t
      · have o : origin Y S j (.inr (k,v),b) = .inr (k,(v,b)) := origin_kept (v:=(v,b)) k e
        rw [o]
        exact (leaf_congr (h.right e (Y.leaf (v,b)).live)).mpr (Y.leaf (v,b))
  hom := by
    intro u v e
    change (sheet X Y S).Adj _ _ at e
    cases a : origin Y S j u with
    | inl m =>
      cases b : origin Y S j v with
      | inl n =>
        rw [a,b] at e
        exact (raw_congr (h.left m (h.origin_left a))).mpr (X.hom e)
      | inr n => rw [a,b] at e; exact False.elim e
    | inr m =>
      cases b : origin Y S j v with
      | inl n => rw [a,b] at e; exact False.elim e
      | inr n =>
        rw [a,b] at e
        obtain ⟨k,m⟩ := m
        exact (raw_congr (h.right (origin_right a).1 (Y.leaf m).live)).mpr (Y.hom e.2)
  p4 := along_p4 (X.p4.gUnion (layers_p4 Y.p4)) _
  col := by
    rintro ⟨u,b⟩ ⟨v,c⟩ e
    obtain rfl : u = v := e
    rcases u with k|⟨k,v⟩
    · exact fun m => X.col (v:=(k.val,b)) (w:=(k.val,c)) rfl m
    · change ¬ (sheet X Y S).Adj _ _
      simp only [origin]
      split_ifs
      · exact fun m => X.col (v:=(k.val,b)) (w:=(k.val,c)) rfl m
      · exact id
      · exact id
      · exact fun m => Y.col (v:=(v,b)) (w:=(v,c)) rfl m.2
  nice := graft_nice h

omit h

lemma graft_loc_left {h : Graft X Δ Ω S i j x s} {w : Token (Slots X Y S)} {u : Token X.ι}
    (e : origin Y S j w = .inl u) : (X.graft Y h).loc w = X.loc u := by
  change Sum.elim X.loc _ (origin Y S j w) = _
  rw [e]; rfl

lemma graft_loc_right {h : Graft X Δ Ω S i j x s} {w : Token (Slots X Y S)} {k : S}
    {u : Token Y.ι} (e : origin Y S j w = .inr (k,u)) : (X.graft Y h).loc w = Y.loc u := by
  change Sum.elim X.loc _ (origin Y S j w) = _
  rw [e]; rfl

lemma graft_adj_left {h : Graft X Δ Ω S i j x s} {w w' : Token (Slots X Y S)}
    {u v : Token X.ι} (e : origin Y S j w = .inl u) (f : origin Y S j w' = .inl v) :
    (X.graft Y h).C.Adj w w' ↔ X.C.Adj u v := by
  change (sheet X Y S).Adj (origin Y S j w) (origin Y S j w') ↔ _
  rw [e,f]; rfl

lemma graft_adj_right {h : Graft X Δ Ω S i j x s} {w w' : Token (Slots X Y S)}
    {k k' : S} {u v : Token Y.ι} (e : origin Y S j w = .inr (k,u))
    (f : origin Y S j w' = .inr (k',v)) :
    (X.graft Y h).C.Adj w w' ↔ k = k' ∧ Y.C.Adj u v := by
  change (sheet X Y S).Adj (origin Y S j w) (origin Y S j w') ↔ _
  rw [e,f]; rfl

lemma graft_adj_cross {h : Graft X Δ Ω S i j x s} {w w' : Token (Slots X Y S)}
    {u : Token X.ι} {q : S × Token Y.ι} (e : origin Y S j w = .inl u)
    (f : origin Y S j w' = .inr q) : ¬ (X.graft Y h).C.Adj w w' := by
  change ¬ (sheet X Y S).Adj (origin Y S j w) (origin Y S j w')
  rw [e,f]; exact id

/-! ## Lifting after insertion -/

/-- The couples kept from K and the copies of J at the couples of K. -/
def blend (S K : Set X.ι) (J : Set Y.ι) : Set (Slots X Y S) :=
  {w | Sum.elim (fun k => k.val ∈ K) (fun q => q.1.val ∈ K ∧ q.2 ∈ J) w}

lemma blend_origin_left {K : Set X.ι} {J : Set Y.ι} {w : Token (Slots X Y S)} {u : Token X.ι}
    (m : w.1 ∈ blend S K J) (e : origin Y S j w = .inl u) : u.1 ∈ K := by
  rcases w with ⟨n|⟨n,v⟩,b⟩ <;> simp only [origin] at e
  · cases e; exact m
  split at e <;> cases e
  exact m.1

/-- S contains every couple through the root i. -/
def Complete (X : Linking Γ) (S : Set X.ι) (i : Addr) : Prop :=
  ∀ u : Token X.ι, (X.loc u).1 = i → u.1 ∈ S

theorem blend_lifts (h : Graft X Δ Ω S i j x s) (full : X.Complete S i) {K : Set X.ι}
    {J : Set Y.ι} (a : X.Lifts K) (b : Y.Lifts J) (live : ∀ k ∈ K, k ∈ S → Y.Reaches J j) :
    (X.graft Y h).Lifts (blend S K J) := by
  intro w m y r
  cases e : origin Y S j w with
  | inl u =>
    rw [graft_loc_left e] at r
    have lo := h.origin_left e
    have off : (X.loc u).1 ≠ i := fun k => lo (full u k) (X.over_literal h.first k).2
    obtain ⟨v,mv,c,n⟩ := a (blend_origin_left m e) ((raw_congr (h.left u lo)).mp r)
    have off' : (X.loc v).1 ≠ i := fun k => off ((X.hom c).1.trans k)
    have sign : v.1 ∈ S → v.2 ≠ s := by
      intro k q
      exact off' (by rw [← h.hits _ k,← q])
    obtain ⟨w',mw,ow⟩ : ∃ w', w'.1 ∈ blend (Y:=Y) S K J ∧ origin Y S j w' = .inl v := by
      by_cases k : v.1 ∈ S
      · obtain ⟨z,mz,ez⟩ := live _ mv k
        refine ⟨copy ⟨v.1,k⟩ z,⟨mv,mz⟩,(origin_moved _ ez).trans ?_⟩
        have t := (Y.over_literal h.second ez).2
        have q := sign k
        exact congrArg Sum.inl (Prod.ext rfl (by rw [t]; cases f : v.2 <;> cases s <;> simp_all))
      · exact ⟨(.inl ⟨v.1,k⟩,v.2),mv,rfl⟩
    refine ⟨w',mw,(graft_adj_left e ow).mpr c,fun z => n ?_⟩
    exact (raw_congr (h.left v sign)).mp (graft_loc_left (h:=h) ow ▸ z)
  | inr q =>
    obtain ⟨k,u⟩ := q
    obtain ⟨off,rfl⟩ := origin_right e
    rw [graft_loc_right e,raw_congr (h.right off (Y.leaf u).live)] at r
    obtain ⟨v,mv,c,n⟩ := b m.2 r
    have off' : (Y.loc v).1 ≠ j := fun t => off ((Y.hom c).1.trans t)
    have o := origin_kept (X:=X) k off'
    refine ⟨copy k v,⟨m.1,mv⟩,(graft_adj_right e o).mpr ⟨rfl,c⟩,fun z => n ?_⟩
    exact (raw_congr (h.right off' (Y.leaf v).live)).mp (graft_loc_right (h:=h) o ▸ z)

/-- A copy of a set that misses the dual literal lifts by itself. -/
theorem copy_lifts (h : Graft X Δ Ω S i j x s) {J : Set Y.ι} (b : Y.Lifts J)
    (miss : ¬ Y.Reaches J j) (k : S) :
    (X.graft Y h).Lifts {w | ∃ v ∈ J, w = .inr (k,v)} := by
  rintro ⟨_,t⟩ ⟨v,mv,rfl⟩ y r
  have off {v : Token Y.ι} (m : v.1 ∈ J) : (Y.loc v).1 ≠ j := fun e => miss ⟨v,m,e⟩
  have e : origin Y S j (.inr (k,v),t) = .inr (k,(v,t)) := origin_kept k (off (v:=(v,t)) mv)
  have r := (raw_congr (h.right (off (v:=(v,t)) mv) (Y.leaf (v,t)).live)).mp
    (graft_loc_right (h:=h) e ▸ r)
  obtain ⟨u,mu,c,n⟩ := b (u:=(v,t)) mv r
  have o := origin_kept (X:=X) k (off mu)
  refine ⟨copy k u,⟨u.1,mu,rfl⟩,(graft_adj_right e o).mpr ⟨rfl,c⟩,fun z => n ?_⟩
  exact (raw_congr (h.right (off mu) (Y.leaf u).live)).mp (graft_loc_right (h:=h) o ▸ z)

/-- Hughes's Lemma 6.2 for one insertion: g[h] is lax if g and h are. -/
theorem graft_lax (h : Graft X Δ Ω S i j x s) (full : X.Complete S i) (a : X.Lax) (b : Y.Lax) :
    (X.graft Y h).Lax := by
  obtain ⟨n,mn⟩ := a
  obtain ⟨m,mm⟩ := b
  by_cases r : ∃ k ∈ X.hub, k ∈ S
  · obtain ⟨k,mk,ks⟩ := r
    by_cases t : Y.Reaches Y.hub j
    · exact ⟨.inr (⟨k,ks⟩,m),_,blend_lifts h full X.lifts_hub Y.lifts_hub (fun _ _ _ => t),mk,mm⟩
    · exact ⟨.inr (⟨k,ks⟩,m),_,copy_lifts h Y.lifts_hub t ⟨k,ks⟩,m,mm,rfl⟩
  · push Not at r
    exact ⟨.inl ⟨n,r n mn⟩,_,blend_lifts h full X.lifts_hub (lifts_empty (X:=Y))
      (fun k mk ks => (r k mk ks).elim),mn⟩

end Linking

end PWS.LKStar.Hughes
