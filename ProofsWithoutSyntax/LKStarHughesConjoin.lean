import ProofsWithoutSyntax.LKStarHughesProject

/-!
# Conjunction and disjoint union

Two couplings over a shared context are joined on a conjunction of one root
from each. Both copies of the context keep their leaves, and every token
over one conjunct is adjacent to every token over the other.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Graph (litLabel)

variable {Γ Γ' Δ Θ : ASeq} {A B : Formula} {c i j : Addr} {b s : Bool} {p q : Path}
  {a a' : Atom ℕ} {l m y : Loc} {ι κ : Type}

/-! ## The graph of two parts -/

def spread : Token (ι ⊕ κ) → Token ι ⊕ Token κ
  | (.inl i,b) => .inl (i,b)
  | (.inr j,b) => .inr (j,b)

lemma spread_injective : Function.Injective (spread (ι:=ι) (κ:=κ)) := by
  rintro ⟨i|i,b⟩ ⟨j|j,c⟩ h <;> cases h <;> rfl

lemma spread_surjective (u : Token ι ⊕ Token κ) : ∃ v, spread v = u := by
  rcases u with ⟨i,b⟩|⟨j,b⟩
  · exact ⟨(.inl i,b),rfl⟩
  · exact ⟨(.inr j,b),rfl⟩

lemma spread_colour (u v : Token (ι ⊕ κ)) :
    (sumSetoid (wireColour ι) (wireColour κ)).r (spread u) (spread v) ↔ u.1 = v.1 := by
  rcases u with ⟨i|i,b⟩ <;> rcases v with ⟨j|j,c⟩
  · exact Sum.inl.injEq i j ▸ Iff.rfl
  · exact iff_of_false (fun h => h) (fun h => by cases h)
  · exact iff_of_false (fun h => h) (fun h => by cases h)
  · exact Sum.inr.injEq i j ▸ Iff.rfl

/-- Two linkings placed in one target, with all edges between P and Q. -/
structure Fuse (X : Linking Γ) (Y : Linking Γ') (Δ : ASeq) (φ ψ : Loc → Loc)
    (P : Set (Token X.ι)) (Q : Set (Token Y.ι)) : Prop where
  leafL : ∀ u, Leaf Δ (φ (X.loc u)) (litLabel X.name u)
  leafR : ∀ u, Leaf Δ (ψ (Y.loc u)) (litLabel Y.name u)
  homL : ∀ {u v}, X.C.Adj u v → (raw Δ).Adj (φ (X.loc u)) (φ (X.loc v))
  homR : ∀ {u v}, Y.C.Adj u v → (raw Δ).Adj (ψ (Y.loc u)) (ψ (Y.loc v))
  portL : IsPortion X.C P
  portR : IsPortion Y.C Q
  across : ∀ u ∈ P, ∀ v ∈ Q, (raw Δ).Adj (φ (X.loc u)) (ψ (Y.loc v))

namespace Linking

variable {X : Linking Γ} {Y : Linking Γ'}

def fuse (X : Linking Γ) (Y : Linking Γ') {φ ψ : Loc → Loc} {P : Set (Token X.ι)}
    {Q : Set (Token Y.ι)} (h : Fuse X Y Δ φ ψ P Q) : Linking Δ where
  ι := X.ι ⊕ Y.ι
  C := along (fusion X.C Y.C P Q) spread
  loc := fun u => Sum.elim (φ ∘ X.loc) (ψ ∘ Y.loc) (spread u)
  name := Sum.elim X.name Y.name
  leaf := by
    rintro ⟨i|i,b⟩
    · exact h.leafL (i,b)
    · exact h.leafR (i,b)
  hom := by
    rintro ⟨i|i,b⟩ ⟨j|j,c⟩ e
    · exact h.homL e
    · exact h.across _ e.1 _ e.2
    · exact (h.across _ e.1 _ e.2).symm
    · exact h.homR e
  p4 := along_p4 (fusion_p4Free X.p4 Y.p4 h.portL h.portR) _
  col := fun u v e => fusion_isColouring X.col Y.col ((spread_colour u v).mpr e)
  nice := nice_along (fusion_isNice X.nice Y.nice) spread_injective spread_colour
    (fun _ w _ => spread_surjective w)

/-- A set of couples on both sides. -/
def both (K : Set X.ι) (J : Set Y.ι) : Set (X.ι ⊕ Y.ι) := {i | Sum.elim (· ∈ K) (· ∈ J) i}

lemma both_split (L : Set (X.ι ⊕ Y.ι)) :
    both (X:=X) (Y:=Y) (Sum.inl ⁻¹' L) (Sum.inr ⁻¹' L) = L := by
  ext (i|i) <;> exact Iff.rfl

/-! ## Disjoint union over one target -/

lemma mix_fuse (X Y : Linking Γ) : Fuse X Y Γ id id ∅ ∅ :=
  ⟨X.leaf,Y.leaf,X.hom,Y.hom,fun _ _ h => h.elim,fun _ _ h => h.elim,fun _ h => h.elim⟩

def mix (X Y : Linking Γ) : Linking Γ := X.fuse Y (mix_fuse X Y)

variable {Z W : Linking Γ}

lemma mix_lifts {K : Set X.ι} {J : Set Z.ι} :
    (X.mix Z).Lifts (both K J) ↔ X.Lifts K ∧ Z.Lifts J := by
  constructor
  · intro h
    constructor
    · rintro ⟨i,s⟩ m y a
      obtain ⟨⟨j|j,t⟩,n,e,f⟩ := h (u:=(.inl i,s)) m a
      · exact ⟨(j,t),n,e,f⟩
      · exact e.1.elim
    · rintro ⟨i,s⟩ m y a
      obtain ⟨⟨j|j,t⟩,n,e,f⟩ := h (u:=(.inr i,s)) m a
      · exact e.1.elim
      · exact ⟨(j,t),n,e,f⟩
  · rintro ⟨h,k⟩ ⟨i|i,s⟩ m y a
    · obtain ⟨⟨j,t⟩,n,e,f⟩ := h (u:=(i,s)) m a
      exact ⟨(.inl j,t),n,e,f⟩
    · obtain ⟨⟨j,t⟩,n,e,f⟩ := k (u:=(i,s)) m a
      exact ⟨(.inr j,t),n,e,f⟩

lemma mix_hub (X Z : Linking Γ) : (X.mix Z).hub = both X.hub Z.hub := by
  apply Set.Subset.antisymm
  · rintro i ⟨L,h,m⟩
    rw [← both_split (X:=X) (Y:=Z) L] at h m
    obtain ⟨a,b⟩ := mix_lifts.mp h
    rcases i with i|i
    · exact a.sub_hub m
    · exact b.sub_hub m
  · exact Lifts.sub_hub (mix_lifts.mpr ⟨X.lifts_hub,Z.lifts_hub⟩)

/-- The hub of a disjoint union is the disjoint union of the hubs. -/
theorem mix_core (X Z : Linking Γ) : (X.mix Z).core.Iso (X.core.mix Z.core) := by
  have key (i : (X.mix Z).ι) : i ∈ (X.mix Z).hub ↔ i ∈ both X.hub Z.hub :=
    iff_of_eq (congrArg (i ∈ ·) (mix_hub X Z))
  refine ⟨⟨fun i => match i with
      | ⟨.inl i,m⟩ => .inl ⟨i,(key _).mp m⟩
      | ⟨.inr i,m⟩ => .inr ⟨i,(key _).mp m⟩,
    fun i => match i with
      | .inl i => ⟨.inl i.val,(key _).mpr i.property⟩
      | .inr i => ⟨.inr i.val,(key _).mpr i.property⟩,?_,?_⟩,?_,?_⟩
  · rintro ⟨i|i,m⟩ <;> rfl
  · rintro (i|i) <;> rfl
  · rintro ⟨⟨i|i,m⟩,s⟩ ⟨⟨j|j,n⟩,t⟩ <;> exact Iff.rfl
  · rintro ⟨⟨i|i,m⟩,s⟩ <;> rfl

lemma mix_congr {X X' Y Y' : Linking Γ} (h : X.Iso X') (k : Y.Iso Y') :
    (X.mix Y).Iso (X'.mix Y') := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,c,d⟩ := k
  refine ⟨e.sumCongr f,?_,?_⟩
  · rintro ⟨i|i,s⟩ ⟨j|j,t⟩
    · exact a (i,s) (j,t)
    · exact iff_of_false (fun h => h.1) (fun h => h.1)
    · exact iff_of_false (fun h => h.1) (fun h => h.1)
    · exact c (i,s) (j,t)
  · rintro ⟨i|i,s⟩
    · exact b (i,s)
    · exact d (i,s)

lemma mix_assoc (X Y Z : Linking Γ) : ((X.mix Y).mix Z).Iso (X.mix (Y.mix Z)) := by
  refine ⟨Equiv.sumAssoc _ _ _,?_,?_⟩
  · rintro ⟨(i|i)|i,s⟩ ⟨(j|j)|j,t⟩ <;> exact Iff.rfl
  · rintro ⟨(i|i)|i,s⟩ <;> rfl

lemma mix_comm (X Y : Linking Γ) : (X.mix Y).Iso (Y.mix X) := by
  refine ⟨Equiv.sumComm _ _,?_,?_⟩
  · rintro ⟨i|i,s⟩ ⟨j|j,t⟩ <;> exact Iff.rfl
  · rintro ⟨i|i,s⟩ <;> rfl

/-- An empty part can be dropped. -/
lemma mix_empty (X : Linking Γ) {Y : Linking Γ} (h : IsEmpty Y.ι) : (X.mix Y).Iso X :=
  ⟨Equiv.sumEmpty _ _,by
    rintro ⟨i|i,s⟩ ⟨j|j,t⟩ <;> first | exact Iff.rfl | exact h.elim i | exact h.elim j,by
    rintro ⟨i|i,s⟩ <;> first | rfl | exact h.elim i⟩

end Linking

/-! ## Planting a root below a conjunction -/

/-- Γ fits into Δ with its root i below branch b of the conjunction at c. -/
structure Plant (Γ Δ : ASeq) (i c : Addr) (b : Bool) (A B : Formula) : Prop where
  root : Γ i = some (cond b B A)
  out : Δ c = some (conj A B)
  ctx : ∀ {z}, z ≠ i → Γ z ≠ none → Δ z = Γ z
  off : ∀ {z}, z ≠ i → Γ z ≠ none → z ≠ c

def plant (i c : Addr) (b : Bool) (l : Loc) : Loc := if l.1 = i then (c,b :: l.2) else l

lemma plant_at (i c : Addr) (b : Bool) (p : Path) : plant i c b (i,p) = (c,b :: p) := by
  simp [plant]

lemma plant_off (e : l.1 ≠ i) : plant i c b l = l := by simp [plant,e]

lemma Leaf.live (h : Leaf Γ l a) : Γ l.1 ≠ none := by
  obtain ⟨A,e,_⟩ := h
  rw [e]; simp

/-- A leaf at the root i, with the formula there. -/
lemma Leaf.at_root (h : Leaf Γ l a) (k : Γ i = some A) (e : l.1 = i) :
    ∃ p, l = (i,p) ∧ Spot A p a := by
  obtain ⟨z,p⟩ := l
  obtain rfl : z = i := e
  obtain ⟨B,x,t⟩ := h
  cases Option.some.inj (k.symm.trans x)
  exact ⟨p,rfl,t⟩

namespace Plant

variable (h : Plant Γ Δ i c b A B)
include h

lemma leaf (k : Leaf Γ l a) : Leaf Δ (plant i c b l) a := by
  by_cases e : l.1 = i
  · obtain ⟨p,rfl,t⟩ := k.at_root h.root e
    rw [plant_at]
    exact ⟨_,h.out,spot_conj.mpr ⟨b,p,rfl,t⟩⟩
  · rw [plant_off e]
    exact (leaf_congr (h.ctx e k.live)).mpr k

lemma plant_root (k : Leaf Γ l a) : (plant i c b l).1 = c ↔ l.1 = i := by
  by_cases e : l.1 = i
  · exact iff_of_true (by simp [plant,e]) e
  · rw [plant_off e]
    exact iff_of_false (h.off e k.live) e

lemma adj (k : Leaf Γ l a) (n : Leaf Γ m a') :
    (raw Δ).Adj (plant i c b l) (plant i c b m) ↔ (raw Γ).Adj l m := by
  by_cases e : l.1 = i
  · obtain ⟨p,rfl,t⟩ := k.at_root h.root e
    by_cases f : m.1 = i
    · obtain ⟨q,rfl,t'⟩ := n.at_root h.root f
      rw [plant_at,plant_at,raw_at (l:=(c,b :: p)) h.out,raw_at (l:=(i,p)) h.root]
      exact and_congr (iff_of_true rfl rfl) cross_inside
    · rw [plant_at,plant_off f]
      exact iff_of_false (fun r => h.off f n.live r.1.symm) (fun r => f r.1.symm)
  · rw [plant_off e]
    by_cases f : m.1 = i
    · obtain ⟨q,rfl,t'⟩ := n.at_root h.root f
      rw [plant_at]
      exact iff_of_false (fun r => h.off e k.live r.1) (fun r => e r.1)
    · rw [plant_off f]
      exact raw_congr (h.ctx e k.live)

/-- A neighbour comes from Γ, or lies below the opposite conjunct. -/
lemma back (k : Leaf Γ l a) (r : (raw Δ).Adj (plant i c b l) y) :
    (∃ m, (raw Γ).Adj l m ∧ plant i c b m = y) ∨
      l.1 = i ∧ ∃ q a, y = (c,(!b) :: q) ∧ Spot (cond (!b) B A) q a := by
  by_cases e : l.1 = i
  · obtain ⟨p,rfl,t⟩ := k.at_root h.root e
    rw [plant_at] at r
    obtain ⟨z,q⟩ := y
    obtain rfl : c = z := r.1
    have x := ((raw_at (l:=(c,b :: p)) h.out).mp r).2
    obtain ⟨s,q,rfl,t'⟩ := spot_conj.mp (cross_spots x).2.choose_spec
    by_cases f : s = b
    · subst f
      exact .inl ⟨(i,q),(raw_at (l:=(i,p)) h.root).mpr ⟨rfl,cross_inside.mp x⟩,plant_at _ _ _ _⟩
    · obtain rfl : s = !b := by cases s <;> cases b <;> simp_all
      exact .inr ⟨e,q,_,rfl,t'⟩
  · rw [plant_off e] at r
    have w := (raw_congr (h.ctx e k.live)).mp r
    exact .inl ⟨y,w,plant_off (fun f => e (w.1.trans f))⟩

/-- Every token over one conjunct sees every leaf of the other. -/
lemma across (h' : Plant Γ' Δ j c (!b) A B) (k : Leaf Γ l a) (n : Leaf Γ' m a')
    (e : l.1 = i) (f : m.1 = j) : (raw Δ).Adj (plant i c b l) (plant j c (!b) m) := by
  obtain ⟨p,rfl,t⟩ := k.at_root h.root e
  obtain ⟨q,rfl,t'⟩ := n.at_root h'.root f
  rw [plant_at,plant_at]
  exact (raw_at (l:=(c,b :: p)) h.out).mpr ⟨rfl,cross_between t t'⟩

/-- A set that lifts and reaches the root i leaves every leaf of that conjunct
unseen by one of its tokens there. -/
lemma unseen {X : Linking Γ} {K : Set X.ι} (g : X.Lifts K) {u : Token X.ι} (m : u.1 ∈ K)
    (e : (X.loc u).1 = i) (t : Spot (cond b B A) q a) :
    ∃ v : Token X.ι, v.1 ∈ K ∧ (X.loc v).1 = i ∧
      ¬ (raw Δ).Adj (plant i c b (X.loc v)) (c,b :: q) := by
  have w : Leaf Γ (i,q) a := ⟨_,h.root,t⟩
  have key (v : Token X.ι) : (raw Δ).Adj (plant i c b (X.loc v)) (c,b :: q) ↔
      (raw Γ).Adj (X.loc v) (i,q) := by
    rw [← plant_at i c b q]
    exact h.adj (X.leaf v) w
  by_cases r : (raw Γ).Adj (X.loc u) (i,q)
  · obtain ⟨v,n,x,y⟩ := g m r
    exact ⟨v,n,(X.hom x).1.symm.trans e,fun z => y ((key v).mp z)⟩
  · exact ⟨u,m,e,fun z => r ((key u).mp z)⟩

end Plant

namespace Linking

/-- Some token of the set lies over the root i. -/
def Reaches (X : Linking Γ) (K : Set X.ι) (i : Addr) : Prop :=
  ∃ u : Token X.ι, u.1 ∈ K ∧ (X.loc u).1 = i

/-- The tokens over the root i. -/
def port (X : Linking Γ) (i : Addr) : Set (Token X.ι) := {u | (X.loc u).1 = i}

lemma port_portion (X : Linking Γ) (i : Addr) : IsPortion X.C (X.port i) :=
  fun _ _ m e => (X.hom e).1.symm.trans m

variable {X : Linking Γ} {Y : Linking Γ'}

lemma conjoin_fuse (X : Linking Γ) (Y : Linking Γ') (f : Plant Γ Δ i c false A B)
    (g : Plant Γ' Δ j c true A B) :
    Fuse X Y Δ (plant i c false) (plant j c true) (X.port i) (Y.port j) :=
  ⟨fun u => f.leaf (X.leaf u),fun u => g.leaf (Y.leaf u),
    fun {u v} e => (f.adj (X.leaf u) (X.leaf v)).mpr (X.hom e),
    fun {u v} e => (g.adj (Y.leaf u) (Y.leaf v)).mpr (Y.hom e),
    X.port_portion i,Y.port_portion j,
    fun u m v n => f.across g (X.leaf u) (Y.leaf v) m n⟩

/-- Conjunction of two couplings over a shared context. -/
def conjoin (X : Linking Γ) (Y : Linking Γ') (f : Plant Γ Δ i c false A B)
    (g : Plant Γ' Δ j c true A B) : Linking Δ := X.fuse Y (conjoin_fuse X Y f g)

/-- The couples on both sides lift iff each side does and either both or
neither reach their conjunct. -/
theorem conjoin_lifts (f : Plant Γ Δ i c false A B) (g : Plant Γ' Δ j c true A B)
    {K : Set X.ι} {J : Set Y.ι} : (X.conjoin Y f g).Lifts (both K J) ↔
      X.Lifts K ∧ Y.Lifts J ∧ (X.Reaches K i ↔ Y.Reaches J j) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨k,s⟩ m y r
      obtain ⟨a,t⟩ := (raw_leaf r).2
      obtain ⟨⟨n|n,x⟩,mn,e,o⟩ := h (u:=(.inl k,s)) m ((f.adj (X.leaf (k,s)) t).mpr r)
      · exact ⟨(n,x),mn,e,fun z => o ((f.adj (X.leaf (n,x)) t).mpr z)⟩
      · exact (o (f.across g t (Y.leaf (n,x)) (r.1.symm.trans e.1) e.2).symm).elim
    · rintro ⟨k,s⟩ m y r
      obtain ⟨a,t⟩ := (raw_leaf r).2
      obtain ⟨⟨n|n,x⟩,mn,e,o⟩ := h (u:=(.inr k,s)) m ((g.adj (Y.leaf (k,s)) t).mpr r)
      · exact (o (f.across g (X.leaf (n,x)) t e.1 (r.1.symm.trans e.2))).elim
      · exact ⟨(n,x),mn,e,fun z => o ((g.adj (Y.leaf (n,x)) t).mpr z)⟩
    · rintro ⟨⟨k,s⟩,m,e⟩
      obtain ⟨p,a,t⟩ := spot_exists B
      have w : Leaf Γ' (j,p) a := ⟨_,g.root,t⟩
      obtain ⟨⟨n|n,x⟩,mn,d,o⟩ := h (u:=(.inl k,s)) m (f.across g (X.leaf (k,s)) w e rfl)
      · exact (o (f.across g (X.leaf (n,x)) w ((X.hom d).1.symm.trans e) rfl)).elim
      · exact ⟨(n,x),mn,d.2⟩
    · rintro ⟨⟨k,s⟩,m,e⟩
      obtain ⟨p,a,t⟩ := spot_exists A
      have w : Leaf Γ (i,p) a := ⟨_,f.root,t⟩
      obtain ⟨⟨n|n,x⟩,mn,d,o⟩ := h (u:=(.inr k,s)) m (f.across g w (Y.leaf (k,s)) rfl e).symm
      · exact ⟨(n,x),mn,d.1⟩
      · exact (o (f.across g w (Y.leaf (n,x)) rfl ((Y.hom d).1.symm.trans e)).symm).elim
  · rintro ⟨h,k,reach⟩ ⟨n|n,s⟩ m y r
    · rcases f.back (X.leaf (n,s)) r with ⟨z,w,rfl⟩|⟨e,q,a,rfl,t⟩
      · obtain ⟨a,t⟩ := (raw_leaf w).2
        obtain ⟨v,mv,x,o⟩ := h (u:=(n,s)) m w
        exact ⟨(.inl v.1,v.2),mv,x,fun z => o ((f.adj (X.leaf v) t).mp z)⟩
      · obtain ⟨u,mu,eu⟩ := reach.mp ⟨(n,s),m,e⟩
        obtain ⟨v,mv,ev,o⟩ := g.unseen k mu eu t
        exact ⟨(.inr v.1,v.2),mv,⟨e,ev⟩,o⟩
    · rcases g.back (Y.leaf (n,s)) r with ⟨z,w,rfl⟩|⟨e,q,a,rfl,t⟩
      · obtain ⟨a,t⟩ := (raw_leaf w).2
        obtain ⟨v,mv,x,o⟩ := k (u:=(n,s)) m w
        exact ⟨(.inr v.1,v.2),mv,x,fun z => o ((g.adj (Y.leaf v) t).mp z)⟩
      · obtain ⟨u,mu,eu⟩ := reach.mpr ⟨(n,s),m,e⟩
        obtain ⟨v,mv,ev,o⟩ := f.unseen h mu eu t
        exact ⟨(.inl v.1,v.2),mv,⟨ev,e⟩,o⟩

/-- The conjunction of two lax combinatorial proofs is lax. -/
theorem conjoin_lax (f : Plant Γ Δ i c false A B) (g : Plant Γ' Δ j c true A B)
    (h : X.Lax) (k : Y.Lax) : (X.conjoin Y f g).Lax := by
  obtain ⟨n,mn⟩ := h
  obtain ⟨m,mm⟩ := k
  have none {Γ : ASeq} {X : Linking Γ} {i : Addr} : ¬ X.Reaches ∅ i := fun ⟨_,h,_⟩ => h
  by_cases r : X.Reaches X.hub i
  · by_cases t : Y.Reaches Y.hub j
    · exact ⟨.inl n,_,(conjoin_lifts f g).mpr ⟨X.lifts_hub,Y.lifts_hub,iff_of_true r t⟩,mn⟩
    · exact ⟨.inr m,_,(conjoin_lifts f g (K:=∅)).mpr
        ⟨lifts_empty,Y.lifts_hub,iff_of_false none t⟩,mm⟩
  · exact ⟨.inl n,_,(conjoin_lifts f g (J:=∅)).mpr
      ⟨X.lifts_hub,lifts_empty,iff_of_false r none⟩,mn⟩

theorem conjoin_congr {X' : Linking Γ} {Y' : Linking Γ'} (f : Plant Γ Δ i c false A B)
    (g : Plant Γ' Δ j c true A B) (h : X.Iso X') (k : Y.Iso Y') :
    (X.conjoin Y f g).Iso (X'.conjoin Y' f g) := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨e',a',b'⟩ := k
  have pl (u : Token X.ι) : u ∈ X.port i ↔ ((e u.1,u.2) : Token X'.ι) ∈ X'.port i := by
    change (X.loc u).1 = i ↔ (X'.loc (e u.1,u.2)).1 = i
    rw [b]
  have pr (u : Token Y.ι) : u ∈ Y.port j ↔ ((e' u.1,u.2) : Token Y'.ι) ∈ Y'.port j := by
    change (Y.loc u).1 = j ↔ (Y'.loc (e' u.1,u.2)).1 = j
    rw [b']
  refine ⟨e.sumCongr e',?_,?_⟩
  · rintro ⟨n|n,s⟩ ⟨m|m,t⟩
    · exact a (n,s) (m,t)
    · exact and_congr (pl (n,s)) (pr (m,t))
    · exact and_congr (pl (m,t)) (pr (n,s))
    · exact a' (n,s) (m,t)
  · rintro ⟨n|n,s⟩
    · exact congrArg (plant i c false) (b (n,s))
    · exact congrArg (plant j c true) (b' (n,s))

end Linking

end PWS.LKStar.Hughes
