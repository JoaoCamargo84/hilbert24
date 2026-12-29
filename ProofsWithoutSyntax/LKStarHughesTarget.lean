import ProofsWithoutSyntax.LKStarHughesClique
import ProofsWithoutSyntax.LKStarG6Sign

/-!
# Leaves as addresses and paths

A leaf of an addressed target is a root address and a path in its formula.
Projections and cuts move leaves, so the graph of the target is given here
on all pairs. `loc_adj` compares it with `Weak.target`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Weak (Site target FG)

abbrev Loc := Addr × Path

variable {Γ Δ : ASeq} {A B : Formula} {p q : Path} {a : Atom ℕ} {l m y : Loc} {c : Addr}

/-- The path leads to a leaf with this literal. -/
def Spot : Formula → Path → Atom ℕ → Prop
  | .lit x s, [], a => a = if s then .neg x else .pos x
  | .conj A _, false :: p, a => Spot A p a
  | .conj _ B, true :: p, a => Spot B p a
  | .disj A _, false :: p, a => Spot A p a
  | .disj _ B, true :: p, a => Spot B p a
  | _, _, _ => False

/-- The two paths lead to leaves whose least common connective is a conjunction. -/
def Cross : Formula → Path → Path → Prop
  | .conj A _, false :: p, false :: q => Cross A p q
  | .conj _ B, true :: p, true :: q => Cross B p q
  | .conj A B, false :: p, true :: q => (∃ a, Spot A p a) ∧ ∃ b, Spot B q b
  | .conj A B, true :: p, false :: q => (∃ b, Spot B p b) ∧ ∃ a, Spot A q a
  | .disj A _, false :: p, false :: q => Cross A p q
  | .disj _ B, true :: p, true :: q => Cross B p q
  | _, _, _ => False

lemma spot_path (A : Formula) (v : (FG A).V) : Spot A (fmPath A v) ((FG A).label v) := by
  induction A with
  | lit x s => cases s <;> exact rfl
  | conj A B i j | disj A B i j =>
    rcases v with v|v
    · exact i v
    · exact j v

lemma spot_vertex : ∀ {A : Formula} {p : Path} {a : Atom ℕ}, Spot A p a →
    ∃ v : (FG A).V, fmPath A v = p ∧ (FG A).label v = a
  | .lit x s, [], a, h => by cases s <;> exact ⟨(),rfl,h.symm⟩
  | .conj A _, false :: p, a, h => by
    obtain ⟨v,e,k⟩ := spot_vertex (A:=A) h
    exact ⟨.inl v,congrArg _ e,k⟩
  | .conj _ B, true :: p, a, h => by
    obtain ⟨v,e,k⟩ := spot_vertex (A:=B) h
    exact ⟨.inr v,congrArg _ e,k⟩
  | .disj A _, false :: p, a, h => by
    obtain ⟨v,e,k⟩ := spot_vertex (A:=A) h
    exact ⟨.inl v,congrArg _ e,k⟩
  | .disj _ B, true :: p, a, h => by
    obtain ⟨v,e,k⟩ := spot_vertex (A:=B) h
    exact ⟨.inr v,congrArg _ e,k⟩

lemma spot_unique {b : Atom ℕ} (h : Spot A p a) (k : Spot A p b) : a = b := by
  obtain ⟨v,e,rfl⟩ := spot_vertex h
  obtain ⟨w,d,rfl⟩ := spot_vertex k
  rw [fmPath_injective A (e.trans d.symm)]

lemma spot_exists (A : Formula) : ∃ p a, Spot A p a :=
  ⟨_,_,spot_path A (Weak.leaf_nonempty A).some⟩

lemma cross_path (A : Formula) (v w : (FG A).V) :
    Cross A (fmPath A v) (fmPath A w) ↔ (FG A).G.Adj v w := by
  induction A with
  | lit x s =>
    exact iff_of_false (fun h => h) (fun h => h.ne (fmPath_injective (.lit x s) rfl))
  | conj A B i j =>
    rcases v with v|v <;> rcases w with w|w
    · exact i v w
    · exact iff_of_true ⟨⟨_,spot_path A v⟩,_,spot_path B w⟩ trivial
    · exact iff_of_true ⟨⟨_,spot_path B v⟩,_,spot_path A w⟩ trivial
    · exact j v w
  | disj A B i j =>
    rcases v with v|v <;> rcases w with w|w
    · exact i v w
    · exact iff_of_false (fun h => h) (fun h => h)
    · exact iff_of_false (fun h => h) (fun h => h)
    · exact j v w

lemma cross_spots : ∀ {A : Formula} {p q : Path}, Cross A p q →
    (∃ a, Spot A p a) ∧ ∃ b, Spot A q b
  | .conj A _, false :: _, false :: _, h => cross_spots (A:=A) h
  | .conj _ B, true :: _, true :: _, h => cross_spots (A:=B) h
  | .conj _ _, false :: _, true :: _, h => h
  | .conj _ _, true :: _, false :: _, h => h
  | .disj A _, false :: _, false :: _, h => cross_spots (A:=A) h
  | .disj _ B, true :: _, true :: _, h => cross_spots (A:=B) h

lemma cross_symm (h : Cross A p q) : Cross A q p := by
  obtain ⟨⟨a,k⟩,b,n⟩ := cross_spots h
  obtain ⟨v,rfl,_⟩ := spot_vertex k
  obtain ⟨w,rfl,_⟩ := spot_vertex n
  exact (cross_path A w v).mpr ((cross_path A v w).mp h).symm

lemma cross_irrefl : ¬ Cross A p p := by
  intro h
  obtain ⟨a,k⟩ := (cross_spots h).1
  obtain ⟨v,rfl,_⟩ := spot_vertex k
  exact (FG A).G.irrefl ((cross_path A v v).mp h)

/-! ## The target -/

/-- The location is a leaf of the target carrying this literal. -/
def Leaf (Γ : ASeq) (l : Loc) (a : Atom ℕ) : Prop := ∃ A, Γ l.1 = some A ∧ Spot A l.2 a

def raw (Γ : ASeq) : SimpleGraph Loc where
  Adj l m := l.1 = m.1 ∧ ∃ A, Γ l.1 = some A ∧ Cross A l.2 m.2
  symm := ⟨fun _ _ ⟨e,A,h,k⟩ => ⟨e.symm,A,e ▸ h,cross_symm k⟩⟩
  loopless := ⟨fun _ ⟨_,_,_,k⟩ => cross_irrefl k⟩

lemma raw_at (h : Γ l.1 = some A) : (raw Γ).Adj l m ↔ l.1 = m.1 ∧ Cross A l.2 m.2 := by
  constructor
  · rintro ⟨e,B,k,x⟩
    cases Option.some.inj (h.symm.trans k)
    exact ⟨e,x⟩
  · rintro ⟨e,x⟩
    exact ⟨e,A,h,x⟩

/-- Neighbours depend only on the formula at the root. -/
lemma raw_congr (e : Δ l.1 = Γ l.1) : (raw Δ).Adj l m ↔ (raw Γ).Adj l m := by
  change (_ ∧ ∃ A, Δ l.1 = some A ∧ _) ↔ _ ∧ ∃ A, Γ l.1 = some A ∧ _
  rw [e]

lemma leaf_congr (e : Δ l.1 = Γ l.1) : Leaf Δ l a ↔ Leaf Γ l a := by
  change (∃ A, Δ l.1 = some A ∧ _) ↔ ∃ A, Γ l.1 = some A ∧ _
  rw [e]

lemma leaf_unique {b : Atom ℕ} (h : Leaf Γ l a) (k : Leaf Γ l b) : a = b := by
  obtain ⟨A,x,s⟩ := h
  obtain ⟨B,y,t⟩ := k
  cases Option.some.inj (x.symm.trans y)
  exact spot_unique s t

lemma raw_leaf (h : (raw Γ).Adj l m) : (∃ a, Leaf Γ l a) ∧ ∃ b, Leaf Γ m b := by
  obtain ⟨e,A,k,x⟩ := h
  obtain ⟨⟨a,s⟩,b,t⟩ := cross_spots x
  exact ⟨⟨a,A,k,s⟩,b,A,e ▸ k,t⟩

def loc (s : Site Γ) : Loc := (s.z,s.path)

lemma loc_injective : Function.Injective (loc (Γ:=Γ)) := fun _ _ e =>
  Site.unique (congrArg Prod.fst e) (congrArg Prod.snd e)

lemma loc_leaf (s : Site Γ) : Leaf Γ (loc s) s.label := ⟨s.A,s.live,spot_path s.A s.v⟩

lemma leaf_site (h : Leaf Γ l a) : ∃ s : Site Γ, loc s = l ∧ s.label = a := by
  obtain ⟨z,p⟩ := l
  obtain ⟨A,k,x⟩ := h
  obtain ⟨v,rfl,e⟩ := spot_vertex x
  exact ⟨⟨z,A,k,v⟩,rfl,e⟩

lemma loc_adj (s t : Site Γ) : (raw Γ).Adj (loc s) (loc t) ↔ (target Γ).Adj s t := by
  obtain ⟨z,A,h,v⟩ := s
  obtain ⟨w,B,k,u⟩ := t
  constructor
  · intro e
    obtain rfl : z = w := e.1
    cases Option.some.inj (h.symm.trans k)
    exact Weak.target_here.mpr ((cross_path A v u).mp ((raw_at (l:=(z,_)) h).mp e).2)
  · intro e
    cases e with
    | here _ e => exact (raw_at (l:=(z,_)) h).mpr ⟨rfl,(cross_path A _ _).mpr e⟩

lemma loc_neighbour {s : Site Γ} (h : (raw Γ).Adj (loc s) m) :
    ∃ t : Site Γ, loc t = m ∧ (target Γ).Adj s t := by
  obtain ⟨b,k⟩ := (raw_leaf h).2
  obtain ⟨t,rfl,_⟩ := leaf_site k
  exact ⟨t,rfl,(loc_adj s t).mp h⟩

theorem raw_p4 (Γ : ASeq) : P4Free (raw Γ) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ ⟨z,r⟩ ⟨w,s⟩ ⟨a,b,c,d,e,f⟩
  obtain rfl : x = y := a.1
  obtain rfl : x = z := b.1
  obtain rfl : x = w := c.1
  obtain ⟨⟨_,A,h,p'⟩,_,B₁,k₁,q'⟩ := raw_leaf a
  obtain ⟨⟨_,A₂,h₂,r'⟩,_,B₂,k₂,s'⟩ := raw_leaf c
  cases Option.some.inj (h.symm.trans k₁)
  cases Option.some.inj (h.symm.trans h₂)
  cases Option.some.inj (h.symm.trans k₂)
  have find {p : Path} {a} (h : Spot A p a) : ∃ v : (FG A).V, p = fmPath A v :=
    (spot_vertex h).imp fun _ e => e.1.symm
  obtain ⟨v,rfl⟩ := find p'
  obtain ⟨u,rfl⟩ := find q'
  obtain ⟨t,rfl⟩ := find r'
  obtain ⟨g,rfl⟩ := find s'
  have key (i j : (FG A).V) : (raw Γ).Adj (x,fmPath A i) (x,fmPath A j) ↔ (FG A).G.Adj i j :=
    (raw_at (l:=(x,fmPath A i)) h).trans ((and_iff_right rfl).trans (cross_path A i j))
  exact (toFm A).p4Free_toGraph v u t g ⟨(key _ _).mp a,(key _ _).mp b,(key _ _).mp c,
    fun m => d ((key _ _).mpr m),fun m => e ((key _ _).mpr m),fun m => f ((key _ _).mpr m)⟩

end PWS.LKStar.Hughes
