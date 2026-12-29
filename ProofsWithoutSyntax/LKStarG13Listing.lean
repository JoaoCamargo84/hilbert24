import ProofsWithoutSyntax.LKStarG13Norm

/-!
# G13 E2: finite lists of the operations on rows

`Listing P` is a finite list of everything with the property P. It is data, and all lists of this
file are computed. They cover the operations of the calculation of G8b on rows of expansion trees:
sums and their summands, disjunctions, conjunctions, pruning, and the rules that join two premises.
-/

namespace PWS.LKStar.Compound.Side

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Val)
open Cell

/-- A finite list of everything with the property P. -/
structure Listing {α : Type} (P : α → Prop) where
  all : Multiset α
  spec : ∀ a, a ∈ all ↔ P a

namespace Listing

variable {α β : Type} {P Q : α → Prop}

def congr (e : Listing P) (h : ∀ a, P a ↔ Q a) : Listing Q := ⟨e.all,fun a => (e.spec a).trans (h a)⟩

def empty (h : ∀ a, ¬ P a) : Listing P := ⟨0,fun a => by simp [h a]⟩

def one (x : α) : Listing (fun a => a = x) := ⟨{x},by simp⟩

def option (o : Option α) : Listing (fun a => o = some a) :=
  match o with
  | none => ⟨0,by simp⟩
  | some x => ⟨{x},by simp [eq_comm]⟩

def of (m : Multiset α) : Listing (· ∈ m) := ⟨m,fun _ => Iff.rfl⟩

def or (e : Listing P) (f : Listing Q) : Listing (fun a => P a ∨ Q a) :=
  ⟨e.all + f.all,by simp [e.spec,f.spec]⟩

def when (p : Prop) [Decidable p] (e : p → Listing P) : Listing (fun a => p ∧ P a) :=
  if h : p then ⟨(e h).all,by simp [h,(e h).spec]⟩ else ⟨0,by simp [h]⟩

def filter (e : Listing P) (p : α → Prop) [DecidablePred p] : Listing (fun a => P a ∧ p a) :=
  ⟨e.all.filter p,by simp [e.spec]⟩

def bind {S : α → β → Prop} (e : Listing P) (f : ∀ a, Listing (S a)) :
    Listing (fun b => ∃ a, P a ∧ S a b) :=
  ⟨e.all.bind fun a => (f a).all,by simp [e.spec,(f _).spec]⟩

/-- Every element of a finite list can be inspected. -/
def decideAll (e : Listing P) (p : α → Prop) [DecidablePred p] : Decidable (∀ a, P a → p a) :=
  decidable_of_iff (∀ a ∈ e.all,p a) (by simp [e.spec])

def decideSome (e : Listing P) (p : α → Prop) [DecidablePred p] : Decidable (∃ a, P a ∧ p a) :=
  decidable_of_iff (¬ ∀ a ∈ e.all,¬ p a) (by simp [e.spec])

end Listing

/-! ## Equality of trees -/

section
variable {α β : Type}

instance [DecidableEq α] : DecidableEq (Expansion α) := fun s t =>
  decidable_of_iff (s.terms = t.terms) (by cases s; cases t; simp)

instance [DecidableEq α] [DecidableEq β] : DecidableEq (OrTree α β)
  | .left a,.left b => decidable_of_iff (a = b) (by simp)
  | .right a,.right b => decidable_of_iff (a = b) (by simp)
  | .both a c,.both b d => decidable_of_iff (a = b ∧ c = d) (by simp)
  | .left _,.right _ => isFalse (by simp)
  | .left _,.both .. => isFalse (by simp)
  | .right _,.left _ => isFalse (by simp)
  | .right _,.both .. => isFalse (by simp)
  | .both ..,.left _ => isFalse (by simp)
  | .both ..,.right _ => isFalse (by simp)

def treeEq : (A : Formula) → DecidableEq (Tree ℕ A)
  | .lit _ _ => inferInstanceAs (DecidableEq (Expansion ℕ))
  | .conj A B =>
    letI := treeEq A
    letI := treeEq B
    inferInstanceAs (DecidableEq (Expansion (Tree ℕ A × Tree ℕ B)))
  | .disj A B =>
    letI := treeEq A
    letI := treeEq B
    inferInstanceAs (DecidableEq (OrTree (Tree ℕ A) (Tree ℕ B)))

instance (A : Formula) : DecidableEq (Tree ℕ A) := treeEq A

instance : DecidableEq Slot
  | gap A,gap B => decidable_of_iff (A = B) (by simp)
  | hit v,hit w => decidable_of_iff (v = w) (by simp)
  | gap _,hit _ => isFalse (by simp)
  | hit _,gap _ => isFalse (by simp)

end

variable {A B : Formula} {x y z u v : Slot} {l m k d e p q r f : Rows}

/-! ## Sums -/

def opt : (x : Slot) → Option (Tree ℕ x.ty)
  | gap _ => none
  | hit v => some v.2

/-- The sum of two cells over the same formula. -/
def plus (x y : Slot) : Option Slot :=
  if h : y.ty = x.ty then some (cel x.ty (gl x.ty (opt x) (h ▸ opt y))) else none

lemma plus_cel (s t : Option (Tree ℕ A)) : plus (cel A s) (cel A t) = some (cel A (gl A s t)) := by
  cases s <;> cases t <;> exact dite_eq_left (c:=A = A) rfl

theorem plus_iff : plus x y = some z ↔ AddCell x y z := by
  constructor
  · intro h
    have e : y.ty = x.ty := by
      by_contra n
      rw [plus,dite_eq_right n] at h; cases h
    obtain ⟨s,hs⟩ := cel_of x
    obtain ⟨t,ht⟩ := cel_of' e
    rw [hs,ht,plus_cel] at h
    rw [hs,ht,← Option.some.inj h]
    exact add_cel
  · intro h
    obtain ⟨A,s,t,rfl,rfl,rfl⟩ := add_iff.mp h
    exact plus_cel s t

/-- A multiset as an expansion, unless it is empty. -/
def pack {α : Type} (m : Multiset α) : Option (Expansion α) :=
  if h : m.card = 0 then none else some ⟨m,fun e => h (by simp [e])⟩

@[simp] lemma ms_pack {α : Type} (m : Multiset α) : ms (pack m) = m := by
  unfold pack
  split
  · next h => exact (Multiset.card_eq_zero.mp h).symm
  · rfl

lemma pack_iff {α : Type} {m : Multiset α} {s : Option (Expansion α)} : pack m = s ↔ ms s = m :=
  ⟨by rintro rfl; exact ms_pack m,fun h => ms_inj (by rw [ms_pack,h])⟩

/-- All pairs of optional trees with a given sum. -/
def parts : (A : Formula) → Option (Tree ℕ A) →
    Multiset (Option (Tree ℕ A) × Option (Tree ℕ A))
  | .lit _ _,s => (Multiset.antidiagonal (ms (α:=ℕ) s)).map (Prod.map pack pack)
  | .conj A B,s =>
      (Multiset.antidiagonal (ms (α:=Tree ℕ A × Tree ℕ B) s)).map (Prod.map pack pack)
  | .disj A B,s =>
      let (a,b) : Option (Tree ℕ A) × Option (Tree ℕ B) :=
        match s with
        | none => (none,none)
        | some (.left a) => (some a,none)
        | some (.right b) => (none,some b)
        | some (.both a b) => (some a,some b)
      (parts A a).bind fun p => (parts B b).map fun q => (dj p.1 q.1,dj p.2 q.2)

lemma parts_ge {α : Type} (s : Option (Expansion α)) (p : Option (Expansion α) × Option (Expansion α)) :
    p ∈ (Multiset.antidiagonal (ms s)).map (Prod.map pack pack) ↔ ge p.1 p.2 = s := by
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨q,h,rfl⟩
    rw [Multiset.mem_antidiagonal] at h
    exact ms_inj (by simp only [Prod.map,ms_ge,ms_pack,h])
  · rintro rfl
    refine ⟨(ms p.1,ms p.2),by rw [Multiset.mem_antidiagonal,ms_ge],?_⟩
    exact Prod.ext (pack_iff.mpr rfl) (pack_iff.mpr rfl)

theorem mem_parts {A : Formula} (s : Option (Tree ℕ A))
    (p : Option (Tree ℕ A) × Option (Tree ℕ A)) : p ∈ parts A s ↔ gl A p.1 p.2 = s := by
  induction A with
  | lit => rw [gl_lit]; exact parts_ge (α:=ℕ) s p
  | conj A B => rw [gl_conj]; exact parts_ge (α:=Tree ℕ A × Tree ℕ B) s p
  | disj A B i j =>
    have key (a : Option (Tree ℕ A)) (b : Option (Tree ℕ B)) :
        p ∈ (parts A a).bind (fun p => (parts B b).map fun q => (dj p.1 q.1,dj p.2 q.2)) ↔
          gl (disj A B) p.1 p.2 = dj a b := by
      simp only [Multiset.mem_bind,Multiset.mem_map]
      constructor
      · rintro ⟨q,h,r,k,rfl⟩
        rw [gl_dj,(i a q).mp h,(j b r).mp k]
      · obtain ⟨s,t⟩ := p
        obtain ⟨a₁,b₁,rfl⟩ := dj_surj s
        obtain ⟨a₂,b₂,rfl⟩ := dj_surj t
        rw [gl_dj]
        intro h
        obtain ⟨h,k⟩ := dj_inj h
        exact ⟨(a₁,a₂),(i a _).mpr h,(b₁,b₂),(j b _).mpr k,rfl⟩
    match s with
    | none => exact key none none
    | some (.left a) => exact key (some a) none
    | some (.right b) => exact key none (some b)
    | some (.both a b) => exact key (some a) (some b)

def summandsOf (A : Formula) (s : Option (Tree ℕ A)) : Multiset (Slot × Slot) :=
  (parts A s).map (Prod.map (cel A) (cel A))

lemma mem_summandsOf {s : Option (Tree ℕ A)} {p : Slot × Slot} :
    p ∈ summandsOf A s ↔ AddCell p.1 p.2 (cel A s) := by
  rw [summandsOf,Multiset.mem_map]
  constructor
  · rintro ⟨q,h,rfl⟩
    rw [← (mem_parts _ _).mp h]
    exact add_cel
  · intro h
    obtain ⟨B,a,b,ha,hb,k⟩ := add_iff.mp h
    obtain rfl : A = B := by simpa using congrArg Cell.ty k
    exact ⟨(a,b),(mem_parts _ _).mpr (cel_inj k).symm,Prod.ext ha.symm hb.symm⟩

/-- All pairs of cells with the sum u. -/
def summands : (u : Slot) → Listing (fun p : Slot × Slot => AddCell p.1 p.2 u)
  | gap A => ⟨summandsOf A none,fun _ => mem_summandsOf⟩
  | hit v => ⟨summandsOf v.1 (some v.2),fun _ => mem_summandsOf⟩

/-! ## Connectives -/

/-- The two sides of a disjunction. -/
def unpar : Slot → Option (Slot × Slot)
  | gap (.disj A B) => some (gap A,gap B)
  | hit ⟨.disj A B,.left a⟩ => some (hit ⟨A,a⟩,gap B)
  | hit ⟨.disj A B,.right b⟩ => some (gap A,hit ⟨B,b⟩)
  | hit ⟨.disj A B,.both a b⟩ => some (hit ⟨A,a⟩,hit ⟨B,b⟩)
  | _ => none

theorem unpar_iff : unpar u = some (x,y) ↔ u = par x y := by
  constructor
  · intro h
    match u with
    | gap (.disj A B) => cases h; rfl
    | hit ⟨.disj A B,.left a⟩ => cases h; rfl
    | hit ⟨.disj A B,.right b⟩ => cases h; rfl
    | hit ⟨.disj A B,.both a b⟩ => cases h; rfl
    | gap (.lit ..) => cases h
    | gap (.conj ..) => cases h
    | hit ⟨.lit ..,_⟩ => cases h
    | hit ⟨.conj ..,_⟩ => cases h
  · rintro rfl
    cases x <;> cases y <;> rfl

/-- The only term of an expansion, if there is just one. -/
def only {α : Type} (s : Expansion α) : Listing (fun a => s = Expansion.one a) where
  all := if s.terms.card = 1 then s.terms else 0
  spec a := by
    have e : s = Expansion.one a ↔ s.terms = {a} := by
      cases s; simp [Expansion.one]
    rw [e]
    split
    · next h =>
      obtain ⟨b,h⟩ := Multiset.card_eq_one.mp h
      rw [h]; simp [eq_comm]
    · next h =>
      simp only [Multiset.notMem_zero,false_iff]
      intro k
      exact h (by rw [k]; simp)

/-- The two sides of a conjunction with one witness. -/
def unand : (u : Slot) → Listing (fun p : Val ℕ × Val ℕ => u = hit (Perm.andVal p.1 p.2))
  | gap _ => .empty (by simp)
  | hit ⟨.lit ..,_⟩ => .empty (fun p h => by have := congrArg Cell.ty h; cases this)
  | hit ⟨.disj ..,_⟩ => .empty (fun p h => by have := congrArg Cell.ty h; cases this)
  | hit ⟨.conj A B,s⟩ => ⟨(only (α:=Tree ℕ A × Tree ℕ B) s).all.map fun p => (⟨A,p.1⟩,⟨B,p.2⟩),by
      rintro ⟨⟨A',a⟩,⟨B',b⟩⟩
      simp only [Multiset.mem_map,(only (α:=Tree ℕ A × Tree ℕ B) s).spec]
      constructor
      · rintro ⟨⟨a',b'⟩,rfl,e⟩
        cases e; rfl
      · intro h
        have e := congrArg Cell.ty h
        simp only [Cell.ty,Perm.andVal,conj.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨(a,b),eq_of_heq (Sigma.mk.inj (Cell.hit.inj h)).2,rfl⟩⟩

/-- The name of a literal with one link. -/
def unatom : (u : Slot) → Listing (fun p : ℕ × Bool × ℕ => u = hit (atom p.1 p.2.1 p.2.2))
  | gap _ => .empty (by simp)
  | hit ⟨.conj ..,_⟩ => .empty (fun p h => by have := congrArg Cell.ty h; cases this)
  | hit ⟨.disj ..,_⟩ => .empty (fun p h => by have := congrArg Cell.ty h; cases this)
  | hit ⟨.lit a b,s⟩ => ⟨(only (α:=ℕ) s).all.map fun i => (a,b,i),by
      rintro ⟨a',b',i⟩
      simp only [Multiset.mem_map,(only (α:=ℕ) s).spec]
      constructor
      · rintro ⟨j,rfl,e⟩
        cases e; rfl
      · intro h
        have e := congrArg Cell.ty h
        simp only [Cell.ty,atom,lit.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨i,eq_of_heq (Sigma.mk.inj (Cell.hit.inj h)).2,rfl⟩⟩

/-! ## Folds -/

def fold : Rows → Rows → Option Rows
  | [],[] => some []
  | x::l,y::m => (plus x y).bind fun z => (fold l m).map (z :: ·)
  | _,_ => none

theorem fold_iff : fold l m = some k ↔ Fold l m k := by
  induction l generalizing m k with
  | nil =>
    cases m with
    | nil =>
      constructor
      · intro h; cases h; exact .nil
      · intro h; cases h; rfl
    | cons =>
      constructor
      · intro h; cases h
      · intro h; cases h
  | cons x l i =>
    cases m with
    | nil =>
      constructor
      · intro h; cases h
      · intro h; cases h
    | cons y m =>
      simp only [fold,Option.bind_eq_some_iff,Option.map_eq_some_iff,plus_iff,i]
      constructor
      · rintro ⟨z,a,k',b,rfl⟩; exact .cons a b
      · intro h; cases h with | cons a b => exact ⟨_,a,_,b,rfl⟩

/-! ## Pruning -/

/-- The witnesses over the names with K. -/
def trim (K : ℕ → Bool) : (A : Formula) → Tree ℕ A → Option (Tree ℕ A)
  | .lit _ _,s => pack (α:=ℕ) ((Expansion.terms (α:=ℕ) s).filter fun i => K i = true)
  | .conj A B,s => pack (α:=Tree ℕ A × Tree ℕ B)
      ((Expansion.terms (α:=Tree ℕ A × Tree ℕ B) s).filterMap fun p =>
        match trim K A p.1,trim K B p.2 with
        | some a,some b => some (a,b)
        | _,_ => none)
  | .disj A _,.left a => dj (trim K A a) none
  | .disj _ B,.right b => dj none (trim K B b)
  | .disj A B,.both a b => dj (trim K A a) (trim K B b)

def slice (K : ℕ → Bool) : Slot → Slot
  | gap A => gap A
  | hit v => cel v.1 (trim K v.1 v.2)

lemma pack_add {α : Type} (s t : Multiset α) : pack (s + t) = ge (pack s) (pack t) :=
  ms_inj (by simp [ms_ge])

lemma trim_glue (K : ℕ → Bool) (A : Formula) (s t : Tree ℕ A) :
    trim K A (Atomic.glue A s t) = gl A (trim K A s) (trim K A t) := by
  induction A with
  | lit a b =>
    rw [gl_lit]
    change pack (α:=ℕ) (Multiset.filter _ ((_ : Multiset ℕ) + _)) = _
    rw [Multiset.filter_add,pack_add]; rfl
  | conj A B =>
    rw [gl_conj]
    change pack (α:=Tree ℕ A × Tree ℕ B)
      (Multiset.filterMap _ ((_ : Multiset (Tree ℕ A × Tree ℕ B)) + _)) = _
    rw [Multiset.filterMap_add,pack_add]; rfl
  | disj A B i j =>
    cases s <;> cases t <;> simp only [Atomic.glue,trim,gl_dj,i,j,gl_none] <;> rfl

lemma slice_par' (K : ℕ → Bool) (x y : Slot) : slice K (par x y) = par (slice K x) (slice K y) := by
  cases x <;> cases y
  · rfl
  · next A v => exact (par_cel (A:=A) none (trim K v.1 v.2)).symm
  · next v B => exact (par_cel (B:=B) (trim K v.1 v.2) none).symm
  · next v w => exact (par_cel (trim K v.1 v.2) (trim K w.1 w.2)).symm

lemma trim_gl (K : ℕ → Bool) (s t : Option (Tree ℕ A)) :
    (gl A s t).bind (trim K A) = gl A (s.bind (trim K A)) (t.bind (trim K A)) := by
  cases s with
  | none => rfl
  | some s =>
    cases t with
    | none => exact (gl_none _).symm
    | some t => exact trim_glue K A s t

lemma slice_cel (K : ℕ → Bool) (s : Option (Tree ℕ A)) :
    slice K (cel A s) = cel A (s.bind (trim K A)) := by cases s <;> rfl

lemma pack_keep {α : Type} {p : α → Bool} {i : α} (h : p i = true) :
    pack (({i} : Multiset α).filter fun i => p i = true) = some (Expansion.one i) :=
  pack_iff.mpr (by simp [ms,Expansion.one,Multiset.filter_singleton,h])

lemma pack_drop {α : Type} {p : α → Bool} {i : α} (h : ¬ p i = true) :
    pack (({i} : Multiset α).filter fun i => p i = true) = none :=
  pack_iff.mpr (by simp [ms,Multiset.filter_singleton,h])

lemma pack_map {α β : Type} (f : α → Option β) (a : α) :
    pack (({a} : Multiset α).filterMap f) = (f a).map Expansion.one := by
  refine pack_iff.mpr ?_
  rw [← Multiset.cons_zero]
  cases h : f a with
  | none => rw [Multiset.filterMap_cons_none _ _ h]; rfl
  | some b => rw [Multiset.filterMap_cons_some _ _ _ h]; rfl

lemma trim_one (K : ℕ → Bool) (a : Tree ℕ A) (b : Tree ℕ B) :
    trim K (conj A B) (Expansion.one (a,b)) = match trim K A a,trim K B b with
      | some a,some b => some (Expansion.one (a,b))
      | _,_ => none := by
  refine (pack_map _ (a,b)).trans ?_
  dsimp only
  cases trim K A a <;> cases trim K B b <;> rfl

lemma cel_hit {s : Option (Tree ℕ A)} {v : Val ℕ} (h : hit v = cel A s) :
    ∃ t, s = some t ∧ v = ⟨A,t⟩ := by
  cases s with
  | none => cases h
  | some t => exact ⟨t,rfl,Cell.hit.inj h⟩

lemma cel_gap {s : Option (Tree ℕ A)} (h : gap B = cel A s) : s = none := by
  cases s with
  | none => rfl
  | some t => cases h

theorem slice_eq {K : Set ℕ} {k : ℕ → Bool} (hk : ∀ i, k i = true ↔ i ∈ K)
    (h : Slice K x y) : y = slice k x := by
  induction h with
  | gap A => rfl
  | lit a b i =>
    by_cases m : i ∈ K
    · have e : trim k (lit a b) (Expansion.one i) = some (Expansion.one i) :=
        pack_keep ((hk i).mpr m)
      rw [ite_eq_left m]
      change _ = cel (lit a b) (trim k (lit a b) (Expansion.one i))
      rw [e]; rfl
    · have e : trim k (lit a b) (Expansion.one i) = none :=
        pack_drop (mt (hk i).mp m)
      rw [ite_eq_right m]
      change _ = cel (lit a b) (trim k (lit a b) (Expansion.one i))
      rw [e]; rfl
  | par _ _ i j => rw [slice_par',i,j]
  | @tensor a b c d _ _ i j =>
    obtain ⟨s,hs,rfl⟩ := cel_hit i
    obtain ⟨t,ht,rfl⟩ := cel_hit j
    change _ = cel (conj a.1 b.1) (trim k (conj a.1 b.1) (Expansion.one (a.2,b.2)))
    rw [trim_one,hs,ht]; rfl
  | @drop a b _ _ i j =>
    change _ = cel (conj a.1 b.1) (trim k (conj a.1 b.1) (Expansion.one (a.2,b.2)))
    rw [trim_one,cel_gap i,cel_gap j]; rfl
  | plus a b _ _ i j =>
    obtain ⟨A,s,t,rfl,rfl,rfl⟩ := add_iff.mp a
    rw [slice_cel] at i j
    subst i j
    rw [slice_cel,trim_gl]
    exact add_cel_iff.mp b

/-! ### The names that survive -/

/-- All pairs of graphs that must survive together. -/
def wants : (A : Formula) → Tree ℕ A → Multiset (Graph ℕ × Graph ℕ)
  | .lit _ _,_ => 0
  | .conj A B,s => (Expansion.terms (α:=Tree ℕ A × Tree ℕ B) s).bind fun t =>
      (extract A t.1,extract B t.2) ::ₘ (wants A t.1 + wants B t.2)
  | .disj A _,.left a => wants A a
  | .disj _ B,.right b => wants B b
  | .disj A B,.both a b => wants A a + wants B b

lemma mem_wants {A : Formula} {t : Tree ℕ A} {p : Graph ℕ × Graph ℕ} :
    p ∈ wants A t ↔ p ∈ demands A t := by
  induction A with
  | lit => simp [wants,demands]
  | conj A B i j => simp only [wants,demands,Multiset.mem_bind,Multiset.mem_cons,Multiset.mem_add,i,j]; rfl
  | disj A B i j => cases t <;> simp only [wants,demands,Multiset.mem_add,i,j,Set.mem_union]

def needs : Slot → Multiset (Graph ℕ × Graph ℕ)
  | gap _ => 0
  | hit a => wants a.1 a.2

lemma mem_needs {p : Graph ℕ × Graph ℕ} : p ∈ needs x ↔ p ∈ x.need := by
  cases x with
  | gap => simp [needs,Cell.need]
  | hit => exact mem_wants

def namesOf (g : Graph ℕ) : Finset ℕ := (g.support.map Prod.fst).toFinset

lemma touches_iff {K : Set ℕ} {g : Graph ℕ} : touches K g ↔ ∃ i ∈ namesOf g,i ∈ K := by
  simp only [namesOf,Multiset.mem_toFinset,Multiset.mem_map]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨a,b⟩ := keep_token.mp h
    exact ⟨_,⟨u,a,rfl⟩,b⟩
  · rintro ⟨_,⟨u,a,rfl⟩,b⟩
    exact ⟨u,keep_token.mpr ⟨a,b⟩⟩

/-- All names in x and in the pairs of l. -/
def scope (x : Slot) (l : Rows) : Finset ℕ :=
  namesOf x.draw ∪ ((l : Multiset Slot).bind fun y => (needs y).bind fun p =>
    (namesOf p.1).val + (namesOf p.2).val).toFinset

lemma closed_scope {K N : Set ℕ} (h : ↑(scope x l) ⊆ N) :
    ClosedAway x l (K ∩ N) ↔ ClosedAway x l K := by
  have key {g : Graph ℕ} (s : ↑(namesOf g) ⊆ N) : touches (K ∩ N) g ↔ touches K g := by
    rw [touches_iff,touches_iff]
    exact exists_congr fun i => and_congr_right fun m => and_iff_left (s m)
  have s₁ : ↑(namesOf x.draw) ⊆ N := fun i m => h (by simp [scope,Finset.mem_coe.mp m])
  have s₂ (y) (hy : y ∈ l) (p) (hp : p ∈ y.need) : ↑(namesOf p.1) ⊆ N ∧ ↑(namesOf p.2) ⊆ N := by
    constructor <;> intro i m <;> refine h ?_ <;>
      simp only [scope,Finset.coe_union,Set.mem_union,Finset.mem_coe,Multiset.mem_toFinset,
        Multiset.mem_bind,Multiset.mem_coe,Multiset.mem_add,Finset.mem_val]
    · exact .inr ⟨y,hy,p,mem_needs.mpr hp,.inl m⟩
    · exact .inr ⟨y,hy,p,mem_needs.mpr hp,.inr m⟩
  unfold ClosedAway Balanced
  rw [key s₁]
  refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy =>
    forall_congr' fun p => forall_congr' fun hp => ?_
  rw [key (s₂ y hy p hp).1,key (s₂ y hy p hp).2]

lemma survives_iff {i : ℕ} : i ∈ survivor x l ↔
    ∃ K ∈ (insert i (scope x l)).powerset,i ∈ K ∧ ClosedAway x l ↑K := by
  constructor
  · rintro ⟨K,h,m⟩
    classical
    refine ⟨(insert i (scope x l)).filter (· ∈ K),by simp,by simp [m],?_⟩
    have := (closed_scope (K:=K) (N:=↑(insert i (scope x l))) (x:=x) (l:=l)
      (fun j m => by simp [Finset.mem_coe.mp m])).mpr h
    convert this using 1
    ext j
    simp only [Finset.coe_filter,Set.mem_ofPred_eq,Set.mem_inter_iff,Finset.mem_coe]
    exact and_comm
  · rintro ⟨K,_,m,h⟩; exact ⟨↑K,h,m⟩

instance (K : Finset ℕ) (g : Graph ℕ) : Decidable (touches ↑K g) :=
  decidable_of_iff (∃ i ∈ namesOf g,i ∈ K) touches_iff.symm

instance (K : Finset ℕ) (y : Slot) : Decidable (Balanced ↑K y) :=
  decidable_of_iff (∀ p ∈ needs y,touches ↑K p.1 ↔ touches ↑K p.2)
    (forall_congr' fun _ => by rw [mem_needs])

instance (K : Finset ℕ) (x : Slot) (l : Rows) : Decidable (ClosedAway x l ↑K) :=
  inferInstanceAs (Decidable (¬ touches ↑K x.draw ∧ ∀ y ∈ l,Balanced ↑K y))

instance (x : Slot) (l : Rows) (i : ℕ) : Decidable (i ∈ survivor x l) :=
  decidable_of_iff (∃ K ∈ (insert i (scope x l)).powerset,i ∈ K ∧ ClosedAway x l ↑K) survives_iff.symm

/-- The rows l without the links that depend on x. -/
def prune (x : Slot) (l : Rows) : Rows := l.map (slice fun i => decide (i ∈ survivor x l))

theorem prune_iff : Prune x l m ↔ m = prune x l := by
  have key : ∀ {l m : Rows} {K : Set ℕ} {k : ℕ → Bool}, (∀ i, k i = true ↔ i ∈ K) →
      Slices K l m → m = l.map (slice k) := by
    intro l m K k hk h
    induction h with
    | nil => rfl
    | cons a _ i => rw [List.map_cons,slice_eq hk a,i]
  have hk : ∀ i, decide (i ∈ survivor x l) = true ↔ i ∈ survivor x l := fun i => by simp
  refine ⟨key hk,?_⟩
  rintro rfl
  obtain ⟨m,h⟩ := prune_exists x l
  have e : m = prune x l := key hk h
  exact e ▸ h

end PWS.LKStar.Compound.Side
