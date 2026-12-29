import ProofsWithoutSyntax.LKStarHughesInsert

/-!
# The two reductions of a cut root

A cut root at c is a conjunction of dual formulas. If they are literals,
one projection is inserted into the other. Otherwise the disjunction is
opened at the two children of c and conjoined with the two projections of
the opposite conjunct. The disjunction may stand on either side.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)

variable {Γ Δ Θ Ω : ASeq} {A B A₀ A₁ B₀ B₁ : Formula} {c i j : Addr} {x : ℕ} {s b : Bool}
  {l m y : Loc} {a : Atom ℕ}

/-! ## Literal cuts -/

/-- Γ and Δ carry dual literals at i and j, and Ω contains both contexts.
The contexts may overlap. -/
structure Facing (Γ Δ Ω : ASeq) (i j : Addr) (x : ℕ) (s : Bool) : Prop where
  first : Γ i = some (lit x s)
  second : Δ j = some (lit x (!s))
  left : ∀ {z}, z ≠ i → Γ z ≠ none → Ω z = Γ z
  right : ∀ {z}, z ≠ j → Δ z ≠ none → Ω z = Δ z

namespace Linking

/-- The couples with their end of sign s over the root i. -/
def hits (X : Linking Γ) (i : Addr) (s : Bool) : Set X.ι := {k | (X.loc (k,s)).1 = i}

lemma hits_complete (X : Linking Γ) (h : Γ i = some (lit x s)) : X.Complete (X.hits i s) i := by
  intro u e
  change (X.loc (u.1,s)).1 = i
  rw [← (X.over_literal h e).2]
  exact e

lemma _root_.PWS.LKStar.Hughes.Facing.graft (f : Facing Γ Δ Ω i j x s) (X : Linking Γ) :
    Graft X Δ Ω (X.hits i s) i j x s where
  first := f.first
  second := f.second
  hits := fun _ m => m
  left := fun u n => f.left (fun e => n (X.hits_complete f.first u e)
    (X.over_literal f.first e).2) (X.leaf u).live
  right := f.right

/-- g[h], with every token over the literal at i replaced. -/
def insert (X : Linking Γ) (Y : Linking Δ) (f : Facing Γ Δ Ω i j x s) : Linking Ω :=
  X.graft Y (f.graft X)

theorem insert_lax {X : Linking Γ} {Y : Linking Δ} (f : Facing Γ Δ Ω i j x s) (h : X.Lax)
    (k : Y.Lax) : (X.insert Y f).Lax := graft_lax _ (X.hits_complete f.first) h k

end Linking

lemma facing_first : Facing (Function.update Γ c (some (cond false (lit x (!s)) (lit x s))))
      (Function.update Γ c (some (cond true (lit x (!s)) (lit x s))))
      (Function.update Γ c none) c c x s := by
  constructor
  · simp
  · simp
  · intro z n _; simp [n]
  · intro z n _; simp [n]

lemma facing_second : Facing (Function.update Γ c (some (cond true (lit x (!s)) (lit x s))))
      (Function.update Γ c (some (cond false (lit x (!s)) (lit x s))))
      (Function.update Γ c none) c c x (!s) := by
  constructor
  · simp
  · simp
  · intro z n _; simp [n]
  · intro z n _; simp [n]

/-! ## Compound cuts -/

/-- The root at c is replaced by one root at each child of c. -/
def split (Γ : ASeq) (c : Addr) (A B : Formula) : ASeq := fun z =>
  if z = c then none else if z = 0 :: c then some A else if z = 1 :: c then some B else Γ z

/-- The children of c are free. -/
structure Fresh (Γ : ASeq) (c : Addr) : Prop where
  low : Γ (0 :: c) = none
  high : Γ (1 :: c) = none

@[simp] lemma split_low : split Γ c A B (0 :: c) = some A := by simp [split]
@[simp] lemma split_high : split Γ c A B (1 :: c) = some B := by simp [split]
@[simp] lemma split_self : split Γ c A B c = none := by simp [split]

lemma Fresh.off (f : Fresh Γ c) {z : Addr} (n : Γ z ≠ none) : z ≠ 0 :: c ∧ z ≠ 1 :: c :=
  ⟨fun e => n (e ▸ f.low),fun e => n (e ▸ f.high)⟩

lemma split_off {z : Addr} (n : z ≠ c) (k : z ≠ 0 :: c ∧ z ≠ 1 :: c) :
    split Γ c A B z = Γ z := by simp [split,n,k]

/-- Leaves below a disjunction at c move to the children of c. -/
def unpar (c : Addr) (l : Loc) : Loc :=
  if l.1 = c then match l.2 with
    | false :: p => (0 :: c,p)
    | true :: p => (1 :: c,p)
    | [] => l
  else l

lemma unpar_at (c : Addr) (b : Bool) (p : Path) :
    unpar c (c,b :: p) = ((if b then 1 else 0) :: c,p) := by
  cases b <;> simp [unpar]

lemma unpar_off (e : l.1 ≠ c) : unpar c l = l := by simp [unpar,e]

lemma Leaf.at_disj (h : Leaf Γ l a) (k : Γ c = some (disj A B)) (e : l.1 = c) :
    ∃ b p, l = (c,b :: p) ∧ Spot (cond b B A) p a := by
  obtain ⟨q,rfl,t⟩ := h.at_root k e
  obtain ⟨b,p,rfl,t'⟩ := spot_disj.mp t
  exact ⟨b,p,rfl,t'⟩

lemma cross_disj {b b' : Bool} {p q : Path} :
    Cross (disj A B) (b :: p) (b' :: q) ↔ b = b' ∧ Cross (cond b B A) p q := by
  cases b <;> cases b' <;> simp [Cross]

theorem unpar_carry (h : Γ c = some (disj A B)) (low : Δ (0 :: c) = some A)
    (high : Δ (1 :: c) = some B)
    (ctx : ∀ {z}, z ≠ c → Γ z ≠ none → Δ z = Γ z ∧ z ≠ 0 :: c ∧ z ≠ 1 :: c) :
    Carry Γ Δ Set.univ (unpar c) := by
  have root (b : Bool) : Δ ((if b then 1 else 0) :: c) = some (cond b B A) := by
    cases b
    · exact low
    · exact high
  have away {z : Addr} (e : z ≠ c) (k : Γ z ≠ none) (b : Bool) :
      z ≠ (if b then 1 else 0) :: c := by
    cases b
    · exact (ctx e k).2.1
    · exact (ctx e k).2.2
  constructor
  · intro l a _ k
    by_cases e : l.1 = c
    · obtain ⟨b,p,rfl,t⟩ := k.at_disj h e
      rw [unpar_at]
      exact ⟨_,root b,t⟩
    · rw [unpar_off e]
      exact (leaf_congr (ctx e k.live).1).mpr k
  · intro l m a a' _ _ k k'
    by_cases e : l.1 = c <;> by_cases e' : m.1 = c
    · obtain ⟨b,p,rfl,t⟩ := k.at_disj h e
      obtain ⟨b',q,rfl,t'⟩ := k'.at_disj h e'
      rw [unpar_at,unpar_at,raw_at (l:=(_,p)) (root b),raw_at (l:=(c,b :: p)) h,cross_disj]
      cases b <;> cases b' <;> simp
    · obtain ⟨b,p,rfl,t⟩ := k.at_disj h e
      rw [unpar_at,unpar_off e']
      exact iff_of_false (fun r => away e' k'.live b r.1.symm) (fun r => e' r.1.symm)
    · obtain ⟨b,p,rfl,t⟩ := k'.at_disj h e'
      rw [unpar_at,unpar_off e]
      exact iff_of_false (fun r => away e k.live b r.1) (fun r => e r.1)
    · rw [unpar_off e,unpar_off e']
      exact raw_congr (ctx e k.live).1
  · intro l y a _ k r
    by_cases e : l.1 = c
    · obtain ⟨b,p,rfl,t⟩ := k.at_disj h e
      rw [unpar_at] at r
      obtain ⟨z,q⟩ := y
      obtain rfl : _ = z := r.1
      exact ⟨(c,b :: q),trivial,(raw_at (l:=(c,b :: p)) h).mpr
        ⟨rfl,cross_disj.mpr ⟨rfl,((raw_at (l:=(_,p)) (root b)).mp r).2⟩⟩,unpar_at _ _ _⟩
    · rw [unpar_off e] at r
      have w := (raw_congr (ctx e k.live).1).mp r
      exact ⟨y,trivial,w,unpar_off (fun f => e (w.1.trans f))⟩

lemma open_carry (f : Fresh Γ c) (F : Formula) (e : F = disj A B) :
    Carry (Function.update Γ c (some F)) (split Γ c A B) Set.univ (unpar c) := by
  subst e
  refine unpar_carry (by simp) split_low split_high fun {z} n k => ?_
  rw [Function.update_of_ne n] at k ⊢
  exact ⟨split_off n (f.off k),f.off k⟩

/-- A root at a child of c, below a conjunction at the same place. -/
lemma plant_low (b : Bool) : Plant (split Γ c (cond b B₀ A₀) A) (split Γ c (conj A₀ B₀) A)
    (0 :: c) (0 :: c) b A₀ B₀ where
  root := split_low
  out := split_low
  ctx := fun {z} n _ => by simp only [split,n,ite_false]
  off := fun n _ => n

lemma plant_high (b : Bool) : Plant (split Γ c A (cond b B₁ A₁)) (split Γ c A (conj A₁ B₁))
    (1 :: c) (1 :: c) b A₁ B₁ where
  root := split_high
  out := split_high
  ctx := fun {z} n _ => by simp only [split,n,ite_false]
  off := fun n _ => n

/-- The root c itself, below a conjunction at one of its children. -/
lemma plant_into (f : Fresh Γ c) (b : Bool) {F G : Formula} {z : Addr} (out : split Γ c F G z =
    some (conj A B)) (hz : z = 0 :: c ∨ z = 1 :: c) (H : Formula) :
    Plant (Function.update (Function.update Γ c (some H)) c (some (cond b B A)))
      (split Γ c F G) c z b A B where
  root := by simp
  out := out
  ctx := fun {w} n k => by
    rw [Function.update_of_ne n,Function.update_of_ne n] at k ⊢
    exact split_off n (f.off k)
  off := fun {w} n k => by
    rw [Function.update_of_ne n,Function.update_of_ne n] at k
    rcases hz with rfl|rfl
    · exact (f.off k).1
    · exact (f.off k).2

namespace Linking

variable {X Y : Linking Γ}

/-- side false is f1[f2], side true is f2[f1]. -/
def literal (X : Linking Γ) (h : Γ c = some (conj (lit x s) (lit x (!s)))) :
    Bool → Linking (Function.update Γ c none)
  | false => (X.project h false).insert (X.project h true) facing_first
  | true => (X.project h true).insert (X.project h false) facing_second

/-- Hughes's Lemma 6.2. Both results of a literal reduction are lax. -/
theorem literal_lax (l : X.Lax) (h : Γ c = some (conj (lit x s) (lit x (!s)))) (side : Bool) :
    (X.literal h side).Lax := by
  cases side
  · exact insert_lax facing_first (project_lax l h false) (project_lax l h true)
  · exact insert_lax facing_second (project_lax l h true) (project_lax l h false)

/-- The projection to a disjunction, opened at the children of c. -/
def opened (X : Linking Γ) (f : Fresh Γ c) (h : Γ c = some (conj A B)) (b : Bool)
    (e : cond b B A = disj A₀ A₁) : Linking (split Γ c A₀ A₁) :=
  (X.project h b).carry Set.univ (open_carry f _ e) (fun _ _ => trivial)

lemma opened_lax (l : X.Lax) (f : Fresh Γ c) (h : Γ c = some (conj A B)) (b : Bool)
    (e : cond b B A = disj A₀ A₁) : (X.opened f h b e).Lax :=
  carry_hub.mpr (project_lax l h b)

lemma update_self_eq (F : Formula) : Function.update Γ c (some F) c = some F := by simp

/-- (A₀ ∨ A₁) ⩓ (B₀ ∧ B₁) becomes A₀ ⩓ B₀ and A₁ ⩓ B₁. -/
def reduceOr (X : Linking Γ) (f : Fresh Γ c)
    (h : Γ c = some (conj (disj A₀ A₁) (conj B₀ B₁))) :
    Linking (split Γ c (conj A₀ B₀) (conj A₁ B₁)) :=
  ((X.opened f h false rfl).conjoin
    ((X.project h true).project (A:=B₀) (B:=B₁) (update_self_eq _) false)
      (A:=A₀) (B:=B₀) (plant_low (B₀:=B₀) false)
      (plant_into (A:=A₀) (B:=B₀) f true split_low (.inl rfl) _)).conjoin
    ((X.project h true).project (A:=B₀) (B:=B₁) (update_self_eq _) true)
      (A:=A₁) (B:=B₁) (plant_high (B₁:=B₁) false)
      (plant_into (A:=A₁) (B:=B₁) f true split_high (.inr rfl) _)

/-- The twisted order: (A₀ ∧ A₁) ⩓ (B₀ ∨ B₁) becomes A₀ ⩓ B₀ and A₁ ⩓ B₁. -/
def reduceAnd (X : Linking Γ) (f : Fresh Γ c)
    (h : Γ c = some (conj (conj A₀ A₁) (disj B₀ B₁))) :
    Linking (split Γ c (conj A₀ B₀) (conj A₁ B₁)) :=
  ((X.project h false).project (A:=A₀) (B:=A₁) (update_self_eq _) true).conjoin
    (((X.project h false).project (A:=A₀) (B:=A₁) (update_self_eq _) false).conjoin
      (X.opened f h true rfl) (A:=A₀) (B:=B₀)
      (plant_into (A:=A₀) (B:=B₀) f false split_low (.inl rfl) _) (plant_low (A₀:=A₀) true))
    (A:=A₁) (B:=B₁) (plant_into (A:=A₁) (B:=B₁) f false split_high (.inr rfl) _)
    (plant_high (A₁:=A₁) true)

theorem reduceOr_lax (l : X.Lax) (f : Fresh Γ c)
    (h : Γ c = some (conj (disj A₀ A₁) (conj B₀ B₁))) : (X.reduceOr f h).Lax :=
  conjoin_lax _ _ (conjoin_lax _ _ (opened_lax l f h _ _)
    (project_lax (project_lax l h _) _ _)) (project_lax (project_lax l h _) _ _)

theorem reduceAnd_lax (l : X.Lax) (f : Fresh Γ c)
    (h : Γ c = some (conj (conj A₀ A₁) (disj B₀ B₁))) : (X.reduceAnd f h).Lax :=
  conjoin_lax _ _ (project_lax (project_lax l h _) _ _)
    (conjoin_lax _ _ (project_lax (project_lax l h _) _ _) (opened_lax l f h _ _))

end Linking

end PWS.LKStar.Hughes
