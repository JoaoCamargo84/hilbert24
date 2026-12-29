import ProofsWithoutSyntax.LKStarHughesTarget
import ProofsWithoutSyntax.LKStarCutImage

/-!
# The component test on a table of the sequent

A finite sequent is a list of formulas with their addresses. Its occurrences of subformulas are
numbered from left to right, each one before its parts. The table gives for each number the
connective, the number at which the right part begins, and the number at which the occurrence
ends. The vertices over one side of a conjunction are those whose leaf has a number in an
interval. So the test of G6 becomes a condition on the numbers of the leaves (`joinOK_iff`).
-/

namespace PWS.LKStar.Image.Cost

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Hughes (Spot spot_path)

variable {V : Type} {G : SimpleGraph V} {P : V → Path → Prop} {ℓ : V → ℕ}
  {Γ : ASeq} {A B : Formula} {o : ℕ} {p : Path} {l : List (Addr × Formula)}

/-! ## The table -/

/-- The number of occurrences of subformulas. -/
def size : Formula → ℕ
  | .lit .. => 1
  | .conj A B | .disj A B => size A + size B + 1

/-- One occurrence. The kinds 0, 1 and 2 are literals, disjunctions and conjunctions. The right
part has the numbers from mid to fin - 1, and the left part those between num and mid. -/
structure Entry where
  num : ℕ
  kind : ℕ
  mid : ℕ
  fin : ℕ

/-- The occurrences in a formula whose first number is o. -/
def entries : Formula → ℕ → List Entry
  | .lit .., o => [⟨o,0,o + 1,o + 1⟩]
  | .disj A B, o => ⟨o,1,o + 1 + size A,o + 1 + size A + size B⟩ ::
      (entries A (o + 1) ++ entries B (o + 1 + size A))
  | .conj A B, o => ⟨o,2,o + 1 + size A,o + 1 + size A + size B⟩ ::
      (entries A (o + 1) ++ entries B (o + 1 + size A))

/-- The number of the leaf at path p. -/
def number : Formula → ℕ → Path → ℕ
  | .conj A _, o, false :: p | .disj A _, o, false :: p => number A (o + 1) p
  | .conj A B, o, true :: p | .disj A B, o, true :: p => number B (o + 1 + size A) p
  | _, o, _ => o

/-- The number of occurrences of subformulas in a sequent. -/
def total : List (Addr × Formula) → ℕ
  | [] => 0
  | r :: l => size r.2 + total l

def table : List (Addr × Formula) → ℕ → List Entry
  | [], _ => []
  | r :: l, o => entries r.2 o ++ table l (o + size r.2)

/-- The number of the leaf at path p of the formula at address z. -/
def place : List (Addr × Formula) → ℕ → Addr → Path → ℕ
  | [], o, _, _ => o
  | r :: l, o, z, p => if z = r.1 then number r.2 o p else place l (o + size r.2) z p

/-- The list contains the formulas of Γ, each of them once. -/
def Lists (l : List (Addr × Formula)) (Γ : ASeq) : Prop :=
  (l.map Prod.fst).Nodup ∧ ∀ z A, (z,A) ∈ l ↔ Γ z = some A

lemma size_pos (A : Formula) : 0 < size A := by cases A <;> simp [size]

lemma nums_entries (A : Formula) (o : ℕ) :
    (entries A o).map Entry.num = List.range' o (size A) := by
  induction A generalizing o with
  | lit => rfl
  | conj A B i j | disj A B i j =>
    simp only [entries,size,List.map_cons,List.map_append,i,j]
    rw [List.range'_append_1,List.range'_succ]

/-- The numbers in the table are 0, 1, 2 and so on. -/
lemma nums_table (l : List (Addr × Formula)) (o : ℕ) :
    (table l o).map Entry.num = List.range' o (total l) := by
  induction l generalizing o with
  | nil => rfl
  | cons r l ih => simp only [table,total,List.map_append,nums_entries,ih,List.range'_append_1]

lemma number_mem {a : Atom ℕ} (h : Spot A p a) (o : ℕ) :
    o ≤ number A o p ∧ number A o p < o + size A := by
  induction A generalizing p o with
  | lit => simp [number,size]
  | conj A B i j | disj A B i j =>
    rcases p with _|⟨_|_,p⟩
    · exact h.elim
    · have := i h (o + 1)
      simp only [number,size]
      omega
    · have := j h (o + 1 + size A)
      simp only [number,size]
      omega

lemma place_mem {z : Addr} {a : Atom ℕ} (d : (l.map Prod.fst).Nodup) (m : (z,A) ∈ l)
    (h : Spot A p a) (o : ℕ) : o ≤ place l o z p ∧ place l o z p < o + total l := by
  induction l generalizing o with
  | nil => cases m
  | cons r l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp m with rfl|m
    · have := number_mem h o
      simp only [place,total,ite_true]
      omega
    · have ne : z ≠ r.1 := fun e => n (e ▸ List.mem_map_of_mem (f := Prod.fst) m)
      have := ih d m (o + size r.2)
      simp only [place,total,ite_eq_right ne]
      omega

/-! ## One conjunction -/

/-- The two clauses of `Join` for the sets of vertices over the two sides. -/
structure Cut (G : SimpleGraph V) (L R : Set V) : Prop where
  left : ∀ x ∈ L, ∃ y ∈ R, G.Adj x y
  right : ∀ x ∈ R, ∃ y ∈ L, G.Adj x y
  full : ∀ x ∈ L, ∀ y ∈ R, Together G (L ∪ R) x y → G.Adj x y

lemma join_iff_cut (h : hit P = hit (down P false) ∪ hit (down P true)) :
    Join G P ↔ Cut G (hit (down P false)) (hit (down P true)) := by
  constructor
  · intro j
    exact ⟨j.crosses false,j.crosses true,by rw [← h]; exact j.full⟩
  · intro c
    refine ⟨fun b => ?_,by rw [h]; exact c.full⟩
    cases b; exacts [c.left,c.right]

/-- The vertices whose leaf has a number from a to b - 1. -/
def between (ℓ : V → ℕ) (a b : ℕ) : Set V := {x | a ≤ ℓ x ∧ ℓ x < b}

lemma mem_between {x : V} {a b : ℕ} : x ∈ between ℓ a b ↔ a ≤ ℓ x ∧ ℓ x < b := Iff.rfl

/-- The condition for one entry of the table. Only conjunctions have one. -/
def Fine (G : SimpleGraph V) (ℓ : V → ℕ) (t : Entry) : Prop :=
  t.kind = 2 → Cut G (between ℓ (t.num + 1) t.mid) (between ℓ t.mid t.fin)

/-- The two sides of a connective, in terms of numbers. -/
lemma halves (none : ∀ x, ¬ P x [])
    (left : ∀ x p, P x (false :: p) → (∃ a, Spot A p a) ∧ ℓ x = number A (o + 1) p)
    (right : ∀ x p, P x (true :: p) → (∃ a, Spot B p a) ∧ ℓ x = number B (o + 1 + size A) p)
    (over : ∀ x, o ≤ ℓ x → ℓ x < o + (size A + size B + 1) → x ∈ hit P) :
    hit (down P false) = between ℓ (o + 1) (o + 1 + size A) ∧
      hit (down P true) = between ℓ (o + 1 + size A) (o + 1 + size A + size B) ∧
      hit P = hit (down P false) ∪ hit (down P true) := by
  have key (x) (h : x ∈ hit P) : x ∈ hit (down P false) ∨ x ∈ hit (down P true) := by
    obtain ⟨_|⟨_|_,p⟩,h⟩ := h
    exacts [(none x h).elim,.inl ⟨p,h⟩,.inr ⟨p,h⟩]
  have a (x) (h : x ∈ hit (down P false)) : x ∈ between ℓ (o + 1) (o + 1 + size A) := by
    obtain ⟨p,h⟩ := h
    obtain ⟨⟨_,s⟩,e⟩ := left x p h
    have := number_mem s (o + 1)
    exact ⟨by omega,by omega⟩
  have b (x) (h : x ∈ hit (down P true)) :
      x ∈ between ℓ (o + 1 + size A) (o + 1 + size A + size B) := by
    obtain ⟨p,h⟩ := h
    obtain ⟨⟨_,s⟩,e⟩ := right x p h
    have := number_mem s (o + 1 + size A)
    exact ⟨by omega,by omega⟩
  refine ⟨Set.ext fun x => ⟨a x,fun h => ?_⟩,Set.ext fun x => ⟨b x,fun h => ?_⟩,
    Set.ext fun x => ⟨key x,fun h => h.elim hit_down hit_down⟩⟩
  · refine (key x (over x (by have := h.1; omega) (by have := h.2; omega))).resolve_right
      fun k => ?_
    have := (b x k).1
    have := h.2
    omega
  · refine (key x (over x (by have := h.1; omega) (by have := h.2; omega))).resolve_left
      fun k => ?_
    have := (a x k).2
    have := h.1
    omega

/-- The test of a formula is a condition on the entries of its table. -/
lemma test_iff (leaf : ∀ x p, P x p → (∃ a, Spot A p a) ∧ ℓ x = number A o p)
    (over : ∀ x, o ≤ ℓ x → ℓ x < o + size A → x ∈ hit P) :
    Test G A P ↔ ∀ t ∈ entries A o, Fine G ℓ t := by
  induction A generalizing P o with
  | lit => simp [Test,entries,Fine]
  | conj A B i j =>
    obtain ⟨a,b,c⟩ := halves (A:=A) (B:=B) (fun x h => (leaf x _ h).1.choose_spec)
      (fun x p => leaf x (false :: p)) (fun x p => leaf x (true :: p)) over
    rw [Test,entries,List.forall_mem_cons,List.forall_mem_append]
    refine and_congr ?_ (and_congr (i (fun x p => leaf x (false :: p)) fun x h k => ?_)
      (j (fun x p => leaf x (true :: p)) fun x h k => ?_))
    · rw [join_iff_cut c,a,b]
      exact ⟨fun h _ => h,fun h => h rfl⟩
    · rw [a]; exact ⟨h,k⟩
    · rw [b]; exact ⟨h,k⟩
  | disj A B i j =>
    obtain ⟨a,b,_⟩ := halves (A:=A) (B:=B) (fun x h => (leaf x _ h).1.choose_spec)
      (fun x p => leaf x (false :: p)) (fun x p => leaf x (true :: p)) over
    rw [Test,entries,List.forall_mem_cons,List.forall_mem_append]
    refine Iff.trans (and_congr (i (fun x p => leaf x (false :: p)) fun x h k => ?_)
      (j (fun x p => leaf x (true :: p)) fun x h k => ?_)) (iff_and_self.mpr fun _ h => by cases h)
    · rw [a]; exact ⟨h,k⟩
    · rw [b]; exact ⟨h,k⟩

/-- The left part of an occurrence is not empty. -/
lemma num_lt_mid {t : Entry} (h : t ∈ table l o) : t.num < t.mid := by
  have key (A : Formula) : ∀ o, ∀ t ∈ entries A o, t.num < t.mid := by
    induction A with
    | lit => simp [entries]
    | conj A B i j | disj A B i j =>
      intro o t h
      rcases List.mem_cons.mp h with rfl|h
      · change o < o + 1 + _
        omega
      · exact (List.mem_append.mp h).elim (i _ t) (j _ t)
  induction l generalizing o with
  | nil => cases h
  | cons r l ih => exact (List.mem_append.mp h).elim (key _ _ t) ih

/-! ## The whole sequent -/

lemma tables_iff {z : V → Addr} {q : V → Path} (d : (l.map Prod.fst).Nodup)
    (inside : ∀ x, z x ∈ l.map Prod.fst →
      ℓ x = place l o (z x) (q x) ∧ ∀ A, (z x,A) ∈ l → ∃ a, Spot A (q x) a)
    (outside : ∀ x, z x ∉ l.map Prod.fst → ℓ x < o ∨ o + total l ≤ ℓ x) :
    (∀ r ∈ l, Test G r.2 fun x s => z x = r.1 ∧ q x = s) ↔ ∀ t ∈ table l o, Fine G ℓ t := by
  induction l generalizing o with
  | nil => simp [table]
  | cons r l ih =>
    obtain ⟨n,d'⟩ := List.nodup_cons.mp d
    have first (x) (e : z x = r.1) :
        (∃ a, Spot r.2 (q x) a) ∧ ℓ x = number r.2 o (q x) := by
      obtain ⟨a,b⟩ := inside x (by rw [e]; exact List.mem_cons_self)
      exact ⟨b r.2 (by rw [e]; exact List.mem_cons_self),
        a.trans (by simp only [place,ite_eq_left e])⟩
    have later (x) (m : z x ∈ l.map Prod.fst) : ℓ x = place l (o + size r.2) (z x) (q x) ∧
        ∀ A, (z x,A) ∈ l → ∃ a, Spot A (q x) a := by
      have ne : z x ≠ r.1 := fun e => n (e ▸ m)
      obtain ⟨a,b⟩ := inside x (List.mem_cons_of_mem _ m)
      exact ⟨a.trans (by simp only [place,ite_eq_right ne]),
        fun A k => b A (List.mem_cons_of_mem _ k)⟩
    rw [List.forall_mem_cons,table,List.forall_mem_append]
    refine and_congr (test_iff ?_ ?_) (ih d' later ?_)
    · rintro x _ ⟨e,rfl⟩
      exact first x e
    · intro x a b
      refine ⟨q x,?_,rfl⟩
      by_contra e
      by_cases m : z x ∈ l.map Prod.fst
      · obtain ⟨c,k⟩ := later x m
        obtain ⟨⟨w,A⟩,mem,eq⟩ := List.mem_map.mp m
        obtain rfl : w = z x := eq
        obtain ⟨_,s⟩ := k A mem
        have := place_mem d' mem s (o + size r.2)
        omega
      · have := outside x (by rw [List.map_cons,List.mem_cons]; exact not_or.mpr ⟨e,m⟩)
        simp only [total] at this
        omega
    · intro x m
      by_cases e : z x = r.1
      · obtain ⟨⟨_,s⟩,c⟩ := first x e
        have := number_mem s o
        omega
      · have := outside x (by rw [List.map_cons,List.mem_cons]; exact not_or.mpr ⟨e,m⟩)
        simp only [total] at this
        omega

/-- The number of the leaf below a vertex. -/
def spot (l : List (Addr × Formula)) (X : Annals Γ) (x : X.W) : ℕ :=
  place l 0 (X.h x).z (X.h x).path

/-- The test of G6 in terms of the table. -/
theorem joinOK_iff (h : Lists l Γ) (X : Annals Γ) :
    JoinOK X ↔ ∀ t ∈ table l 0, Fine X.C (spot l X) t := by
  have live (x : X.W) : ((X.h x).z,(X.h x).A) ∈ l := (h.2 _ _).mpr (X.h x).live
  have split : JoinOK X ↔ ∀ r ∈ l, Test X.C r.2 (row X.h r.1) :=
    ⟨fun t r m => t r.1 r.2 ((h.2 _ _).mp m),fun t z A m => t (z,A) ((h.2 _ _).mpr m)⟩
  refine split.trans
    (tables_iff (z := fun x => (X.h x).z) (q := fun x => (X.h x).path) h.1
      (fun x _ => ⟨rfl,fun A m => ?_⟩)
      fun x n => (n (List.mem_map_of_mem (f := Prod.fst) (live x))).elim)
  obtain rfl := Option.some.inj (((h.2 _ _).mp m).symm.trans (X.h x).live)
  exact ⟨_,spot_path _ _⟩

end PWS.LKStar.Image.Cost
