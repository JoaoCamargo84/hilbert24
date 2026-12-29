import ProofsWithoutSyntax.LKStarHughesTarget

/-!
# Programs with arrays and loops, and the number of their steps

This file fixes what running time means in the estimate for the component test. A program works
on named arrays of numbers with two indices. It has assignments, sequences and loops, and the
number of rounds of a loop is fixed when the loop starts. Every operation takes one step: a
constant, an access to an array, a comparison, a case distinction, an assignment, the start of a
loop and each of its rounds.

There is no arithmetic. So no number exceeds the numbers in the input and the constants of the
program (`Code.visited_le`), and the unit cost hides nothing.
-/

namespace PWS.LKStar.Steps

variable {ν : Type}

/-- The arrays. A variable is an array that is only used at the indices 0 and 0. -/
abbrev Memory (ν : Type) := ν → ℕ → ℕ → ℕ

inductive Expr (ν : Type) where
  | num (k : ℕ)
  | get (a : ν) (i j : Expr ν)
  | eq (x y : Expr ν)
  | lt (x y : Expr ν)
  | pick (c x y : Expr ν)

/-- A comparison gives 1 or 0. A case distinction takes the last value if the first one is 0. -/
def Expr.val (m : Memory ν) : Expr ν → ℕ
  | num k => k
  | get a i j => m a (i.val m) (j.val m)
  | eq x y => if x.val m = y.val m then 1 else 0
  | lt x y => if x.val m < y.val m then 1 else 0
  | pick c x y => if c.val m = 0 then y.val m else x.val m

/-- One step for every operation, in both branches of a case distinction. -/
def Expr.steps : Expr ν → ℕ
  | num _ => 1
  | get _ i j => i.steps + j.steps + 1
  | eq x y | lt x y => x.steps + y.steps + 1
  | pick c x y => c.steps + x.steps + y.steps + 1

/-- An assignment `a[i,j] := x`, a sequence, and a loop `for a := 0, …, x - 1`. -/
inductive Code (ν : Type) where
  | put (a : ν) (i j x : Expr ν)
  | seq (p q : Code ν)
  | loop (a : ν) (x : Expr ν) (p : Code ν)

section Run

variable [DecidableEq ν]

def write (m : Memory ν) (a : ν) (i j x : ℕ) : Memory ν :=
  fun b k l => if b = a ∧ k = i ∧ l = j then x else m b k l

/-- The rounds 0, …, k - 1 of f, with the number of steps. Each round takes one step itself. -/
def rounds (f : ℕ → Memory ν → Memory ν × ℕ) : ℕ → Memory ν → Memory ν × ℕ
  | 0, m => (m,0)
  | k + 1, m =>
    let r := rounds f k m
    let t := f k r.1
    (t.1,r.2 + t.2 + 1)

/-- The memory after the program, and the number of steps. -/
def Code.run : Code ν → Memory ν → Memory ν × ℕ
  | put a i j x, m =>
    (write m a (i.val m) (j.val m) (x.val m),i.steps + j.steps + x.steps + 1)
  | seq p q, m =>
    let r := p.run m
    let t := q.run r.1
    (t.1,r.2 + t.2)
  | loop a x p, m =>
    let r := rounds (fun i m => p.run (write m a 0 0 i)) (x.val m) m
    (r.1,r.2 + x.steps + 1)

/-- The memories during a run, with the first and the last one. -/
def Code.visited : Code ν → Memory ν → Set (Memory ν)
  | put a i j x, m => {m,((put a i j x).run m).1}
  | seq p q, m => p.visited m ∪ q.visited (p.run m).1
  | loop a x p, m => {m,((loop a x p).run m).1} ∪ {r | ∃ i < x.val m,
      r ∈ p.visited (write (rounds (fun i m => p.run (write m a 0 0 i)) i m).1 a 0 0 i)}

end Run

/-! ## Numbers do not grow -/

/-- All constants are at most B. -/
def Expr.Below (B : ℕ) : Expr ν → Prop
  | num k => k ≤ B
  | get _ i j => i.Below B ∧ j.Below B
  | eq x y | lt x y => x.Below B ∧ y.Below B
  | pick c x y => c.Below B ∧ x.Below B ∧ y.Below B

def Code.Below (B : ℕ) : Code ν → Prop
  | put _ i j x => i.Below B ∧ j.Below B ∧ x.Below B
  | seq p q => p.Below B ∧ q.Below B
  | loop _ x p => x.Below B ∧ p.Below B

variable {B : ℕ} {m : Memory ν}

/-- If the memory and the constants are at most B, then so are the values of all expressions. The
indices are values of expressions too. -/
theorem Expr.val_le {x : Expr ν} (h : x.Below B) (one : 1 ≤ B) (b : ∀ a i j, m a i j ≤ B) :
    x.val m ≤ B := by
  induction x with
  | num => exact h
  | get => exact b _ _ _
  | eq | lt => unfold val; split <;> omega
  | pick c x y _ i j => unfold val; split; exacts [j h.2.2,i h.2.1]

variable [DecidableEq ν]

lemma write_le (b : ∀ a i j, m a i j ≤ B) {x : ℕ} (h : x ≤ B) (a : ν) (i j : ℕ) :
    ∀ b k l, write m a i j x b k l ≤ B := by
  intro b' k l
  unfold write
  split; exacts [h,b _ _ _]

omit [DecidableEq ν] in
lemma rounds_le {f : ℕ → Memory ν → Memory ν × ℕ} {k : ℕ}
    (h : ∀ i < k, ∀ m, (∀ a i j, m a i j ≤ B) → ∀ a k j, (f i m).1 a k j ≤ B)
    (b : ∀ a i j, m a i j ≤ B) : ∀ a i j, (rounds f k m).1 a i j ≤ B := by
  induction k with
  | zero => exact b
  | succ k ih => exact h k (by omega) _ (ih fun i l => h i (by omega))

lemma Code.run_le {p : Code ν} (h : p.Below B) (one : 1 ≤ B) (b : ∀ a i j, m a i j ≤ B) :
    ∀ a i j, (p.run m).1 a i j ≤ B := by
  induction p generalizing m with
  | put a i j x => exact write_le b (x.val_le h.2.2 one b) _ _ _
  | seq p q i j => exact j h.2 (i h.1 b)
  | loop a x p i =>
    refine rounds_le (fun r l m b => i h.2 (write_le b ?_ _ _ _)) b
    exact l.le.trans (x.val_le h.1 one ‹_›)

/-- If the input and the constants of the program are at most B, then all numbers stay at most B
during the whole run. -/
theorem Code.visited_le {p : Code ν} (h : p.Below B) (one : 1 ≤ B) (b : ∀ a i j, m a i j ≤ B) :
    ∀ r ∈ p.visited m, ∀ a i j, r a i j ≤ B := by
  induction p generalizing m with
  | put a i j x =>
    rintro r (rfl|rfl)
    exacts [b,Code.run_le h one b]
  | seq p q i j =>
    rintro r (g|g)
    exacts [i h.1 b r g,j h.2 (Code.run_le h.1 one b) r g]
  | loop a x p i =>
    rintro r ((rfl|rfl)|⟨k,l,g⟩)
    · exact b
    · exact Code.run_le (p:=.loop a x p) h one b
    · have le {k} (l : k ≤ x.val m) : k ≤ B := l.trans (x.val_le h.1 one b)
      refine i h.2 (write_le (rounds_le (fun r l' m b => ?_) b) (le l.le) _ _ _) r g
      exact Code.run_le h.2 one (write_le b (le (by omega)) _ _ _)

/-! ## Rules -/

lemma write_ne {a b : ν} (h : b ≠ a) (i j x : ℕ) : write m a i j x b = m b := by
  funext k l
  simp [write,h]

lemma write_at {a : ν} (i j x k l : ℕ) :
    write m a i j x a k l = if k = i ∧ l = j then x else m a k l := by
  simp [write]

/-- An invariant of a loop. -/
theorem loop_rule (I : ℕ → Memory ν → Prop) {a : ν} {x : Expr ν} {p : Code ν} {k : ℕ}
    (e : x.val m = k) (start : I 0 m)
    (step : ∀ i < k, ∀ m, I i m → I (i + 1) (p.run (write m a 0 0 i)).1) :
    I k ((Code.loop a x p).run m).1 := by
  change I k (rounds _ (x.val m) m).1
  rw [e]
  clear e
  induction k with
  | zero => exact start
  | succ k ih => exact step k (by omega) _ (ih fun i l => step i (by omega))

/-- On memories with the property J the program takes T steps, and it keeps J. -/
def Takes (J : Memory ν → Prop) (p : Code ν) (T : ℕ) : Prop :=
  ∀ m, J m → (p.run m).2 = T ∧ J (p.run m).1

variable {J : Memory ν → Prop} {p q : Code ν} {T U k : ℕ} {a : ν}

lemma Takes.put (h : ∀ m i j x, J m → J (write m a i j x)) (i j x : Expr ν) :
    Takes J (.put a i j x) (i.steps + j.steps + x.steps + 1) := fun _ g => ⟨rfl,h _ _ _ _ g⟩

lemma Takes.seq (h : Takes J p T) (g : Takes J q U) : Takes J (.seq p q) (T + U) := by
  intro m j
  obtain ⟨a,b⟩ := h m j
  obtain ⟨c,d⟩ := g _ b
  exact ⟨congrArg₂ (· + ·) a c,d⟩

lemma Takes.loop (h : ∀ m i j x, J m → J (write m a i j x)) {x : Expr ν}
    (e : ∀ m, J m → x.val m = k) (g : Takes J p T) :
    Takes J (.loop a x p) (k * (T + 1) + x.steps + 1) := by
  intro m j
  have key : ∀ k, (rounds (fun i m => p.run (write m a 0 0 i)) k m).2 = k * (T + 1) ∧
      J (rounds (fun i m => p.run (write m a 0 0 i)) k m).1 := by
    intro k
    induction k with
    | zero => exact ⟨(Nat.zero_mul _).symm,j⟩
    | succ k ih =>
      obtain ⟨b,c⟩ := g _ (h _ 0 0 k ih.2)
      refine ⟨?_,c⟩
      change _ + (p.run _).2 + 1 = _
      rw [ih.1,b,Nat.succ_mul]
      omega
  change (rounds _ (x.val m) m).2 + _ + 1 = _ ∧ J (rounds _ (x.val m) m).1
  rw [e m j]
  exact ⟨by rw [(key k).1],(key k).2⟩

end PWS.LKStar.Steps
