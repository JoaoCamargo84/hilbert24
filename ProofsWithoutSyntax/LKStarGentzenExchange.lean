import ProofsWithoutSyntax.LKStarPerm

/-! Finite exchange words. They act on formula occurrences, never by matching
formula values. The inverse action assigns addresses at a premise. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Gentzen

inductive Shuffle
  | nil
  | swap
  | keep (s : Shuffle)
  | seq (s t : Shuffle)

namespace Shuffle
variable {α β : Type} {l m : List α}

def act : Shuffle → List α → List α
  | .nil, l => l
  | .swap, x :: y :: l => y :: x :: l
  | .swap, l => l
  | .keep s, x :: l => x :: s.act l
  | .keep _, [] => []
  | .seq s t, l => t.act (s.act l)

def rev : Shuffle → Shuffle
  | .nil => .nil
  | .swap => .swap
  | .keep s => .keep s.rev
  | .seq s t => .seq t.rev s.rev

@[simp] lemma rev_rev (s : Shuffle) : s.rev.rev = s := by
  induction s <;> simp_all [rev]

@[simp] lemma rev_act (s : Shuffle) (l : List α) : s.rev.act (s.act l) = l := by
  induction s generalizing l with
  | nil => rfl
  | swap => match l with | [] | [_] | _::_::_ => rfl
  | keep s ih => cases l <;> simp [rev,act,ih]
  | seq s t i j => simp [rev,act,i,j]

@[simp] lemma act_rev (s : Shuffle) (l : List α) : s.act (s.rev.act l) = l := by
  simpa using rev_act s.rev l

lemma perm (s : Shuffle) (l : List α) : l.Perm (s.act l) := by
  induction s generalizing l with
  | nil => exact .refl _
  | swap =>
    match l with
    | [] | [_] => exact .refl _
    | _::_::_ => exact .swap ..
  | keep s ih =>
    cases l with
    | nil => exact .refl _
    | cons x l => exact .cons _ (ih l)
  | seq s t i j => exact (i l).trans (j _)

@[simp] lemma length (s : Shuffle) (l : List α) : (s.act l).length = l.length :=
  (s.perm l).length_eq.symm

@[simp] lemma map (s : Shuffle) (f : α → β) (l : List α) :
    (s.act l).map f = s.act (l.map f) := by
  induction s generalizing l with
  | nil => rfl
  | swap => match l with | [] | [_] | _::_::_ => rfl
  | keep s ih => cases l <;> simp [act,ih]
  | seq s t i j => simp [act,i,j]

lemma exists_of_perm (h : l.Perm m) : ∃ s : Shuffle, s.act l = m := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | swap => exact ⟨.swap,rfl⟩
  | cons x _ ih =>
    obtain ⟨s,e⟩ := ih
    exact ⟨.keep s,by rw [act,e]⟩
  | trans _ _ i j =>
    obtain ⟨s,e⟩ := i
    obtain ⟨t,u⟩ := j
    exact ⟨.seq s t,by rw [act,e,u]⟩

lemma nice (s : Shuffle) {xs : List Perm.Addr} (h : Perm.Nice xs) :
    Perm.Nice (s.act xs) :=
  (s.perm xs).pairwise_iff (fun h => And.symm h) |>.mp h

/-- Restrict to the first n positions. -/
def front : Shuffle → ℕ → Shuffle
  | .nil, _ => .nil
  | .swap, _+2 => .swap
  | .swap, _ => .nil
  | .keep s, n+1 => .keep (s.front n)
  | .keep _, 0 => .nil
  | .seq s t, n => .seq (s.front n) (t.front n)

@[simp] lemma front_append (s : Shuffle) (l m : List α) :
    (s.front l.length).act (l ++ m) = s.act l ++ m := by
  induction s generalizing l with
  | nil => rfl
  | swap => match l with | [] | [_] | _::_::_ => rfl
  | keep s ih => cases l <;> simp [act,front,ih]
  | seq s t i j =>
    rw [front,act,act,i]
    simpa using j (s.act l)

def after : ℕ → Shuffle → Shuffle
  | 0, s => s
  | n+1, s => .keep (s.after n)

@[simp] lemma after_append (s : Shuffle) (l m : List α) :
    (s.after l.length).act (l ++ m) = l ++ s.act m := by
  induction l <;> simp_all [after,act]

/-- Move the right block in front of the left one, preserving both orders. -/
def roll : ℕ → ℕ → Shuffle
  | 0, _ => .nil
  | _+1, 0 => .nil
  | n+1, m+1 => .seq (.keep (roll n 1)) (.seq .swap (.keep (roll (n+1) m)))
termination_by n m => n + m
decreasing_by all_goals omega

lemma roll_append (l m d : List α) :
    (roll l.length m.length).act (l ++ m ++ d) = m ++ l ++ d := by
  induction l generalizing m d with
  | nil => simp [roll,act]
  | cons x l i =>
    induction m with
    | nil => simp [roll,act]
    | cons y m j =>
      simp only [List.length_cons,roll,act,List.cons_append]
      have k := i [y] (m ++ d)
      rw [List.append_assoc] at k
      change (roll l.length 1).act (l ++ y :: (m ++ d)) = y :: (l ++ (m ++ d)) at k
      simp only [List.append_assoc,List.cons_append]
      rw [k,act,act]
      simpa only [List.length_cons,List.append_assoc,List.cons_append] using congrArg (List.cons y) j

@[simp] lemma roll_two (l m : List α) :
    (roll l.length m.length).act (l ++ m) = m ++ l := by
  simpa using roll_append l m []

/-- The exchange left behind by deleting marked occurrences. -/
def residual : Shuffle → List Bool → Shuffle
  | .nil, _ => .nil
  | .swap, false :: false :: _ => .swap
  | .swap, _ => .nil
  | .keep s, false :: w => .keep (s.residual w)
  | .keep s, true :: w => s.residual w
  | .keep _, [] => .nil
  | .seq s t, w => .seq (s.residual w) (t.residual (s.act w))

lemma filterMap (s : Shuffle) (f : α → Option β) (l : List α) :
    (s.residual (l.map fun x => (f x).isNone)).act (l.filterMap f) =
      (s.act l).filterMap f := by
  induction s generalizing l with
  | nil => rfl
  | swap =>
    match l with
    | [] => rfl
    | [x] => cases a : f x <;> simp [act,a,residual]
    | x::y::l => cases a : f x <;> cases b : f y <;> simp [act,a,b,residual]
  | keep s ih =>
    cases l with
    | nil => rfl
    | cons x l => cases a : f x <;> simp [act,a,residual,ih]
  | seq s t i j => rw [residual,act,i,← map,j,act]

end Shuffle
end PWS.LKStar.Gentzen
