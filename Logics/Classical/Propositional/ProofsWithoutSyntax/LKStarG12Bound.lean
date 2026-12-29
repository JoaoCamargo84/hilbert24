import ProofsWithoutSyntax.LKStarHughesTiming

/-!
# A uniform bound for Hughes results

Count couples, allowing garbage collection at any time. A compound cut
uses three restrictions. A literal cut uses at most one base and a product.
Iterate a common majorant once per unit of pending weight.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Image (Annals)
open Perm (Addr ASeq)

variable {Γ Δ Θ Ω : ASeq} {A B D E : Formula} {c i j z : Addr} {x : ℕ} {b : Bool}
  {s t u : State}

def count (X : Linking Γ) := Fintype.card X.ι

lemma count_iso {X : Linking Γ} {Y : Linking Δ} (e : X.Iso Y) : count X = count Y := e.card

lemma count_project (X : Linking Γ) (h : Γ c = some (conj A B)) (q : Bool) :
    count (X.project h q) ≤ count X :=
  Fintype.card_le_of_injective (fun k : (X.project h q).ι => k.val) Subtype.val_injective

lemma count_opened (X : Linking Γ) (f : Fresh Γ c) (h : Γ c = some (conj A B))
    (q : Bool) (e : cond q B A = disj D E) :
    count (X.opened f h q e) ≤ count X :=
  (Fintype.card_le_of_injective (fun k : (X.opened f h q e).ι => k.val)
    Subtype.val_injective).trans (count_project X h q)

lemma count_conjoin (X : Linking Γ) (Y : Linking Δ)
    (f : Plant Γ Θ i z false A B) (g : Plant Δ Θ j z true A B) :
    count (X.conjoin Y f g) = count X + count Y := by
  change Fintype.card (X.ι ⊕ Y.ι) = _
  exact Fintype.card_sum

lemma count_insert (X : Linking Γ) (Y : Linking Δ) (f : Facing Γ Δ Θ i j x b) :
    count (X.insert Y f) ≤ count X + count X * count Y := by
  change Fintype.card ({k // k ∉ X.hits i b} ⊕ X.hits i b × Y.ι) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod]
  exact Nat.add_le_add (Fintype.card_le_of_injective _ Subtype.val_injective)
    (Nat.mul_le_mul_right _ (Fintype.card_le_of_injective _ Subtype.val_injective))

def grow (n : ℕ) : ℕ := 3 * n + n * n

lemma grow_mono : Monotone grow :=
  fun _ _ h => Nat.add_le_add (Nat.mul_le_mul_left 3 h) (Nat.mul_le_mul h h)

lemma count_cut (r : Cut s c t) : count t.X ≤ grow (count s.X) := by
  cases r with
  | orAnd A B f h _ _ iso =>
    rw [← count_iso iso]
    unfold reduceOr
    rw [count_conjoin,count_conjoin]
    apply le_trans (Nat.add_le_add (Nat.add_le_add (count_opened _ _ _ _ _)
      ((count_project _ _ _).trans (count_project _ _ _)))
      ((count_project _ _ _).trans (count_project _ _ _)))
    unfold grow
    omega
  | andOr A B f h _ _ iso =>
    rw [← count_iso iso]
    unfold reduceAnd
    rw [count_conjoin,count_conjoin]
    apply le_trans (Nat.add_le_add ((count_project _ _ _).trans (count_project _ _ _))
      (Nat.add_le_add ((count_project _ _ _).trans (count_project _ _ _))
        (count_opened _ _ _ _ _)))
    unfold grow
    omega
  | literal x b side h _ _ iso =>
    rw [← count_iso iso]
    cases side <;> unfold literal <;>
      apply le_trans (count_insert _ _ _) <;>
      apply le_trans (Nat.add_le_add (count_project _ _ _)
        (Nat.mul_le_mul (count_project _ _ _) (count_project _ _ _))) <;>
      unfold grow <;> omega

def bound : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => bound k (grow n)

lemma bound_mono (k : ℕ) : Monotone (bound k) := by
  induction k with
  | zero => exact monotone_id
  | succ k ih => exact ih.comp grow_mono

lemma count_bound (k n : ℕ) : n ≤ bound k n := by
  induction k generalizing n with
  | zero => exact le_rfl
  | succ k ih =>
    exact le_trans (show n ≤ grow n by unfold grow; omega) (ih _)

def budget (s : State) := bound s.weight (count s.X)

lemma budget_step (o : s.Ok) (r : Step s t) : budget t ≤ budget s := by
  unfold budget
  rcases r with ⟨c,m,k⟩|g
  · rw [← k.weight o m,bound]
    exact bound_mono _ (count_cut k)
  · rw [g.count.1]
    apply bound_mono
    have p := g.count.2
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at p
    exact Nat.le_of_succ_le p.le

theorem run_bound (o : s.Ok) (r : Run s t) : count t.X ≤ budget s := by
  suffices budget t ≤ budget s from (count_bound _ _).trans this
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head k _ ih => exact (ih (k.ok o).1).trans (budget_step o k)

theorem result_bound (o : s.Ok) {Z : Annals Ω} (r : Outcome s Z) :
    count (ofAnnals Z) ≤ budget s := by
  obtain ⟨t,r,_,i⟩ := r
  exact i.card.symm.le.trans (run_bound o r)

theorem eliminate_bound {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ}
    (h : Clear Ω c) {Z : Annals Ω} (r : Eliminate f P Q Z) :
    count (ofAnnals Z) ≤ budget (start f h (ofAnnals P) (ofAnnals Q)) :=
  result_bound (start_ok h) ((eliminate_iff h).mp r)

end PWS.LKStar.G12.Outer
