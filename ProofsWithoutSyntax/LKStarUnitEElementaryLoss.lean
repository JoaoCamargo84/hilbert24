import ProofsWithoutSyntax.LKStarUnitEElementaryConverse

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell


/-! # Arbitrary deletion order and independent wires -/

variable {x : Slot} {l m : Rows} {i : ℕ} {J K : Set ℕ}

def Remove (x : Slot) (l : Rows) (K J : Set ℕ) :=
  ∃ i, Forced x l K i ∧ J = eraseWire K i

theorem remove_wf (x : Slot) (l : Rows) : WellFounded (fun J K => Remove x l K J) := by
  refine Subrelation.wf ?_
    (measure (fun K => (remaining x l K).card)).wf
  rintro J K ⟨_,h,rfl⟩
  exact h.decrease

theorem remove_contains (p : Relation.ReflTransGen (Remove x l) Set.univ K)
    (h : ClosedAway x l J) : J ⊆ K := by
  induction p with
  | refl => exact Set.subset_univ _
  | tail _ g ih =>
    obtain ⟨_,k,rfl⟩ := g
    exact k.safe ih h

theorem remove_normal (p : Relation.ReflTransGen (Remove x l) Set.univ K)
    (stop : ∀ J, ¬ Remove x l K J) : K = survivor x l := by
  have g := settled (x:=x) (l:=l) (K:=K) (fun i k => stop _ ⟨i,k,rfl⟩)
  exact Set.Subset.antisymm ((survivor_greatest _ _).2 _ g)
    (remove_contains p (survivor_greatest _ _).1)

/-- A wire outside the damaged port, touching no input of a tensor,
can be retained even by itself. -/
def Independent (x : Slot) (l : Rows) (i : ℕ) :=
  (∀ u ∈ x.draw.support, u.1 ≠ i) ∧
  ∀ y ∈ l, ∀ p ∈ y.need, ∀ u : Token ℕ,
    u ∈ p.1.support ∨ u ∈ p.2.support → u.1 ≠ i

lemma Independent.closed (h : Independent x l i) : ClosedAway x l {i} := by
  constructor
  · rintro ⟨u,m⟩
    exact h.1 _ (keep_token.mp m).1 (keep_token.mp m).2
  intro y a p g
  constructor
  · rintro ⟨u,m⟩
    exact (h.2 y a p g _ (.inl (keep_token.mp m).1) (keep_token.mp m).2).elim
  · rintro ⟨u,m⟩
    exact (h.2 y a p g _ (.inr (keep_token.mp m).1) (keep_token.mp m).2).elim

/-- Slot number and leaf path are both observable, even at duplicate formulas. -/
def AtSlot (l : Rows) (n : ℕ) (u : Token ℕ) (s : PWS.LKStar.Path) :=
  ∃ y, l[n]? = some y ∧ (u,s) ∈ y.draw.vertices

lemma slices_at (h : Slices K l m) (n : ℕ) (u : Token ℕ) (s : PWS.LKStar.Path) :
    AtSlot m n u s ↔ AtSlot l n u s ∧ u.1 ∈ K := by
  induction h generalizing n with
  | nil => simp [AtSlot]
  | cons e _ ih =>
    cases n with
    | zero => simp [AtSlot,e.spec.2]
    | succ n => simpa [AtSlot] using ih n

theorem loss_exact (p : Steps (.loss x l Set.univ) (.val m [])) :
    ctx m = ctx l ∧
    (∀ n u s, AtSlot m n u s ↔ AtSlot l n u s ∧ u.1 ∈ survivor x l) ∧
    (∀ u v : Token ℕ, u.1 ∈ survivor x l → v.1 ∈ survivor x l →
      (Wide.Link (live m) u v ↔ Wide.Link (live l) u v)) := by
  have g := loss_iff.mp p
  exact ⟨g.types,slices_at g,Slices.links g⟩

theorem independent_pair (p : Steps (.loss x l Set.univ) (.val m []))
    (h : Independent x l i) (b : Bool) (n : ℕ) (s : PWS.LKStar.Path) :
    AtSlot m n (i,b) s ↔ AtSlot l n (i,b) s := by
  have a : i ∈ survivor x l := (survivor_greatest _ _).2 _ h.closed (Set.mem_singleton i)
  exact ((loss_exact p).2.1 n (i,b) s).trans (and_iff_left a)

end PWS.LKStar.Units.Structural.Elementary
