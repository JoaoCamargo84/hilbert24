import ProofsWithoutSyntax.Basic

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree

/-! # Named, unrooted trees and contraction of any subset of their edges

The two values of Bool distinguish incidences, not directions of travel.
An edge lies on a cycle exactly when its ends can be joined without it.
This definition also excludes loops and parallel edges.
-/

variable {V E : Type}

inductive Walk (d : E → Bool → V) (use : E → Prop) : V → V → Prop
  | edge (e : E) (h : use e) : Walk d use (d e false) (d e true)
  | refl (u : V) : Walk d use u u
  | symm {u v} : Walk d use u v → Walk d use v u
  | trans {u v w} : Walk d use u v → Walk d use v w → Walk d use u w

structure IsTree (d : E → Bool → V) : Prop where
  inhabited : Nonempty V
  connected : ∀ u v, Walk d (fun _ => True) u v
  acyclic : ∀ e, ¬ Walk d (· ≠ e) (d e false) (d e true)

variable {d : E → Bool → V} {u v w : V} {R : Finset E} {e : E}

lemma Walk.induce {use : E → Prop} {r : V → V → Prop}
    (eqv : Equivalence r) (h : ∀ i, use i → r (d i false) (d i true))
    (p : Walk d use u v) : r u v := by
  induction p with
  | edge i m => exact h i m
  | refl x => exact eqv.refl x
  | symm _ ih => exact eqv.symm ih
  | trans _ _ a b => exact eqv.trans a b

lemma Walk.equiv (d : E → Bool → V) (use : E → Prop) : Equivalence (Walk d use) :=
  ⟨.refl, .symm, .trans⟩

lemma Walk.mono {a b : E → Prop} (p : Walk d a u v) (h : ∀ i, a i → b i) :
    Walk d b u v :=
  p.induce (equiv d b) (fun i m => .edge i (h i m))

lemma Walk.invariant {a : E → Prop} (p : Walk d a u v) (P : V → Prop)
    (h : ∀ i, a i → (P (d i false) ↔ P (d i true))) : P u ↔ P v :=
  p.induce (r := fun x y => P x ↔ P y) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ h

/-- R is the set of *remaining* edges. Components use only the eliminated edges. -/
abbrev Linked (d : E → Bool → V) (R : Finset E) := Walk d (· ∉ R)

theorem IsTree.separate (t : IsTree d) (h : e ∈ R) :
    ¬ Linked d R (d e false) (d e true) :=
  fun p => t.acyclic e (p.mono fun _ n eq => n (eq.symm ▸ h))

@[simp] theorem linked_initial [Fintype E] : Linked d Finset.univ u v ↔ u = v :=
  ⟨fun p => p.induce (r := Eq) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    (fun i n => (n (Finset.mem_univ i)).elim), by rintro rfl; exact .refl _⟩

theorem IsTree.linked_final (t : IsTree d) (u v : V) : Linked d ∅ u v :=
  (t.connected u v).mono fun _ _ => Finset.notMem_empty _

def links (d : E → Bool → V) (R : Finset E) : Setoid V :=
  ⟨Linked d R, Walk.equiv _ _⟩

abbrev Component (d : E → Bool → V) (R : Finset E) := Quotient (links d R)

def block (d : E → Bool → V) (R : Finset E) (u : V) : Component d R :=
  Quotient.mk _ u

theorem block_eq : block d R u = block d R v ↔ Linked d R u v :=
  ⟨Quotient.exact, Quotient.sound (s := links d R)⟩

theorem blocks_finite [Finite V] (d : E → Bool → V) (R : Finset E) :
    Finite (Component d R) :=
  Finite.of_surjective (block d R) (fun x => Quotient.exists_rep x)

theorem IsTree.one_block (t : IsTree d) : ∃! _x : Component d ∅, True := by
  obtain ⟨u⟩ := t.inhabited
  refine ⟨block d ∅ u, trivial, ?_⟩
  intro x _
  obtain ⟨v,rfl⟩ := Quotient.exists_rep x
  exact block_eq.mpr (t.linked_final v u)

/-- The residual graph retains the original edge names as a subtype. -/
def residual (d : E → Bool → V) (R : Finset E) (i : ↥R) (b : Bool) : Component d R :=
  block d R (d i.val b)

theorem IsTree.residual_tree (t : IsTree d) (R : Finset E) : IsTree (residual d R) := by
  refine ⟨t.inhabited.map (block d R), ?_, ?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := Quotient.exists_rep x
    obtain ⟨v,rfl⟩ := Quotient.exists_rep y
    let p := Walk (residual d R) (fun _ => True)
    apply (t.connected u v).induce (r := fun a b => p (block d R a) (block d R b))
      ⟨fun _ => .refl _, .symm, .trans⟩
    intro i _
    by_cases m : i ∈ R
    · exact Walk.edge (d := residual d R) ⟨i,m⟩ trivial
    · rw [block_eq.mpr (Walk.edge (d := d) (use := (· ∉ R)) i m)]
      exact .refl _
  · intro i path
    -- Descend reachability avoiding i to the quotient.
    let a := d i.val false
    let P (x : Component d R) := Walk d (· ≠ i.val) a x.out
    have atBlock (v : V) : P (block d R v) ↔ Walk d (· ≠ i.val) a v := by
      have k : Linked d R (block d R v).out v := block_eq.mp (Quotient.out_eq _)
      have l := k.mono (b := (· ≠ i.val)) (fun j m eq => m (eq.symm ▸ i.property))
      exact ⟨fun h => h.trans l,fun h => h.trans l.symm⟩
    have cross := path.invariant P (by
      intro j n
      rw [residual,residual,atBlock,atBlock]
      have k := Walk.edge (d := d) (use := (· ≠ i.val)) j.val (fun h => n (Subtype.ext h))
      exact ⟨fun h => h.trans k,fun h => h.trans k.symm⟩)
    rw [residual,residual,atBlock,atBlock] at cross
    exact t.acyclic i.val (cross.mp (.refl _))

/-- Exactly the old components incident with e. -/
def Touch (d : E → Bool → V) (R : Finset E) (e : E) (v : V) : Prop :=
  Linked d R (d e false) v ∨ Linked d R (d e true) v

lemma Touch.left (d : E → Bool → V) (R : Finset E) (e : E) :
    Touch d R e (d e false) := .inl (.refl _)

lemma Touch.right (d : E → Bool → V) (R : Finset E) (e : E) :
    Touch d R e (d e true) := .inr (.refl _)

lemma Touch.along (a : Touch d R e u) (p : Linked d R u v) : Touch d R e v :=
  a.imp (fun q => q.trans p) (fun q => q.trans p)

lemma linked_erase (p : Linked d R u v) (e : E) : Linked d (R.erase e) u v :=
  p.mono fun _ h m => h (Finset.mem_of_mem_erase m)

lemma Touch.merged (a : Touch d R e v) : Linked d (R.erase e) (d e false) v := by
  rcases a with h|h
  · exact linked_erase h e
  exact (Walk.edge e (Finset.notMem_erase _ _)).trans (linked_erase h e)

/-- Contracting e merges precisely its endpoints. This holds for internal
edges just as for leaf edges and requires no choice of a bracketing. -/
theorem merge_iff : Linked d (R.erase e) u v ↔
    Linked d R u v ∨ (Touch d R e u ∧ Touch d R e v) := by
  refine ⟨?_, fun h => h.elim (fun p => linked_erase p e)
    (fun ⟨a,b⟩ => a.merged.symm.trans b.merged)⟩
  intro p
  apply p.induce (r := fun x y => Linked d R x y ∨ (Touch d R e x ∧ Touch d R e y))
  · refine ⟨fun _ => .inl (.refl _), ?_, ?_⟩
    · exact fun h => h.imp Walk.symm And.symm
    intro x y z a b
    rcases a with a|⟨ax,ay⟩ <;> rcases b with b|⟨by',bz⟩
    · exact .inl (a.trans b)
    · exact .inr ⟨by'.along a.symm,bz⟩
    · exact .inr ⟨ax,ay.along b⟩
    · exact .inr ⟨ax,bz⟩
  intro i m
  by_cases k : i = e
  · subst i
    exact .inr ⟨Touch.left _ _ _, Touch.right _ _ _⟩
  exact .inl (.edge i (fun h => m (Finset.mem_erase.mpr ⟨k,h⟩)))

theorem merged_iff : Linked d (R.erase e) (d e false) v ↔ Touch d R e v :=
  ⟨fun p => (merge_iff.mp p).elim Or.inl And.right,Touch.merged⟩

end PWS.LKStar.CutTree
