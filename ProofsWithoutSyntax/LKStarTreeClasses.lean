import ProofsWithoutSyntax.LKStarTreeLiteral
import ProofsWithoutSyntax.LKStarTreeNegative

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Example

open Image PWS.LKStar.Formula
open Perm (Addr)

/-! # Exact isomorphism classes in the order example

The negative p roots are distinct. Each has one hit. For a and b use
the positive root to count pairs. The opposite polarity in each case
has a unique possible site. -/

def places : Formula → List Addr
  | lit 0 true => [tag L [1],tag L [2]]
  | lit 0 false => [tag R [1]]
  | lit 1 true => [tag M [3]]
  | lit 1 false => [aPos]
  | lit 2 true => [tag R [3]]
  | lit 2 false => [bPos]
  | _ => []

lemma locate {z : Addr} {A : Formula} (h : diagram.Ω z = some A) : z ∈ places A := by
  have m := (external_list.1.2 z).mpr (Option.ne_none_iff_exists'.mpr ⟨_,h⟩)
  simp only [boundary,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    have a := (external_at.mp h).1 <;>
    simp [ctx,extra] at a <;> subst A <;> simp [places]

def pick (a : ℕ) : Bool := decide (a = 0)

lemma literals : LiteralTarget diagram.Ω pick := by
  constructor
  · intro z A h
    have m := locate h
    cases A with
    | lit a b => exact ⟨a,b,rfl⟩
    | _ => simp [places] at m
  · intro a z w h k
    have m := locate h
    have n := locate k
    rcases a with _|_|_|a <;> simp [pick,places] at m n <;> exact m.trans n.symm

variable {X Y Z : Annals diagram.Ω}

theorem same_row (x : Negatives X) (y : Negatives Y) :
    X.toData.Iso Y.toData ↔ hits X aPos = hits Y aPos ∧ hits X bPos = hits Y bPos := by
  refine ⟨fun h => ⟨iso_hits h _,iso_hits h _⟩,fun ⟨i,j⟩ => literals.iso_iff.mpr ?_⟩
  intro z a h
  have m := locate h
  rcases a with _|_|_|a <;> simp [pick,places] at m
  · rcases m with rfl|rfl
    · exact (x _ (.inl rfl)).trans (y _ (.inl rfl)).symm
    · exact (x _ (.inr rfl)).trans (y _ (.inr rfl)).symm
  · exact m.symm ▸ i
  · exact m.symm ▸ j

theorem ef_classes : Attains initial [e,f] Z ↔
    Negatives Z ∧ (hits Z aPos = 1 ∨ hits Z aPos = 2) ∧
    (hits Z bPos = 1 ∨ hits Z bPos = 2) := by
  constructor
  · rintro ⟨X,h,k⟩
    have m := ef_table (i:=hits X aPos) (j:=hits X bPos) (n:=Nat.card X.W) |>.mp
      ⟨X,h,rfl,rfl,rfl⟩
    rw [iso_hits k aPos,iso_hits k bPos] at m
    exact ⟨(both_negatives (.inl h)).transport k,m.1,m.2.1⟩
  · rintro ⟨v,i,j⟩
    obtain ⟨X,h,a,b,_⟩ := realize_ef i j
    exact ⟨X,h,(same_row (both_negatives (.inl h)) v).mpr ⟨a,b⟩⟩

theorem fe_classes : Attains initial [f,e] Z ↔
    Attains initial [e,f] Z ∧ hits Z aPos = hits Z bPos := by
  constructor
  · rintro ⟨X,h,k⟩
    have m := fe_table (i:=hits X aPos) (j:=hits X bPos) (n:=Nat.card X.W) |>.mp
      ⟨X,h,rfl,rfl,rfl⟩
    rw [iso_hits k aPos,iso_hits k bPos] at m
    exact ⟨ef_classes.mpr ⟨(both_negatives (.inr h)).transport k,m.1,m.2.1.symm ▸ m.1⟩,m.2.1.symm⟩
  · rintro ⟨p,equal⟩
    obtain ⟨v,i,_⟩ := ef_classes.mp p
    obtain ⟨X,h,a,b,_⟩ := realize_fe i
    exact ⟨X,h,(same_row (both_negatives (.inr h)) v).mpr ⟨a,b.trans equal⟩⟩

theorem proper_subset :
    {Z | Attains initial [f,e] Z} ⊂ {Z | Attains initial [e,f] Z} := by
  obtain ⟨Z,_,_,p,q⟩ := order_dependence
  exact ⟨fun _ h => (fe_classes.mp h).1,fun h => q (h p)⟩

/-- The collection of attained isomorphism classes. Each element is a
set of Annals proofs over precisely the same seven occurrences. -/
def classes (l : List Bool) : Set (Set (Annals diagram.Ω)) :=
  {S | ∃ Z, Outcome initial l Z ∧ S = {Y | Z.toData.Iso Y.toData}}

def rowClass (p : ℕ × ℕ) : Set (Annals diagram.Ω) :=
  {Z | Negatives Z ∧ hits Z aPos = p.1 ∧ hits Z bPos = p.2}

lemma class_eq (v : Negatives Z) :
    rowClass (hits Z aPos,hits Z bPos) = {Y | Z.toData.Iso Y.toData} := by
  ext Y
  constructor
  · rintro ⟨u,a,b⟩
    exact (same_row v u).mpr ⟨a.symm,b.symm⟩
  · intro h
    exact ⟨v.transport h,(iso_hits h _).symm,(iso_hits h _).symm⟩

lemma class_count {l : List Bool} {S : Set (ℕ × ℕ)}
    (v : ∀ Z, Outcome initial l Z → Negatives Z)
    (table : ∀ i j n, Row l i j n ↔ (i,j) ∈ S ∧ n = 4 + 2 * (i + j)) :
    (classes l).ncard = S.ncard := by
  symm
  apply Set.ncard_congr (fun p _ => rowClass p)
  · rintro ⟨i,j⟩ h
    obtain ⟨Z,r,a,b,_⟩ := (table i j _).mpr ⟨h,rfl⟩
    exact ⟨Z,r,by rw [← a,← b]; exact class_eq (v Z r)⟩
  · rintro ⟨i,j⟩ ⟨k,m⟩ h _ eq
    obtain ⟨Z,r,a,b,_⟩ := (table i j _).mpr ⟨h,rfl⟩
    have u : Z ∈ rowClass (k,m) := eq ▸ (show Z ∈ rowClass (i,j) from ⟨v Z r,a,b⟩)
    exact Prod.ext (a.symm.trans u.2.1) (b.symm.trans u.2.2)
  · rintro _ ⟨Z,h,rfl⟩
    exact ⟨(hits Z aPos,hits Z bPos),
      ((table _ _ (Nat.card Z.W)).mp ⟨Z,h,rfl,rfl,rfl⟩).1,class_eq (v Z h)⟩

theorem class_counts : (classes [e,f]).ncard = 4 ∧ (classes [f,e]).ncard = 2 := by
  constructor
  · rw [class_count (S:={(1,1),(1,2),(2,1),(2,2)}) (fun _ h => both_negatives (.inl h))
      (by intro i j n; rw [ef_table]; simp; omega)]
    simp
  · rw [class_count (S:={(1,1),(2,2)}) (fun _ h => both_negatives (.inr h))
      (by intro i j n; rw [fe_table]; simp; omega)]
    simp

end PWS.LKStar.CutTree.Example
